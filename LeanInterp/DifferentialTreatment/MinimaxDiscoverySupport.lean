import LeanInterp.DifferentialTreatment.MinimaxDiscoveryFamily
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryTwoSided
import LeanInterp.DifferentialTreatment.UniformDiscoveryPrice

/-!
# A lower bound in the number of possible replies (our addition)

The other lower bounds let the auditor know the two reply laws `p` and `q`. A search does not know
them. This file shows what that costs. Let there be `m` possible replies. One rule should name the
treated group for *every* pair of laws that are far apart. Then the number `n` of replies per group
has to grow at least like `√m`.

**The task.** There are `N` groups with `n` replies each. One unknown group `k` is treated. Its
replies have the law `p`, and the replies of the other groups have the law `q` (`armLaw`). A
**rule** `ψ` reads all replies and answers with a group. It may use chance, so `ψ D k` is the
probability that it answers `k` on the data `D`. Its error for the treated group `k` is the
probability of any other answer (`errorProb`).

**The idea.** Let `p` be uniform on one half of the replies and `q` uniform on the other half, and
let the auditor not know which half is which. Suppose that no reply occurs twice in the whole
sample. Then the sample says nothing about the treated group. To see this, rename the replies at
random. All samples without a repeated reply are then equally likely, whichever group is treated
(`renamedLaw_eq`). So a rule can only succeed by chance or when some reply repeats. With `N` groups
and `n` replies each there are at most `(N n)²` pairs of replies, and each pair agrees with
probability at most the largest reply probability `a`. So a rule with error at most `δ`
for every group and every renaming has `1 - δ ≤ 1/N + (N n)² a` (`success_unknown_laws_le`).

**The result** (`replies_unknown_laws_ge`). With three groups, a rule that errs with probability at
most `1/10` for every pair of laws at total variation at least `1/4` needs `n ≥ √m / 10`. This
proves the statement `SupportSizeLowerBound` of `MinimaxDiscoveryFamily.lean`.

**The plug-in search** solves the discovery problem of Eq. 1 for the observed frequencies of the
replies in place of the laws (`pluginGroup`). It is a rule of this kind
(`plugin_all_laws_two_sided`). A **characterization** gives every reply a vector of scores. If it is
one-to-one, `m` is the number of score vectors. Order `m` replies are enough for the plug-in
search to work for all laws, and order `√m` are necessary for every rule. So `n` must grow
with the number of score vectors. The right order is open, for the plug-in search and for the best
rule.

**Known results.** A sample without a repeated reply is also useless when one tests whether a law is
uniform, and there order `√m` replies are the right number (Paninski 2008). To test whether two
unknown laws agree, order `m^(2/3)` replies are needed at a constant distance (Chan, Diakonikolas,
Valiant and Valiant 2014). We did not check whether naming a group needs that many. The proof and
the statement for naming are our additions.

## Main declarations

* `renamedLaw`, `renamedLaw_eq`: random renaming hides the treated group.
* `probOf_repeat_le`: the chance of a repeated reply.
* `success_unknown_laws_le`: the bound for any number of groups.
* `replies_unknown_laws_ge`, `supportSizeLowerBound`: order `√m` replies are necessary.
* `PluginWorksForAllLaws`, `plugin_all_laws_two_sided`, `plugin_all_laws_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open UniformDiscovery (probOf_le_sum probOf_replies_agree replyPoolLaw
  replyPoolLaw_isProbabilityVector)

section Renaming

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] {n : ℕ}
  {p q : Y → ℝ}

/-- The **total weight of a sample over all renamings** of the replies, when group `k` is treated. A
renaming `σ` replaces the laws `p` and `q` by `p ∘ σ` and `q ∘ σ`. The sample `ω (g, i)` is the
`i`-th reply of group `g`. Divided by the number of renamings, this is the law of the sample when
the renaming is drawn at random. -/
def renamedLaw (p q : Y → ℝ) (k : G) (ω : G × Fin n → Y) : ℝ :=
  ∑ σ : Equiv.Perm Y, replyPoolLaw (armLaw (p ∘ σ) (q ∘ σ) k) n ω

/-- Renaming the replies of a sample does not change its weight. -/
theorem renamedLaw_rename (k : G) (ω : G × Fin n → Y) (τ : Equiv.Perm Y) :
    renamedLaw p q k (τ ∘ ω) = renamedLaw p q k ω := by
  unfold renamedLaw
  rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
  refine sum_congr rfl fun σ _ => prod_congr rfl fun x _ => ?_
  simp only [armLaw]
  split_ifs <;> simp

/-- **Without a repeated reply the treated group is hidden.** Two samples whose replies are all
different have the same weight, whichever groups are treated. -/
theorem renamedLaw_eq (k k' : G) {ω ω' : G × Fin n → Y} (distinct : Function.Injective ω)
    (distinct' : Function.Injective ω') : renamedLaw p q k ω = renamedLaw p q k' ω' := by
  -- For one treated group, some renaming takes one sample to the other.
  have same : ∀ (k : G) {ω ω' : G × Fin n → Y}, Function.Injective ω → Function.Injective ω' →
      renamedLaw p q k ω = renamedLaw p q k ω' := fun k ω ω' h h' => by
    let e := (Equiv.ofInjective ω h).symm.trans (Equiv.ofInjective ω' h')
    have carry : e.extendSubtype ∘ ω = ω' := funext fun x => by
      rw [Function.comp_apply, Equiv.extendSubtype_apply_of_mem e _ ⟨x, rfl⟩]
      simp [e]
    rw [← carry, renamedLaw_rename]
  -- Swapping the two groups in the sample changes which of them is treated.
  let swap : G × Fin n ≃ G × Fin n := (Equiv.swap k k').prodCongr (Equiv.refl _)
  have exchange : renamedLaw p q k' ω' = renamedLaw p q k (ω' ∘ swap) := by
    refine sum_congr rfl fun σ _ => ?_
    rw [replyPoolLaw, cellLaw, ← swap.prod_comp]
    refine prod_congr rfl fun x _ => ?_
    have moved : (swap x).1 = k' ↔ x.1 = k := by
      simp [swap, Equiv.swap_apply_eq_iff]
    simp only [armLaw, moved, Function.comp_apply]
  rw [exchange]
  exact same k distinct (distinct'.comp swap.injective)

/-- **A repeated reply is rare when no reply is likely.** If every reply has probability at most `a`
under every law, some two of the `N n` replies agree with probability at most `(N n)² a`. -/
theorem probOf_repeat_le {law : G → Y → ℝ} (hlaw : ∀ g, IsProbabilityVector (law g)) {a : ℝ}
    (rare : ∀ g y, law g y ≤ a) :
    probOf (replyPoolLaw law n) (fun ω => ¬ Function.Injective ω) ≤
      (Fintype.card G * n) ^ 2 * a := by
  have a_nonneg : ∀ x : G × Fin n, 0 ≤ a := fun x => by
    obtain ⟨y, -⟩ : ∃ y, 0 < law x.1 y := by
      by_contra none
      push Not at none
      linarith [(hlaw x.1).2, sum_nonpos fun y (_ : y ∈ univ) => none y]
    exact ((hlaw x.1).1 y).trans (rare x.1 y)
  let pairs : Finset ((G × Fin n) × (G × Fin n)) := {x | x.1 ≠ x.2}
  refine (probOf_le_sum (replyPoolLaw_isProbabilityVector hlaw n).1 pairs
    (fun x ω => ω x.1 = ω x.2) fun ω repeated => ?_).trans ?_
  · simp only [Function.Injective, not_forall] at repeated
    obtain ⟨x, x', agree, ne⟩ := repeated
    exact ⟨(x, x'), mem_filter.2 ⟨mem_univ _, ne⟩, agree⟩
  · -- Two replies agree with probability at most `a`.
    have each : ∀ x ∈ pairs, probOf (replyPoolLaw law n) (fun ω => ω x.1 = ω x.2) ≤ a :=
      fun x hx => by
        rw [probOf_replies_agree hlaw (mem_filter.1 hx).2]
        refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (rare x.2.1 y)
          ((hlaw x.1.1).1 y)).trans_eq ?_
        rw [← sum_mul, (hlaw x.1.1).2, one_mul]
    refine (sum_le_card_nsmul _ _ a each).trans ?_
    rw [nsmul_eq_mul]
    rcases pairs.eq_empty_or_nonempty with none | ⟨x, -⟩
    · rw [none, card_empty, Nat.cast_zero, zero_mul]
      rcases isEmpty_or_nonempty (G × Fin n) with empty | ⟨⟨x⟩⟩
      · have : (Fintype.card G * n : ℝ) = 0 := by
          have := Fintype.card_eq_zero (α := G × Fin n)
          rw [Fintype.card_prod, Fintype.card_fin] at this
          exact_mod_cast this
        rw [this]
        norm_num
      · exact mul_nonneg (sq_nonneg _) (a_nonneg x)
    · refine mul_le_mul_of_nonneg_right ?_ (a_nonneg x.1)
      have size : #pairs ≤ (Fintype.card G * n) ^ 2 := (card_le_univ _).trans_eq (by
        simp only [Fintype.card_prod, Fintype.card_fin, sq])
      exact_mod_cast size

omit [DecidableEq Y] in
/-- **Without repeated replies a rule can only guess.** Let every reply have
probability at most `a` under `p` and under `q`. Suppose one rule names the treated group at error
`δ` for all renamings `p ∘ σ`, `q ∘ σ` of the two laws. Then `1 - δ ≤ 1/N + (N n)² a`. -/
theorem success_unknown_laws_le [Nonempty G] (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {a : ℝ} (rare_p : ∀ y, p y ≤ a) (rare_q : ∀ y, q y ≤ a) {δ : ℝ}
    {ψ : (G → Fin n → Y) → G → ℝ} (hψ : IsDecisionRule ψ)
    (names : ∀ (σ : Equiv.Perm Y) (k : G), errorProb (namingLaw (p ∘ σ) (q ∘ σ) n) ψ k ≤ δ) :
    1 - δ ≤ 1 / Fintype.card G + (Fintype.card G * n) ^ 2 * a := by
  classical
  let sample := Equiv.curry G (Fin n) Y
  have renamed : ∀ {r : Y → ℝ}, IsProbabilityVector r → ∀ σ : Equiv.Perm Y,
      IsProbabilityVector (r ∘ σ) := fun hr σ =>
    ⟨fun y => hr.1 _, (Equiv.sum_comp σ _).trans hr.2⟩
  have laws : ∀ (σ : Equiv.Perm Y) (k g : G), IsProbabilityVector (armLaw (p ∘ σ) (q ∘ σ) k g) :=
    fun σ k g => by
      unfold armLaw
      split_ifs
      exacts [renamed hp σ, renamed hq σ]
  -- The success of the rule, split by whether some reply repeats.
  have success : ∀ (σ : Equiv.Perm Y) (k : G), 1 - δ ≤ (Fintype.card G * n) ^ 2 * a +
      ∑ ω with Function.Injective ω,
        replyPoolLaw (armLaw (p ∘ σ) (q ∘ σ) k) n ω * ψ (sample ω) k := fun σ k => by
    have pool := replyPoolLaw_isProbabilityVector (laws σ k) n
    -- The success is one minus the error.
    have mean : 1 - δ ≤ ∑ ω, replyPoolLaw (armLaw (p ∘ σ) (q ∘ σ) k) n ω * ψ (sample ω) k := by
      have := names σ k
      rw [errorProb, testMean, ← Equiv.sum_comp sample] at this
      refine (by linarith : 1 - δ ≤ _).trans (sum_le_sum fun ω _ => le_of_eq ?_)
      congr 1
      simp only [namingLaw, cellLaw, iidLaw, replyPoolLaw, Fintype.prod_prod_type]
      rfl
    -- On samples with a repeated reply we bound the rule by `1`.
    rw [← sum_filter_add_sum_filter_not univ fun ω : G × Fin n → Y => Function.Injective ω] at mean
    refine mean.trans ((add_comm _ _).trans_le (add_le_add_left ?_ _))
    refine le_trans ?_ (probOf_repeat_le (laws σ k) (n := n) (a := a) fun g y => ?_)
    · simp only [probOf, mul_ite, mul_one, mul_zero, ← sum_filter]
      exact sum_le_sum fun ω _ => mul_le_of_le_one_right (pool.1 ω)
        ((single_le_sum (fun j _ => (hψ _).1 j) (mem_univ k)).trans_eq (hψ _).2)
    · unfold armLaw
      split_ifs
      exacts [rare_p _, rare_q _]
  -- Over all renamings and all treated groups, the samples without a repeat give one success.
  have chance : ∑ k, ∑ σ : Equiv.Perm Y, ∑ ω with Function.Injective ω,
      replyPoolLaw (armLaw (p ∘ σ) (q ∘ σ) k) n ω * ψ (sample ω) k ≤
        Fintype.card (Equiv.Perm Y) := by
    let k₀ := Classical.arbitrary G
    have weight : ∀ k ω, Function.Injective ω →
        ∑ σ : Equiv.Perm Y, replyPoolLaw (armLaw (p ∘ σ) (q ∘ σ) k) n ω * ψ (sample ω) k =
          renamedLaw p q k₀ ω * ψ (sample ω) k := fun k ω distinct => by
      rw [← sum_mul, renamedLaw_eq k₀ k distinct distinct, renamedLaw]
    calc _ = ∑ ω with Function.Injective ω, ∑ k, renamedLaw p q k₀ ω * ψ (sample ω) k := by
          rw [sum_comm (s := {ω | Function.Injective ω})]
          exact sum_congr rfl fun k _ => sum_comm.trans
            (sum_congr rfl fun ω hω => weight k ω (mem_filter.1 hω).2)
      _ = ∑ ω with Function.Injective ω, renamedLaw p q k₀ ω :=
          sum_congr rfl fun ω _ => by rw [← mul_sum, (hψ _).2, mul_one]
      _ ≤ ∑ ω, renamedLaw p q k₀ ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun ω _ _ => sum_nonneg fun σ _ =>
            (replyPoolLaw_isProbabilityVector (laws σ k₀) n).1 ω
      _ = Fintype.card (Equiv.Perm Y) := by
          simp only [renamedLaw]
          rw [sum_comm, sum_congr rfl fun σ _ =>
            (replyPoolLaw_isProbabilityVector (laws σ k₀) n).2]
          simp
  -- Add the bounds `success` over all groups and renamings, and divide by their number.
  have total := sum_le_sum fun k (_ : k ∈ (univ : Finset G)) =>
    sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm Y))) => success σ k
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at total
  have groups : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have renamings : (0 : ℝ) < Fintype.card (Equiv.Perm Y) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ (mul_pos groups renamings)
  rw [mul_add, mul_one_div, mul_div_cancel_left₀ _ groups.ne']
  linarith

end Renaming

/-! ### Order `√m` replies are necessary -/

/-- The **uniform law** on a set `A` of replies. -/
noncomputable def uniformOn {m : ℕ} (A : Finset (Fin m)) (y : Fin m) : ℝ :=
  if y ∈ A then 1 / #A else 0

/-- The uniform law on a nonempty set is a probability vector. -/
theorem uniformOn_isProbabilityVector {m : ℕ} {A : Finset (Fin m)} (hA : A.Nonempty) :
    IsProbabilityVector (uniformOn A) := by
  have size : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  refine ⟨fun y => ?_, ?_⟩
  · unfold uniformOn
    split_ifs <;> positivity
  · simp only [uniformOn, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp

/-- **A rule that works for all pairs of laws needs order `√m` replies.** There are three groups
with `n` replies each, out of `m ≥ 2` possible replies. If one rule names the treated group with
error at most `1/10` for every pair of laws at total variation at least `1/4`, then `n ≥ √m / 10`.
-/
theorem replies_unknown_laws_ge {m n : ℕ} (two : 2 ≤ m)
    {ψ : (Fin 3 → Fin n → Fin m) → Fin 3 → ℝ} (hψ : IsDecisionRule ψ)
    (names : ∀ p q : Fin m → ℝ, IsProbabilityVector p → IsProbabilityVector q →
      1 / 4 ≤ totalVariationDist p q → ∀ k, errorProb (namingLaw p q n) ψ k ≤ 1 / 10) :
    1 / 10 * √m ≤ n := by
  -- One law lives on the first half of the replies, the other on the second half.
  let A : Finset (Fin m) := {y | y.val < m / 2}
  have sizeA : #A = m / 2 := by
    rw [Fin.card_filter_val_lt]
    omega
  have sizeB : #Aᶜ = m - m / 2 := by rw [card_compl, sizeA, Fintype.card_fin]
  -- Rounding down costs little: `m / 2` rounded down is at least `m / 3`.
  have half : (m : ℝ) / 3 ≤ (m / 2 : ℕ) := by
    have : m ≤ 3 * (m / 2) := by omega
    have : (m : ℝ) ≤ 3 * (m / 2 : ℕ) := by exact_mod_cast this
    linarith
  have m_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have half_pos : (0 : ℝ) < (m / 2 : ℕ) := by linarith
  have rare : ∀ B : Finset (Fin m), m / 2 ≤ #B → ∀ y, uniformOn B y ≤ 1 / (m / 2 : ℕ) :=
    fun B size y => by
      unfold uniformOn
      split_ifs
      · exact one_div_le_one_div_of_le half_pos (by exact_mod_cast size)
      · positivity
  have probA := uniformOn_isProbabilityVector (card_pos.1 (by omega : 0 < #A))
  have probB := uniformOn_isProbabilityVector (card_pos.1 (by omega : 0 < #Aᶜ))
  have bound := success_unknown_laws_le (G := Fin 3) (n := n) (δ := 1 / 10) probA probB
    (rare A (by omega)) (rare Aᶜ (by omega)) hψ fun σ k => by
      have renamed : ∀ {r : Fin m → ℝ}, IsProbabilityVector r → IsProbabilityVector (r ∘ σ) :=
        fun hr => ⟨fun y => hr.1 _, (Equiv.sum_comp σ _).trans hr.2⟩
      refine names _ _ (renamed probA) (renamed probB) ?_ k
      rw [UniformDiscovery.totalVariationDist_eq_one_of_disjoint (renamed probA) (renamed probB)
        fun y => ?_]
      · norm_num
      · simp only [Function.comp_apply, uniformOn, mem_compl]
        by_cases h : σ y ∈ A <;> simp [h]
  -- Solve `9/10 ≤ 1/3 + (3 n)² / ⌊m/2⌋` for `n`.
  rw [Fintype.card_fin, mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ half_pos] at bound
  push_cast at bound
  have square : (1 / 10 * √m) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt m_pos.le]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg n) two_ne_zero).1 square

/-- The statement `SupportSizeLowerBound` holds, with the constant `1/10`. -/
theorem supportSizeLowerBound : SupportSizeLowerBound :=
  ⟨1 / 10, by norm_num, fun _ _ two ⟨_, hψ, names⟩ => replies_unknown_laws_ge two hψ names⟩

/-! ### The plug-in search -/

/-- The **plug-in search works for all laws** with `n` replies per prompt. There are three prompts,
each its own group, and `m` possible replies. The search uses the one characterization `Λ`. Whenever
the laws `p` and `q` are at total variation at least `1/4`, it finds the best group with error at
most `1/10`, whichever prompt is treated. -/
def PluginWorksForAllLaws {m K : ℕ} (Λ : Characterization (Fin m) K) (n : ℕ) : Prop :=
  ∀ p q : Fin m → ℝ, IsProbabilityVector p → IsProbabilityVector q →
    1 / 4 ≤ totalVariationDist p q →
      PluginFindsBestGroup {finestGrouping (by simp : 2 ≤ Fintype.card (Fin 3))} {Λ}
        (Set.range fun c : Fin 3 => {c}) p q (1 / 10) n

/-- **Order `m` replies are enough for the plug-in search, and order `√m` are necessary.** Let `Λ`
be one-to-one, so there are `m` score vectors.

* If `3 · 2^m exp(-n / 256) ≤ 1/10`, the plug-in search works for all laws. So order `m` replies are
  enough.
* If the plug-in search works for all laws, then `n ≥ √m / 10`. -/
theorem plugin_all_laws_two_sided {m n K : ℕ} (two : 2 ≤ m) {Λ : Characterization (Fin m) K}
    (inj : Function.Injective Λ.score) :
    (3 * 2 ^ m * Real.exp (-(n / 256)) ≤ 1 / 10 → PluginWorksForAllLaws Λ n) ∧
      (PluginWorksForAllLaws Λ n → 1 / 10 * √m ≤ n) := by
  have only : ∀ {p q : Fin m → ℝ}, ∀ Λ' ∈ ({Λ} : Set (Characterization (Fin m) K)),
      lawTV (behaviorLaw Λ' p) (behaviorLaw Λ' q) ≤ lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) :=
    fun Λ' h => by rw [Set.mem_singleton_iff.1 h]
  constructor
  · intro enough p q hp hq far
    refine oneTreated_plugin (by simp) hp hq rfl only (m := m)
      (fun Λ' _ => card_image_le.trans (by simp)) (le_trans ?_ enough)
    rw [card_replySplits_singleton, lawTV_eq_tv_of_injective inj, Fintype.card_fin]
    have square : (1 / 4 : ℝ) ^ 2 ≤ totalVariationDist p q ^ 2 :=
      pow_le_pow_left₀ (by norm_num) far 2
    -- The margin is half of the total variation, so its square over `4` is at least `1 / 256`.
    have exponent : (n : ℝ) / 256 ≤
        n * (((1 - 1 / (((3 : ℕ) : ℝ) - 1)) * totalVariationDist p q) ^ 2 / 4) := by
      have n_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left square n_nonneg]
    push_cast
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg exponent)) (by positivity)
  · intro works
    -- The search returns a group with one prompt. Answer with that prompt.
    refine replies_unknown_laws_ge two (ψ := relabelRule (pointRule (pluginGroup
      {finestGrouping (by simp : 2 ≤ Fintype.card (Fin 3))} {Λ})) promptOf)
      (relabelRule_isDecisionRule (pointRule_isDecisionRule _) _) fun p q hp hq far k => ?_
    refine errorProb_promptOf_le (by simp) hp hq (H := {Λ}) rfl ?_ (pointRule_isDecisionRule _) k
      (works p q hp hq far {k} ⟨k, rfl⟩)
    rw [lawTV_eq_tv_of_injective inj]
    linarith

/-- **Sanity check.** Take `10000` possible replies and a one-to-one axis. For some number of
replies per prompt the plug-in search works for all laws, and it never works for all laws with fewer
than `10`. -/
theorem plugin_all_laws_nondegenerate :
    (∃ n, PluginWorksForAllLaws (injectiveAxes (Fin 10000) 1) n) ∧
      ∀ n, PluginWorksForAllLaws (injectiveAxes (Fin 10000) 1) n → 10 ≤ n := by
  have both := fun n => plugin_all_laws_two_sided (m := 10000) (n := n) (by norm_num)
    (injectiveAxes_injective (Y := Fin 10000) one_pos)
  constructor
  · -- The error bound tends to zero, so some `n` is large enough.
    have rate : Filter.Tendsto (fun n : ℕ => 3 * 2 ^ 10000 * Real.exp (-((n : ℝ) / 256)))
        Filter.atTop (nhds (3 * 2 ^ 10000 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).const_mul _
    rw [mul_zero] at rate
    obtain ⟨n, small⟩ := (rate.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 10)).exists
    exact ⟨n, (both n).1 small⟩
  · intro n works
    have needed := (both n).2 works
    rw [show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at needed
    exact_mod_cast (by linarith : (10 : ℝ) ≤ n)

end LeanInterp.DifferentialTreatment
