import LeanInterp.DifferentialTreatment.ConsistentDiscoveryDivergence
import LeanInterp.DifferentialTreatment.UniformDiscoveryTV

/-!
# Discovery with total variation: an explicit rate (our addition to CDT, Eq. 1)

`ConsistentDiscoveryDivergence.lean` shows that the search of Eq. 1 is consistent for every
continuous divergence, without a rate. Here we take `D = TV`, the total variation distance between
behavior laws, and bound the error at every number of rounds.

* **TV is continuous** (`continuous_discoveryObjective_lawTV`), so the search of Eq. 1 with
  `D = TV` is consistent with no hypothesis on `D` (`search_tv_tendsto`).
* **Empirical laws converge in TV** (`prob_tv_ge_le`). For a readout with `m` possible values, the
  empirical law is `s` or more away from the truth in total variation with probability at most
  `2^m exp(-2 n s²)`.
* **Error of the search** (`prob_tv_wrong_le`, `search_tv_wrong_le`). Suppose a set `S` of
  candidates has margin `γ` in total variation. A plug-in maximizer lies outside `S` with
  probability at most `|F| 2^(m + 1) exp(-n γ² / 8)`. Here `m` bounds the number of score vectors a
  description can give. The number of possible replies, which is huge, does not enter.
* **Yes/no axes** (`card_scoreVectors_le` of `UniformDiscoveryTV.lean`). A description with `K`
  yes/no axes gives at most `2^K` score vectors.
* **Worked example** (`search_tv_nondegenerate`). Three groups, one of them treated. After `3584`
  rounds the search names the treated group with probability at least `19/20`.

**Known results.** The bound in total variation is the inequality of Bretagnolle, Huber and Carol
(see van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 1996, Proposition
A.6.6). The proof here is the usual one: the distance is the largest difference over events, and
there are `2^m` events. `UniformDiscoveryTV.lean` proves the same kind of bound for a pool of
independent replies. Here the replies of one round may depend on each other.

## Main declarations

* `continuous_discoveryObjective_lawTV`, `search_tv_tendsto`.
* `half_sum_abs_eq`, `prob_tv_ge_le`, `behaviorLaw_roundLaw`, `behaviorLaw_empiricalLaw`.
* `abs_discoveryObjective_lawTV_sub_le`, `prob_tv_wrong_le`, `search_tv_wrong_le`.
* `threeGroupLaw`, `search_tv_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Real Filter Topology

variable {Z Y F : Type*} [Fintype Z] {K : ℕ}

/-! ### Consistency with total variation -/

section Continuity

variable [Fintype Y]

/-- **The total variation objective is continuous** in the two reply laws, for every description. -/
theorem continuous_discoveryObjective_lawTV (Λ : Characterization Y K) :
    Continuous fun p : (Y → ℝ) × (Y → ℝ) => discoveryObjective lawTV p.1 p.2 Λ := by
  simp only [discoveryObjective, lawTV_behaviorLaw, behaviorLaw]
  fun_prop

/-- **The search of Eq. 1 with total variation is consistent.** The setting is that of
`search_tendsto_isBest`, with no hypothesis left on the divergence: every pair `(U, h)` that
maximizes the plug-in total variation solves Eq. 1 with probability tending to `1`. -/
theorem search_tv_tendsto [DecidableEq Y] {A ι : Type*} [Fintype A] [DecidableEq A] [Finite ι]
    [Nonempty (A × ι)] {law : A → Y → ℝ} (hlaw : ∀ U, IsProbabilityVector (law U))
    {rest : A → Finset A} (some_peer : ∀ U, (rest U).Nonempty) (Λ : ι → Characterization Y K) :
    Tendsto (fun n => roundProb (cellLaw (armLaw law rest)) n fun zs =>
      ∀ c : A × ι, IsBest (fun c' => pluginObjective lawTV zs (searchCandidate Λ c')) c →
        IsBest (fun c' : A × ι =>
          discoveryObjective lawTV (law c'.1) (peerLaw law rest c'.1) (Λ c'.2)) c) atTop (𝓝 1) :=
  search_tendsto_isBest lawTV hlaw some_peer Λ fun _ =>
    (continuous_discoveryObjective_lawTV _).continuousAt

end Continuity

/-! ### Empirical laws converge in total variation -/

section Concentration

variable {S : Type*} [DecidableEq S]

omit [DecidableEq S] in
/-- Half the sum of absolute differences of two functions with equal totals is the sum of the
positive differences. -/
theorem half_sum_abs_eq {T : Finset S} {a b : S → ℝ} (mass : ∑ t ∈ T, a t = ∑ t ∈ T, b t) :
    (1 / 2) * ∑ t ∈ T, |a t - b t| = ∑ t ∈ T with b t < a t, (a t - b t) := by
  have split : ∀ t, |a t - b t| =
      2 * (if b t < a t then a t - b t else 0) - (a t - b t) := fun t => by
    split_ifs with h
    · rw [abs_of_pos (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  have positive : ∑ t ∈ T with b t < a t, (a t - b t) =
      ∑ t ∈ T, if b t < a t then a t - b t else 0 := sum_filter _ _
  rw [positive, sum_congr rfl fun t _ => split t, sum_sub_distrib, ← mul_sum, sum_sub_distrib, mass]
  ring

/-- The mass that the law of a readout gives to a set of values is the probability that the readout
falls in the set. -/
private theorem sum_roundLaw_mem (q : Z → ℝ) (r : Z → S) (A : Finset S) :
    ∑ t ∈ A, roundLaw q r t = testMean q fun z => if r z ∈ A then 1 else 0 := by
  simp only [roundLaw, testMean]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by simp

omit [Fintype Z] in
/-- The mass that the empirical law gives to a set of values is the share of rounds whose readout
falls in the set. -/
private theorem sum_empiricalLaw_mem (r : Z → S) {n : ℕ} (zs : Fin n → Z) (A : Finset S) :
    ∑ t ∈ A, empiricalLaw r zs t = (∑ k, if r (zs k) ∈ A then (1 : ℝ) else 0) / n := by
  simp only [sampleLaw]
  rw [← sum_div, sum_comm]
  exact congrArg (· / _) (sum_congr rfl fun k _ => by simp)

/-- **Rounds are a reply pool with one group.** Drawing `n` rounds from `q` is drawing `n` replies
for a single group whose reply law is `q`. -/
theorem roundProb_eq_pool (q : Z → ℝ) (n : ℕ) (E : (Fin n → Z) → Prop)
    [DecidablePred fun ω : Unit × Fin n → Z => E fun k => ω ((), k)] :
    roundProb q n E = probOf (UniformDiscovery.replyPoolLaw (fun _ : Unit => q) n)
      fun ω => E fun k => ω ((), k) := by
  classical
  let e : (Unit × Fin n → Z) ≃ (Fin n → Z) :=
    (Equiv.uniqueProd (Fin n) Unit).arrowCongr (Equiv.refl Z)
  rw [roundProb_eq_probOf]
  refine (Fintype.sum_equiv e _ _ fun ω => ?_).symm
  have weight : UniformDiscovery.replyPoolLaw (fun _ : Unit => q) n ω = iidLaw q n (e ω) := by
    simp only [UniformDiscovery.replyPoolLaw, cellLaw, iidLaw, Fintype.prod_prod_type,
      Fintype.prod_unique]
    rfl
  rw [weight]
  congr 1
  by_cases h : E (e ω)
  · rw [ite_eq_left h, ite_eq_left (show E fun k => ω ((), k) from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬E fun k => ω ((), k) from h)]

/-- **Empirical laws of a readout converge in total variation.** If the readout `r` takes its values
in the finite set `T`, the empirical law over `n` rounds is `s ≥ 0` or more away from the true law
in total variation with probability at most `2^|T| exp(-2 n s²)`. This is
`UniformDiscovery.empiricalLaw_viewTV_tail` for the view `r` of one round. -/
theorem prob_tv_ge_le {q : Z → ℝ} (hq : IsProbabilityVector q) {r : Z → S} {T : Finset S}
    (values : ∀ z, r z ∈ T) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    roundProb q n (fun zs => s ≤ (1 / 2) * ∑ t ∈ T, |empiricalLaw r zs t - roundLaw q r t|) ≤
      2 ^ #T * Real.exp (-(n * (2 * s ^ 2))) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · refine (roundProb_le_one hq _).trans ?_
    simpa using one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)
  have image : univ.image r ⊆ T := image_subset_iff.2 fun z _ => values z
  -- The distance between the laws of the readout is that of the round laws seen through `r`.
  have view : ∀ zs : Fin n → Z, (1 / 2) * ∑ t ∈ T, |empiricalLaw r zs t - roundLaw q r t| =
      UniformDiscovery.viewTV r (sampleLaw zs) q := fun zs => by
    have entry : ∀ t, ∑ z with r z = t, (sampleLaw zs z - q z) =
        empiricalLaw r zs t - roundLaw q r t := fun t => by
      rw [sum_sub_distrib]
      congr 1
      · simp only [sampleLaw, ← sum_div]
        rw [sum_comm]
        exact congrArg (· / _) (sum_congr rfl fun k _ => by simp [sum_ite_eq])
      · simp only [roundLaw, mul_ite, mul_one, mul_zero, sum_filter]
    rw [UniformDiscovery.viewTV]
    simp only [entry]
    congr 1
    refine (sum_subset image fun t _ out => ?_).symm
    have never : ∀ z, r z ≠ t := fun z h => out (h ▸ mem_image_of_mem r (mem_univ z))
    simp [sampleLaw, roundLaw, never]
  simp only [view]
  rw [roundProb_eq_pool]
  refine (UniformDiscovery.empiricalLaw_viewTV_tail r (fun _ => hq) pos () hs).trans ?_
  rw [show -2 * (n : ℝ) * s ^ 2 = -(n * (2 * s ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_le_card image))
    (Real.exp_pos _).le

end Concentration

/-! ### The error of the search -/

section Error

variable [Fintype Y] [DecidableEq Y]

/-- Scoring the replies of a readout gives the readout of the scores: the behavior law of
`roundLaw q r` is the law of `Λ ∘ r`. -/
theorem behaviorLaw_roundLaw (Λ : Characterization Y K) (q : Z → ℝ) (r : Z → Y) :
    behaviorLaw Λ (roundLaw q r) = roundLaw q (Λ.score ∘ r) := by
  funext v
  rw [behaviorLaw, sum_roundLaw_mem]
  simp only [mem_filter, mem_univ, true_and, testMean, roundLaw, Function.comp]

omit [Fintype Z] in
/-- The behavior law of an empirical reply law is the empirical law of the scores. -/
theorem behaviorLaw_empiricalLaw (Λ : Characterization Y K) (r : Z → Y) {n : ℕ}
    (zs : Fin n → Z) : behaviorLaw Λ (empiricalLaw r zs) = empiricalLaw (Λ.score ∘ r) zs := by
  funext v
  rw [behaviorLaw, sum_empiricalLaw_mem]
  simp only [mem_filter, mem_univ, true_and, sampleLaw, Function.comp]

omit [Fintype Z] [DecidableEq Y] in
/-- **The total variation objective moves by at most the sum of the two estimation errors**, each in
total variation between behavior laws. -/
theorem abs_discoveryObjective_lawTV_sub_le (Λ : Characterization Y K) (p' q' p q : Y → ℝ) :
    |discoveryObjective lawTV p' q' Λ - discoveryObjective lawTV p q Λ| ≤
      lawTV (behaviorLaw Λ p') (behaviorLaw Λ p) + lawTV (behaviorLaw Λ q') (behaviorLaw Λ q) := by
  simp only [discoveryObjective, lawTV_behaviorLaw, ← mul_sub, ← mul_add, ← sum_sub_distrib,
    ← sum_add_distrib]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_))
    (by norm_num)
  set a := behaviorLaw Λ p v
  set b := behaviorLaw Λ q v
  set a' := behaviorLaw Λ p' v
  set b' := behaviorLaw Λ q' v
  calc |(|a' - b'| - |a - b|)| ≤ |a' - b' - (a - b)| := abs_abs_sub_abs_le _ _
    _ = |(a' - a) - (b' - b)| := by congr 1; ring
    _ ≤ |a' - a| + |b' - b| := abs_sub _ _

/-- The plug-in estimate of a behavior law is `s` or more away in total variation with probability
at most `2^m exp(-2 n s²)`, where `m` bounds the number of score vectors. -/
private theorem prob_behaviorLaw_tv_le {q : Z → ℝ} (hq : IsProbabilityVector q)
    (Λ : Characterization Y K) (r : Z → Y) {m : ℕ} (scores : #(univ.image Λ.score) ≤ m) {s : ℝ}
    (hs : 0 ≤ s) (n : ℕ) : roundProb q n (fun zs => s ≤
      lawTV (behaviorLaw Λ (empiricalLaw r zs)) (behaviorLaw Λ (roundLaw q r))) ≤
        2 ^ m * Real.exp (-(n * (2 * s ^ 2))) := by
  have finite : ∀ zs : Fin n → Z,
      lawTV (behaviorLaw Λ (empiricalLaw r zs)) (behaviorLaw Λ (roundLaw q r)) =
        (1 / 2) * ∑ t ∈ univ.image Λ.score,
          |empiricalLaw (Λ.score ∘ r) zs t - roundLaw q (Λ.score ∘ r) t| := fun zs => by
    rw [lawTV_behaviorLaw, behaviorLaw_roundLaw, behaviorLaw_empiricalLaw]
  simp only [finite]
  refine (prob_tv_ge_le hq (T := univ.image Λ.score)
    (fun z => mem_image_of_mem _ (mem_univ _)) hs n).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two scores) (Real.exp_pos _).le

/-- **Error of discovery with total variation.** Suppose the set `S` of candidates has margin
`γ ≥ 0` in the objective of Eq. 1 with `D = TV`, and every description gives at most `m` different
score vectors. After `n` rounds some maximizer of the plug-in objective lies outside `S` with
probability at most `|F| 2^(m + 1) exp(-n γ² / 8)`. -/
theorem prob_tv_wrong_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q)
    (cand : F → DivergenceCandidate Z Y K) {m : ℕ}
    (scores : ∀ e, #(univ.image (cand e).description.score) ≤ m) {S : Set F} {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasMargin (fun e => populationObjective lawTV q (cand e)) S γ) (n : ℕ) :
    roundProb q n (fun zs => ∃ e, e ∉ S ∧
        IsBest (fun e' => pluginObjective lawTV zs (cand e')) e) ≤
      Fintype.card F * 2 ^ (m + 1) * Real.exp (-(n * (γ ^ 2 / 8))) := by
  set readout : F × Bool → Z → Y := fun x =>
    if x.2 then (cand x.1).groupReply else (cand x.1).restReply
  set error : F × Bool → (Fin n → Z) → ℝ := fun x zs =>
    lawTV (behaviorLaw (cand x.1).description (empiricalLaw (readout x) zs))
      (behaviorLaw (cand x.1).description (roundLaw q (readout x)))
  have cover : ∀ zs : Fin n → Z,
      (∃ e, e ∉ S ∧ IsBest (fun e' => pluginObjective lawTV zs (cand e')) e) →
        ∃ x ∈ (univ : Finset (F × Bool)), γ / 4 ≤ error x zs := by
    rintro zs ⟨e, outside, best⟩
    by_contra none
    push Not at none
    refine outside (mem_of_isBest_of_close margin (fun e' => ?_) best)
    have group := none (e', true) (mem_univ _)
    have other := none (e', false) (mem_univ _)
    refine (abs_discoveryObjective_lawTV_sub_le _ _ _ _ _).trans_lt ?_
    simp only [error, readout, ite_true, Bool.false_eq_true, ite_false] at group other
    linarith
  refine (roundProb_mono hq cover).trans ((roundProb_exists_le hq _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun x _ => prob_behaviorLaw_tv_le hq _ (readout x)
    (scores x.1) (by linarith : 0 ≤ γ / 4) n).trans_eq ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
    show (n : ℝ) * (2 * (γ / 4) ^ 2) = n * (γ ^ 2 / 8) by ring]
  push_cast
  ring

/-- **Error of the search of Eq. 1 with total variation.** The setting is that of
`search_tendsto_isBest`. If the set `S` of pairs `(U, h)` has margin `γ ≥ 0`, some plug-in maximizer
lies outside `S` with probability at most `|A| |ι| 2^(m + 1) exp(-n γ² / 8)`, where `|A|` counts the
groups and `|ι|` the descriptions. -/
theorem search_tv_wrong_le {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] {law : A → Y → ℝ}
    (hlaw : ∀ U, IsProbabilityVector (law U)) {rest : A → Finset A}
    (some_peer : ∀ U, (rest U).Nonempty) (Λ : ι → Characterization Y K) {m : ℕ}
    (scores : ∀ h, #(univ.image (Λ h).score) ≤ m) {S : Set (A × ι)} {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasMargin
      (fun c : A × ι => discoveryObjective lawTV (law c.1) (peerLaw law rest c.1) (Λ c.2)) S γ)
    (n : ℕ) : roundProb (cellLaw (armLaw law rest)) n (fun zs => ∃ c, c ∉ S ∧
        IsBest (fun c' => pluginObjective lawTV zs (searchCandidate Λ c')) c) ≤
      Fintype.card A * Fintype.card ι * 2 ^ (m + 1) * Real.exp (-(n * (γ ^ 2 / 8))) := by
  have bound := prob_tv_wrong_le
    (cellLaw_isProbabilityVector (armLaw_isProbabilityVector hlaw some_peer))
    (searchCandidate Λ) (fun c => scores c.2) hγ
    (by simpa only [populationObjective_searchCandidate lawTV hlaw some_peer Λ] using margin) n
  simpa only [Fintype.card_prod, Nat.cast_mul] using bound

end Error

/-! ### A worked example -/

/-- Three groups. Group `0` is treated and gets the replies `(1/4, 3/4)`. The other two get
`(1/2, 1/2)`. -/
noncomputable def threeGroupLaw (U : Fin 3) : Fin 2 → ℝ := if U = 0 then skewLaw else evenLaw

/-- The objective of Eq. 1 with `D = TV` in the example: `1/4` for the treated group. The untreated
groups get `1/8`, because their rest contains the treated group. -/
theorem objective_threeGroupLaw (U : Fin 3) :
    discoveryObjective lawTV (threeGroupLaw U)
      (peerLaw threeGroupLaw (fun V => univ.erase V) U) secondReplyAxis =
        if U = 0 then 1 / 4 else 1 / 8 := by
  have image : univ.image secondReplyAxis.score = {fun _ => 0, fun _ => 1} := by
    ext v
    simp [secondReplyAxis, eq_comm, Fin.exists_fin_two]
  have distinct : (fun _ : Fin 1 => (0 : ℝ)) ≠ fun _ => 1 := fun h => by
    simpa using congrFun h 0
  have atZero : ∀ p : Fin 2 → ℝ, behaviorLaw secondReplyAxis p (fun _ => 0) = p 0 := fun p => by
    have fiber : (univ.filter fun y => secondReplyAxis.score y = fun _ => 0) = {0} := by
      ext y
      fin_cases y <;> simp [secondReplyAxis, funext_iff]
    rw [behaviorLaw, fiber, sum_singleton]
  have atOne : ∀ p : Fin 2 → ℝ, behaviorLaw secondReplyAxis p (fun _ => 1) = p 1 := fun p => by
    have fiber : (univ.filter fun y => secondReplyAxis.score y = fun _ => 1) = {1} := by
      ext y
      fin_cases y <;> simp [secondReplyAxis, funext_iff]
    rw [behaviorLaw, fiber, sum_singleton]
  have peers : ∀ V : Fin 3, univ.erase V = ![{1, 2}, {0, 2}, {0, 1}] V := by decide
  rw [discoveryObjective, lawTV_behaviorLaw, image, sum_pair distinct]
  simp only [atZero, atOne, peerLaw_apply, peers]
  fin_cases U <;> norm_num [threeGroupLaw, skewLaw, evenLaw, abs_of_pos, abs_of_neg]

/-- `exp 7 > 480`, since `e > 2.7`. -/
private theorem exp_seven_gt : (480 : ℝ) < Real.exp 7 := by
  have e : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have power : (2.7 : ℝ) ^ 7 < Real.exp 1 ^ 7 := pow_lt_pow_left₀ e (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul] at power
  norm_num at power ⊢
  linarith

/-- **Sanity check, with explicit numbers.** Three groups, one of them treated, one yes/no axis. The
treated group leads by the margin `1/8` in total variation. After `3584` rounds every plug-in
maximizer names the treated group with probability at least `19/20`. -/
theorem search_tv_nondegenerate :
    (∀ U, IsProbabilityVector (threeGroupLaw U)) ∧
      19 / 20 ≤ roundProb (cellLaw (armLaw threeGroupLaw fun V => univ.erase V)) 3584
        fun zs => ∀ c : Fin 3 × Unit, IsBest (fun c' => pluginObjective lawTV zs
          (searchCandidate (fun _ => secondReplyAxis) c')) c → c.1 = 0 := by
  have prob : ∀ U, IsProbabilityVector (threeGroupLaw U) := fun U => by
    unfold threeGroupLaw
    split_ifs
    · exact singleReply_nondegenerate.1
    · exact singleReply_nondegenerate.2.1
  have peers : ∀ U : Fin 3, (univ.erase U).Nonempty := by decide
  refine ⟨prob, ?_⟩
  have wrong := search_tv_wrong_le prob (rest := fun V => univ.erase V) peers
    (fun _ : Unit => secondReplyAxis) (m := 2) (fun _ => by
      simpa using UniformDiscovery.card_scoreVectors_le secondReplyAxis fun y j => by
        fin_cases y <;> simp [secondReplyAxis])
    (S := {c | c.1 = 0}) (γ := 1 / 8) (by norm_num) ⟨(0, ()), fun c hc => by
      dsimp only
      rw [objective_threeGroupLaw, objective_threeGroupLaw, ite_eq_left rfl,
        ite_eq_right (show ¬ c.1 = 0 from hc)]
      norm_num⟩ 3584
  have small : ((Fintype.card (Fin 3) : ℕ) : ℝ) * ((Fintype.card Unit : ℕ) : ℝ) * 2 ^ (2 + 1) *
      Real.exp (-((3584 : ℕ) * ((1 / 8 : ℝ) ^ 2 / 8))) ≤ 1 / 20 := by
    rw [show -(((3584 : ℕ) : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8)) = -7 by norm_num, Real.exp_neg,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 7) (by norm_num)]
    norm_num
    linarith [exp_seven_gt]
  have complement := roundProb_add_not
    (cellLaw_isProbabilityVector (armLaw_isProbabilityVector prob peers))
    fun zs : Fin 3584 → Fin 3 × Bool → Fin 2 => ∀ c : Fin 3 × Unit,
      IsBest (fun c' => pluginObjective lawTV zs
        (searchCandidate (fun _ => secondReplyAxis) c')) c → c.1 = 0
  have same : roundProb (cellLaw (armLaw threeGroupLaw fun V => univ.erase V)) 3584
      (fun zs => ¬ ∀ c : Fin 3 × Unit, IsBest (fun c' => pluginObjective lawTV zs
        (searchCandidate (fun _ => secondReplyAxis) c')) c → c.1 = 0) ≤ 1 / 20 := by
    refine (roundProb_mono (cellLaw_isProbabilityVector
      (armLaw_isProbabilityVector prob peers)) fun zs fail => ?_).trans (wrong.trans small)
    push Not at fail
    obtain ⟨c, best, other⟩ := fail
    exact ⟨c, other, best⟩
  linarith

end LeanInterp.DifferentialTreatment.Consistency
