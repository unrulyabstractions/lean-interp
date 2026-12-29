import LeanInterp.DifferentialTreatment.MinimaxDiscoveryFano

/-!
# Naming the treated group: the upper bound and the gap (our addition)

`MinimaxDiscoveryFano.lean` shows that naming one treated group among `N` needs of order
`log N / D(p ‖ q)` replies per group. This file gives a rule that needs of order `log N / TV²`, and
compares the two. Here `p` is the reply law of the treated group, `q` that of the others, and `TV`
is their total variation. The laws differ, and `δ > 0`. A **floor** is a number `m > 0` with
`q ≥ m`.

**The rule.** Score each reply, add up the scores of each group, and name a group with the largest
total (`topScoreRule`). For any score `g` and any threshold `T`, the rule errs only if the treated
group's total is at most `T` or some other group's total reaches `T`. The union bound gives
`error ≤ P(treated total ≤ T) + (N - 1) P(untreated total ≥ T)` (`topScoreRule_error_le`).

**The upper bound.** Let the score count the replies that are more likely under `p` than under `q`,
and put `T` halfway between the two expected counts. Hoeffding's inequality bounds each term by
`exp(-n TV² / 2)`. So `2 log(N / δ) ≤ n TV²` replies per group name the treated group at error `δ`
(`canName_of_le`).

**The gap.** Let `n*` be the least number of replies per group (`minNamingReplies`).

* `((1 - δ) log N - log 2) / D(p ‖ q) ≤ n* ≤ ⌈2 log(N / δ) / TV²⌉` for `N ≥ 2` and `q > 0`
  (`naming_two_sided`).
* If `q ≥ m > 0`, both ends are of order `log N / TV²`: for `N ≥ 16` and `1/N ≤ δ ≤ 1/4`,
  `(m / 8) log N / TV² ≤ n* ≤ 4 log N / TV² + 1` (`naming_order`). So the growth in `log N` is
  settled. Up to the `+ 1`, the two ends differ by the factor `32 / m`.
* The constants in front of `log N` are `(1 - δ) / D` and `2 / TV²`. For small `δ` the first is
  close to `1 / D`. The ratio of `2 / TV²` to `1 / D` lies between `4` and `8 / m`
  (`naming_constant_gap`). `MinimaxDiscoverySharp.lean` closes this gap: `1 / D(p ‖ q)` is the right
  constant.
* Without a floor `m`, no lower bound of order `log N / TV²` holds (`no_log_bound_from_tv`). Take
  `p = (1 - ε, ε)` and `q = (1, 0)`. Only the treated group can give the second reply, so one such
  reply names it, and the number of replies does not depend on `N` (`canName_revealing`).
  `MinimaxDiscoveryEdge.lean` shows the same for positive laws whose floor shrinks with `N`.

The rule knows `p` and `q`. So the upper bound does not hold for a search that has to learn them.
`MinimaxDiscoveryTwoSided.lean` bounds such a search from above. The lower bounds hold for both. All
bounds are for a fixed number `n` of replies per group. An auditor who moves replies between groups
along the way is not covered. The union bound with Hoeffding's inequality is standard.

## Main declarations

* `totalScore`, `topGroup`, `topScoreRule`, `topScoreRule_error_le`.
* `topCount_error_le`, `canName_of_le`, `canName_ceil`.
* `minNamingReplies`, `naming_two_sided`, `naming_order`, `naming_constant_gap`.
* `canName_revealing`, `no_log_bound_from_tv`.
* `namingGap_nondegenerate`: explicit numbers.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### Naming the group with the largest total score -/

section Rule

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Nonempty G] [Fintype Y]

/-- The **total score** of group `k`: the sum of the scores `g` of its `n` replies. -/
def totalScore {G Y : Type*} (g : Y → ℝ) {n : ℕ} (D : G → Fin n → Y) (k : G) : ℝ :=
  ∑ i, g (D k i)

/-- A **group with the largest total score**. Ties are broken arbitrarily. -/
noncomputable def topGroup {G Y : Type*} [Fintype G] [Nonempty G] (g : Y → ℝ) {n : ℕ}
    (D : G → Fin n → Y) : G :=
  (Finite.exists_max (totalScore g D)).choose

omit [DecidableEq G] [Fintype Y] in
/-- No group scores above the top group. -/
theorem totalScore_le_topGroup (g : Y → ℝ) {n : ℕ} (D : G → Fin n → Y) (k : G) :
    totalScore g D k ≤ totalScore g D (topGroup g D) :=
  (Finite.exists_max (totalScore g D)).choose_spec k

/-- The **top-score rule**: name a group with the largest total score. -/
noncomputable def topScoreRule {G Y : Type*} [Fintype G] [DecidableEq G] [Nonempty G] (g : Y → ℝ)
    {n : ℕ} : (G → Fin n → Y) → G → ℝ :=
  pointRule (topGroup g)

omit [Fintype Y] in
/-- When the rule misses the group `c`, either the total of `c` is at most the threshold `T`, or
some other group's total reaches `T`. -/
private theorem topScoreRule_miss_le (g : Y → ℝ) (T : ℝ) {n : ℕ} (D : G → Fin n → Y) (c : G) :
    1 - topScoreRule g D c ≤
      sumAtMost g T (D c) + ∑ k ∈ univ.erase c, sumAtLeast g T (D k) := by
  have low : 0 ≤ sumAtMost g T (D c) := by unfold sumAtMost; split_ifs <;> norm_num
  have high : ∀ k ∈ univ.erase c, 0 ≤ sumAtLeast g T (D k) := fun k _ => by
    unfold sumAtLeast
    split_ifs <;> norm_num
  unfold topScoreRule pointRule
  split_ifs with top
  · linarith [sum_nonneg high]
  · by_cases below : ∑ i, g (D c i) ≤ T
    · have : sumAtMost g T (D c) = 1 := ite_eq_left below
      linarith [sum_nonneg high]
    · have reach : T ≤ ∑ i, g (D (topGroup g D) i) :=
        (not_le.1 below).le.trans (totalScore_le_topGroup g D c)
      have one : sumAtLeast g T (D (topGroup g D)) = 1 := ite_eq_left reach
      have := single_le_sum high (mem_erase.2 ⟨top, mem_univ _⟩)
      linarith

/-- **Error of the top-score rule.** For any score `g` and any threshold `T`, if `c` is the treated
group then the rule errs with probability at most
`P(treated total ≤ T) + (N - 1) P(untreated total ≥ T)`. This is the union bound. -/
theorem topScoreRule_error_le {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (n : ℕ) (g : Y → ℝ) (T : ℝ) (c : G) :
    errorProb (namingLaw p q n) (topScoreRule g) c ≤
      testMean (iidLaw p n) (sumAtMost g T) +
        ((Fintype.card G : ℝ) - 1) * testMean (iidLaw q n) (sumAtLeast g T) := by
  have law := namingLaw_isProbabilityVector hp hq n c
  have mass : ∀ k, ∑ ys, iidLaw (armLaw p q c k) n ys = 1 := fun k =>
    (iidLaw_isProbabilityVector (armLaw_isProbabilityVector hp hq c k) n).2
  -- The mean of a function of one group's replies is its mean under that group's law.
  have arm : ∀ (k : G) (h : (Fin n → Y) → ℝ), ∑ D, namingLaw p q n c D * h (D k) =
      testMean (iidLaw (armLaw p q c k) n) h := fun k h => sum_cellLaw_mul_apply mass k h
  have untreated : ∀ k ∈ univ.erase c, testMean (iidLaw (armLaw p q c k) n) (sumAtLeast g T) =
      testMean (iidLaw q n) (sumAtLeast g T) := fun k hk => by
    rw [armLaw, ite_eq_right (ne_of_mem_erase hk)]
  calc errorProb (namingLaw p q n) (topScoreRule g) c
      = ∑ D, namingLaw p q n c D * (1 - topScoreRule g D c) := by
        simp only [errorProb, testMean, mul_sub, mul_one, sum_sub_distrib, law.2]
    _ ≤ ∑ D, namingLaw p q n c D *
          (sumAtMost g T (D c) + ∑ k ∈ univ.erase c, sumAtLeast g T (D k)) :=
        sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (topScoreRule_miss_le g T D c) (law.1 D)
    _ = testMean (iidLaw (armLaw p q c c) n) (sumAtMost g T) +
          ∑ k ∈ univ.erase c, testMean (iidLaw (armLaw p q c k) n) (sumAtLeast g T) := by
        simp only [mul_add, mul_sum, sum_add_distrib]
        rw [arm c, sum_comm]
        exact congrArg _ (sum_congr rfl fun k _ => arm k _)
    _ = _ := by
        rw [sum_congr rfl untreated, sum_const, nsmul_eq_mul, card_erase_cast, armLaw,
          ite_eq_left rfl]

/-! ### The upper bound: order `log N / TV²` replies suffice -/

/-- **Error of the top-count rule.** Count the replies of each group that are more likely under `p`
than under `q`, and name a group with the largest count. The error probability is at most
`N exp(-n TV(p, q)² / 2)`, whichever group is treated. -/
theorem topCount_error_le {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (n : ℕ) (c : G) :
    errorProb (namingLaw p q n) (topScoreRule (likelihoodRatioTest p q)) c ≤
      Fintype.card G * Real.exp (-(n * totalVariationDist p q ^ 2 / 2)) := by
  have advantage := likelihoodRatioTest_advantage (hp.2.trans hq.2.symm)
  have half : 0 ≤ totalVariationDist p q / 2 :=
    div_nonneg (totalVariationDist_nonneg p q) zero_le_two
  -- The threshold lies halfway between the two expected counts.
  have halfway : testMean q (likelihoodRatioTest p q) + totalVariationDist p q / 2 =
      testMean p (likelihoodRatioTest p q) - totalVariationDist p q / 2 := by linarith
  have exponent : -2 * (n : ℝ) * (totalVariationDist p q / 2) ^ 2 =
      -(n * totalVariationDist p q ^ 2 / 2) := by ring
  have high := testMean_iidLaw_sumAtLeast_le hq (likelihoodRatioTest_mem p q) half n
  have low := testMean_iidLaw_sumAtMost_le hp (likelihoodRatioTest_mem p q) half n
  rw [← halfway, exponent] at low
  rw [exponent] at high
  have others : (0 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    linarith
  have union := topScoreRule_error_le hp hq n (likelihoodRatioTest p q)
    (n * (testMean q (likelihoodRatioTest p q) + totalVariationDist p q / 2)) c
  linarith [mul_le_mul_of_nonneg_left high others]

/-- **Order `log N / TV²` replies suffice.** If `2 log(N / δ) ≤ n TV(p, q)²` with `δ > 0`, then `n`
replies per group name the treated group at error `δ`. -/
theorem canName_of_le {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (enough : 2 * Real.log (Fintype.card G / δ) ≤ n * totalVariationDist p q ^ 2) :
    CanName G p q δ n := by
  have M_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨_, pointRule_isDecisionRule _, fun c => (topCount_error_le hp hq n c).trans ?_⟩
  have small : Real.exp (-(n * totalVariationDist p q ^ 2 / 2)) ≤ δ / Fintype.card G := by
    rw [Real.log_div M_pos.ne' hδ.ne'] at enough
    rw [← Real.le_log_iff_exp_le (div_pos hδ M_pos), Real.log_div hδ.ne' M_pos.ne']
    linarith
  refine (mul_le_mul_of_nonneg_left small M_pos.le).trans_eq ?_
  field_simp

/-- The upper bound in closed form: with `TV > 0` and `δ > 0`, `⌈2 log(N / δ) / TV²⌉` replies per
group name the treated group at error `δ`. -/
theorem canName_ceil {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (htv : 0 < totalVariationDist p q) {δ : ℝ} (hδ : 0 < δ) :
    CanName G p q δ ⌈2 * Real.log (Fintype.card G / δ) / totalVariationDist p q ^ 2⌉₊ := by
  refine canName_of_le hp hq hδ ?_
  rw [← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

end Rule

/-! ### The gap between the bounds -/

section Gap

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y]

/-- The **least number of replies per group** that names the treated group at error `δ`. It is `0`
by convention when no number does. `canName_ceil` shows that some number does when `δ > 0` and the
laws differ. -/
noncomputable def minNamingReplies (G : Type*) [Fintype G] [DecidableEq G] (p q : Y → ℝ) (δ : ℝ) :
    ℕ :=
  sInf {n | CanName G p q δ n}

omit [Fintype G] [DecidableEq G] in
/-- Two different laws have positive total variation. -/
theorem totalVariationDist_pos_of_ne {p q : Y → ℝ} (hpq : p ≠ q) : 0 < totalVariationDist p q :=
  (totalVariationDist_nonneg p q).lt_of_ne fun h =>
    hpq ((totalVariationDist_eq_zero_iff p q).1 h.symm)

/-- The least number of replies names the treated group, when the laws differ and `δ > 0`. -/
theorem canName_minNamingReplies [Nonempty G] {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpq : p ≠ q) {δ : ℝ} (hδ : 0 < δ) :
    CanName G p q δ (minNamingReplies G p q δ) :=
  Nat.sInf_mem (s := {n | CanName G p q δ n})
    ⟨_, canName_ceil hp hq (totalVariationDist_pos_of_ne hpq) hδ⟩

/-- **Two-sided bound on the replies needed.** For `N ≥ 2` groups, different laws with `q > 0`, and
`δ > 0`, the least number of replies per group lies between `((1 - δ) log N - log 2) / D(p ‖ q)`
(Fano) and `⌈2 log(N / δ) / TV(p, q)²⌉` (union bound and Hoeffding). -/
theorem naming_two_sided (two : 2 ≤ Fintype.card G) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) (hpq : p ≠ q) {δ : ℝ} (hδ : 0 < δ) :
    ((1 - δ) * Real.log (Fintype.card G) - Real.log 2) / klDiv p q ≤ minNamingReplies G p q δ ∧
      minNamingReplies G p q δ ≤
        ⌈2 * Real.log (Fintype.card G / δ) / totalVariationDist p q ^ 2⌉₊ := by
  have : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  exact ⟨(canName_minNamingReplies hp hq hpq hδ).fano_div two hp hq hqos hpq,
    Nat.sInf_le (canName_ceil hp hq (totalVariationDist_pos_of_ne hpq) hδ)⟩

/-- **The order is `log N / TV²` under a floor.** Let `q ≥ m > 0`, `N ≥ 16` and `1/N ≤ δ ≤ 1/4`. The
least number of replies per group lies between `(m / 8) log N / TV²` and `4 log N / TV² + 1`. Up to
the `+ 1`, the two ends differ by the factor `32 / m`. -/
theorem naming_order (many : 16 ≤ Fintype.card G) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {m : ℝ} (hm : 0 < m) (hqm : ∀ y, m ≤ q y) (hpq : p ≠ q) {δ : ℝ}
    (hδ : 1 / (Fintype.card G : ℝ) ≤ δ) (hδ' : δ ≤ 1 / 4) :
    m / 8 * Real.log (Fintype.card G) / totalVariationDist p q ^ 2 ≤ minNamingReplies G p q δ ∧
      (minNamingReplies G p q δ : ℝ) ≤
        4 * Real.log (Fintype.card G) / totalVariationDist p q ^ 2 + 1 := by
  have : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  have M_big : (16 : ℝ) ≤ Fintype.card G := by exact_mod_cast many
  have M_pos : (0 : ℝ) < Fintype.card G := by linarith
  have δ_pos : 0 < δ := (by positivity : 0 < 1 / (Fintype.card G : ℝ)).trans_le hδ
  have tv := totalVariationDist_pos_of_ne hpq
  have name := canName_minNamingReplies (G := G) hp hq hpq δ_pos
  constructor
  · have needed := name.fano_tv (by omega) hp hq hm hqm
    -- `log 2 ≤ (log N) / 4`, since `N ≥ 16`.
    have log16 : 4 * Real.log 2 ≤ Real.log (Fintype.card G) := by
      have := Real.log_le_log (by norm_num) M_big
      rwa [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat] at this
    have log_nonneg : 0 ≤ Real.log (Fintype.card G) := Real.log_nonneg (by linarith)
    have share : Real.log (Fintype.card G) / 2 ≤
        (1 - δ) * Real.log (Fintype.card G) - Real.log 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hδ' log_nonneg]
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left share hm.le]
  · have upper := (Nat.cast_le (α := ℝ)).2
      (Nat.sInf_le (s := {n | CanName G p q δ n}) (canName_ceil hp hq tv δ_pos))
    -- `log (N / δ) ≤ 2 log N`, since `1 / δ ≤ N`.
    have logs : Real.log (Fintype.card G / δ) ≤ 2 * Real.log (Fintype.card G) := by
      have square : (Fintype.card G : ℝ) / δ ≤ (Fintype.card G : ℝ) ^ 2 := by
        rw [div_le_iff₀ M_pos] at hδ
        rw [div_le_iff₀ δ_pos]
        nlinarith
      have := Real.log_le_log (div_pos M_pos δ_pos) square
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have nonneg : 0 ≤ 2 * Real.log (Fintype.card G / δ) / totalVariationDist p q ^ 2 := by
      refine div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg ?_)) (sq_nonneg _)
      rw [le_div_iff₀ δ_pos]
      linarith
    have double := div_le_div_of_nonneg_right
      (by linarith : 2 * Real.log (Fintype.card G / δ) ≤ 4 * Real.log (Fintype.card G))
      (sq_nonneg (totalVariationDist p q))
    exact upper.trans ((Nat.ceil_lt_add_one nonneg).le.trans (by linarith))

omit [Fintype G] [DecidableEq G] in
/-- **The gap in the constants.** Fano's bound has the constant `(1 - δ) / D(p ‖ q)` in front of
`log N`, which tends to `1 / D(p ‖ q)` as `δ → 0`. The union bound with Hoeffding's inequality has
`2 / TV²`. Let `p ≠ q` and `q ≥ m > 0`. Then `2 / TV²` is at least `4 / D(p ‖ q)`, by Pinsker's
inequality, and at most `(8 / m) / D(p ‖ q)`. -/
theorem naming_constant_gap {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {m : ℝ} (hm : 0 < m) (hqm : ∀ y, m ≤ q y) (hpq : p ≠ q) :
    4 * (1 / klDiv p q) ≤ 2 / totalVariationDist p q ^ 2 ∧
      2 / totalVariationDist p q ^ 2 ≤ 8 / m * (1 / klDiv p q) := by
  have hqos : ∀ y, 0 < q y := fun y => hm.trans_le (hqm y)
  have tv := totalVariationDist_pos_of_ne hpq
  have kl := klDiv_pos_of_ne hp hq hqos hpq
  have pinsker := pinsker_finite hq hp hqos
  have floor := klDiv_le_four_mul_tv_sq hp.1 hm hqm (hp.2.trans hq.2.symm)
  rw [le_div_iff₀ hm] at floor
  constructor
  · rw [mul_one_div, div_le_div_iff₀ kl (by positivity)]
    linarith
  · rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (mul_pos hm kl)]
    linarith

/-! ### Without a floor, total variation alone gives no `log N` -/

omit [Fintype G] [DecidableEq G] [Fintype Y] in
/-- The pair `p = (1 - ε, ε)`, `q = (1, 0)` for `0 ≤ ε ≤ 1`: both are probability vectors, at total
variation `ε`. The second reply is impossible under `q`. -/
theorem revealing_laws {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    IsProbabilityVector ![1 - ε, ε] ∧ IsProbabilityVector (![1, 0] : Fin 2 → ℝ) ∧
      totalVariationDist ![1 - ε, ε] ![1, 0] = ε := by
  refine ⟨⟨fun y => ?_, ?_⟩, ⟨fun y => ?_, ?_⟩, ?_⟩
  · fin_cases y
    exacts [sub_nonneg.2 hε', hε]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]
  · fin_cases y <;> norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  · simp only [totalVariationDist, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_sub_cancel_left, abs_neg, sub_zero, abs_of_nonneg hε]
    ring

/-- **A revealing reply names the group, whatever the number of groups.** Let `p = (1 - ε, ε)` and
`q = (1, 0)` with `0 ≤ ε ≤ 1`. If `(1 - ε)^n ≤ δ`, then `n` replies per group name the treated group
at error `δ`. The rule names the group with the most second replies. It errs only if the
treated group gives none. -/
theorem canName_revealing [Nonempty G] {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) {δ : ℝ} {n : ℕ}
    (enough : (1 - ε) ^ n ≤ δ) : CanName G ![1 - ε, ε] ![1, 0] δ n := by
  obtain ⟨hp, hq, -⟩ := revealing_laws hε hε'
  refine ⟨topScoreRule ![0, 1], pointRule_isDecisionRule _, fun c =>
    (topScoreRule_error_le hp hq n ![0, 1] (1 / 2) c).trans ?_⟩
  have score : ∀ y : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) y := fun y => by fin_cases y <;> norm_num
  -- The treated group's count is at most `1/2` only if every reply is the first one.
  have treated : testMean (iidLaw ![1 - ε, ε] n) (sumAtMost ![0, 1] (1 / 2)) ≤ (1 - ε) ^ n := by
    have power := sum_iidLaw_mul_prod ![1 - ε, ε] (![1, 0] : Fin 2 → ℝ) n
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero] at power
    rw [← power]
    refine sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left ?_
      ((iidLaw_isProbabilityVector hp n).1 ys)
    unfold sumAtMost
    split_ifs with few
    · have first : ∀ k, (![1, 0] : Fin 2 → ℝ) (ys k) = 1 := fun k => by
        have one := (single_le_sum (fun i _ => score (ys i)) (mem_univ k)).trans few
        generalize ys k = y at one ⊢
        fin_cases y
        · rfl
        · norm_num at one
      simp only [first, prod_const_one, le_refl]
    · refine prod_nonneg fun k _ => ?_
      generalize ys k = y
      fin_cases y <;> norm_num
  -- An untreated group never gives the second reply.
  have untreated : testMean (iidLaw ![1, 0] n) (sumAtLeast ![0, 1] (1 / 2)) ≤ 0 := by
    have none : ∑ ys, iidLaw (![1, 0] : Fin 2 → ℝ) n ys * (2 * ∑ k, ![0, 1] (ys k)) = 0 := by
      simp only [mul_left_comm _ (2 : ℝ), ← mul_sum]
      simp only [mul_sum _ _ (iidLaw _ _ _)]
      rw [sum_comm]
      simp only [sum_iidLaw_mul_apply hq.2, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, sum_const_zero]
    refine (sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left ?_
      ((iidLaw_isProbabilityVector hq n).1 ys)).trans_eq none
    unfold sumAtLeast
    split_ifs with reach
    · linarith
    · exact mul_nonneg zero_le_two (sum_nonneg fun k _ => score (ys k))
  have others : (0 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos others untreated]

end Gap

/-- **Counterexample: no lower bound of order `log N / TV²` without a floor.** No constant `C > 0`
makes `C log N ≤ n TV(p, q)²` true for all `N ≥ 2`, all pairs of laws and all numbers `n` of replies
that name the treated group at error `1/10`. The laws `(3/4, 1/4)` and `(1, 0)` have `TV = 1/4`, and
`9` replies per group suffice for every `N`. -/
theorem no_log_bound_from_tv :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p q : Fin 2 → ℝ, IsProbabilityVector p →
      IsProbabilityVector q → ∀ n, CanName (Fin N) p q (1 / 10) n →
        C * Real.log N ≤ n * totalVariationDist p q ^ 2 := by
  rintro ⟨C, hC, bound⟩
  obtain ⟨hp, hq, tv⟩ := revealing_laws (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  -- Pick `N` with `log N > 1 / C`.
  obtain ⟨N, large⟩ := exists_nat_gt (Real.exp (1 / C))
  have N_two : 2 ≤ N := by
    have : (1 : ℝ) < N := (Real.one_le_exp (by positivity)).trans_lt large
    exact_mod_cast this
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have name : CanName (Fin N) ![1 - 1 / 4, 1 / 4] ![1, 0] (1 / 10) 9 :=
    canName_revealing (by norm_num) (by norm_num) (by norm_num)
  have claimed := bound N N_two _ _ hp hq 9 name
  have log_large : 1 / C < Real.log N :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < N))).2 large
  rw [div_lt_iff₀ hC] at log_large
  rw [tv] at claimed
  norm_num at claimed
  linarith

/-! ### Explicit numbers -/

/-- **Sanity check, with explicit numbers.** One treated group among `1024`, treated law
`(1/4, 3/4)`, untreated law `(1/2, 1/2)`, error `1/10`. The hypotheses of `naming_order` hold, with
floor `m = 1/2`. The least number of replies per group lies between `43` (Fano) and `296` (union
bound and Hoeffding). -/
theorem namingGap_nondegenerate :
    16 ≤ Fintype.card (Fin 1024) ∧ (∀ y, (1 / 2 : ℝ) ≤ evenLaw y) ∧ skewLaw ≠ evenLaw ∧
      1 / (Fintype.card (Fin 1024) : ℝ) ≤ 1 / 10 ∧
      CanName (Fin 1024) skewLaw evenLaw (1 / 10) 296 ∧
      43 ≤ minNamingReplies (Fin 1024) skewLaw evenLaw (1 / 10) ∧
      minNamingReplies (Fin 1024) skewLaw evenLaw (1 / 10) ≤ 296 := by
  obtain ⟨probS, probE, -, differ, -, lower⟩ := fano_nondegenerate
  have name : CanName (Fin 1024) skewLaw evenLaw (1 / 10) 296 := by
    refine canName_of_le probS probE (by norm_num) ?_
    have split : Real.log ((Fintype.card (Fin 1024) : ℝ) / (1 / 10)) =
        11 * Real.log 2 + Real.log 5 := by
      rw [Fintype.card_fin, show ((1024 : ℕ) : ℝ) / (1 / 10) = 2 ^ 11 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [split, cdt_exists.2]
    push_cast
    linarith [Real.log_five_lt_d9, Real.log_two_lt_d9]
  refine ⟨by simp only [Fintype.card_fin, Nat.reduceLeDiff],
    fun y => by fin_cases y <;> norm_num [evenLaw], differ, by rw [Fintype.card_fin]; norm_num,
    name, ?_, Nat.sInf_le name⟩
  exact lower _ (canName_minNamingReplies probS probE differ (by norm_num))

end LeanInterp.DifferentialTreatment
