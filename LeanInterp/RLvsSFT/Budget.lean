import LeanInterp.RLvsSFT.Support

/-!
# The KL budget of the RL optimum, without full support

`BehaviorDynamics.rlhf_klDiv_le` shows that the KL-regularized optimum `π*` with rewards in
`[lo, hi]` and KL weight `β` stays within `KL(π* ‖ π₀) ≤ (hi − lo) / β` of the base model `π₀`.
`BehaviorDynamics.rlhf_behaviorShift_le` turns this, through Pinsker's inequality, into a bound on
how far the mean of any behavior `b : Y → [0, 1]` can move: `√((hi − lo) / (2β))`. Both assume
that `π₀` gives every output positive probability.

We drop that hypothesis. The reward needs bounds only on the support of `π₀`, since the optimum
never visits other outputs. The proofs reuse the support-free variational principle of
`RLvsSFT.Support` and the absolutely continuous Pinsker inequality of `KLChain.Pinsker`.

## Main declarations

* `rl_klDiv_le`: `KL(π* ‖ π₀) ≤ (hi − lo) / β`.
* `rl_behaviorShift_le`: `|E_{π*}[b] − E_{π₀}[b]| ≤ √((hi − lo) / β / 2)` for `b` in `[0, 1]`.
* `rl_successMass_le`: the probability of a set of outputs rises by at most the same amount.
* `rl_budget_sanity`: the bounds apply to a base law without full support and the shift is real.
-/

namespace LeanInterp.RLvsSFT

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.KLChain

variable {Y : Type*} [Fintype Y] {ref r : Y → ℝ} {β : ℝ}

/-- A mean under a law of the values of `f` is at least `lo` when `f ≥ lo` on the law's
support. -/
theorem le_sum_mul_of_support {p f : Y → ℝ} (hp : IsProbabilityVector p) {lo : ℝ}
    (hlo : ∀ y, p y ≠ 0 → lo ≤ f y) : lo ≤ ∑ y, p y * f y := by
  calc lo = ∑ y, p y * lo := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ ∑ y, p y * f y := sum_le_sum fun y _ => by
        by_cases hy : p y = 0
        · rw [hy, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hlo y hy) (hp.1 y)

/-- A mean under a law of the values of `f` is at most `hi` when `f ≤ hi` on the law's
support. -/
theorem sum_mul_le_of_support {p f : Y → ℝ} (hp : IsProbabilityVector p) {hi : ℝ}
    (hhi : ∀ y, p y ≠ 0 → f y ≤ hi) : ∑ y, p y * f y ≤ hi := by
  have h := le_sum_mul_of_support (f := fun y => -f y) hp (lo := -hi)
    fun y hy => neg_le_neg (hhi y hy)
  simp only [mul_neg, sum_neg_distrib] at h
  linarith

/-- **The KL budget of the RL optimum.** Let `π₀` be any probability vector, `β > 0`, and let the
reward lie in `[lo, hi]` on the support of `π₀`. The Gibbs policy `π*` satisfies
`KL(π* ‖ π₀) ≤ (hi − lo) / β`. The base model itself is feasible with value at least `lo`, while
`π*` earns at most `hi`. -/
theorem rl_klDiv_le (href : IsProbabilityVector ref) (hβ : 0 < β) {lo hi : ℝ}
    (hlo : ∀ y, ref y ≠ 0 → lo ≤ r y) (hhi : ∀ y, ref y ≠ 0 → r y ≤ hi) :
    klDiv (gibbsPolicy ref r β) ref ≤ (hi - lo) / β := by
  have hstar := gibbsPolicy_isProbabilityVector_of_prob href r β
  have hopt := klRegularizedObjective_gibbsPolicy_of_prob (r := r) href hβ
  have hrefle := (klRegularizedObjective_le_of_absCont (r := r) href hβ href (AbsCont.refl ref)).1
  unfold klRegularizedObjective at hopt hrefle
  rw [klDiv_self, mul_zero, sub_zero] at hrefle
  have hlo' := le_sum_mul_of_support href hlo
  have hhi' := sum_mul_le_of_support hstar fun y hy =>
    hhi y fun h => hy ((gibbsPolicy_eq_zero_iff href r β y).2 h)
  rw [le_div_iff₀ hβ]
  nlinarith

/-- **Inertia of the RL optimum.** Under the hypotheses of `rl_klDiv_le`, every behavior `b` with
values in `[0, 1]` has a mean under `π*` within `√((hi − lo) / β / 2)` of its mean under `π₀`. -/
theorem rl_behaviorShift_le (href : IsProbabilityVector ref) (hβ : 0 < β) {lo hi : ℝ}
    (hlo : ∀ y, ref y ≠ 0 → lo ≤ r y) (hhi : ∀ y, ref y ≠ 0 → r y ≤ hi) {b : Y → ℝ}
    (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, gibbsPolicy ref r β y * b y - ∑ y, ref y * b y| ≤ √((hi - lo) / β / 2) :=
  (abs_expect_sub_le_sqrt_of_absCont href (gibbsPolicy_isProbabilityVector_of_prob href r β)
    (gibbsPolicy_absCont href r β) hb0 hb1).trans
    (Real.sqrt_le_sqrt (by linarith [rl_klDiv_le href hβ hlo hhi]))

/-- The probability that a law gives to a finite set `C` of outputs. -/
def successMass (p : Y → ℝ) (C : Finset Y) : ℝ := ∑ y ∈ C, p y

open scoped Classical in
/-- The probability of `C` is the mean of its indicator. -/
theorem successMass_eq_sum_indicator (p : Y → ℝ) (C : Finset Y) :
    successMass p C = ∑ y, p y * (if y ∈ C then 1 else 0) := by
  simp only [successMass, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

/-- **RL raises the probability of a set of outputs by a bounded amount.** Under the hypotheses of
`rl_klDiv_le`, the probability that `π*` gives to any set `C` exceeds the base probability by at
most `√((hi − lo) / β / 2)`. With `C` the correct answers, this bounds the rise of pass@1. -/
theorem rl_successMass_le (href : IsProbabilityVector ref) (hβ : 0 < β) {lo hi : ℝ}
    (hlo : ∀ y, ref y ≠ 0 → lo ≤ r y) (hhi : ∀ y, ref y ≠ 0 → r y ≤ hi) (C : Finset Y) :
    successMass (gibbsPolicy ref r β) C ≤ successMass ref C + √((hi - lo) / β / 2) := by
  classical
  have h := rl_behaviorShift_le href hβ hlo hhi (b := fun y => if y ∈ C then 1 else 0)
    (fun y => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
  rw [successMass_eq_sum_indicator, successMass_eq_sum_indicator]
  linarith [le_abs_self (∑ y, gibbsPolicy ref r β y * (if y ∈ C then (1 : ℝ) else 0) -
    ∑ y, ref y * (if y ∈ C then (1 : ℝ) else 0))]

/-- **Sanity check: the budget applies without full support, and the shift is real.** The base law
`(1/2, 1/2, 0)` has no full support. With reward `(0, 1, 100)`, `β = 1` and bounds `0 ≤ r ≤ 1` on
the support, the KL budget is `1`, and the probability of output `1` strictly rises yet stays
within `1/2 + √(1/2)`. The reward value `100` off the support plays no role. -/
theorem rl_budget_sanity :
    klDiv (gibbsPolicy halfHalfZero ![0, 1, 100] 1) halfHalfZero ≤ 1 ∧
    successMass halfHalfZero {1} < successMass (gibbsPolicy halfHalfZero ![0, 1, 100] 1) {1} ∧
    successMass (gibbsPolicy halfHalfZero ![0, 1, 100] 1) {1} ≤ 1 / 2 + √(1 / 2) := by
  have href := halfHalfZero_isProbabilityVector
  have hlo : ∀ y, halfHalfZero y ≠ 0 → (0 : ℝ) ≤ (![0, 1, 100] : Fin 3 → ℝ) y := fun y _ => by
    fin_cases y <;> norm_num
  have hhi : ∀ y, halfHalfZero y ≠ 0 → (![0, 1, 100] : Fin 3 → ℝ) y ≤ 1 := fun y hy => by
    fin_cases y <;> simp_all [halfHalfZero]
  refine ⟨by simpa using rl_klDiv_le href one_pos hlo hhi, ?_, ?_⟩
  · simp only [successMass, sum_singleton, gibbsPolicy, partitionFunction, halfHalfZero,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, div_one, exp_zero, zero_mul, add_zero]
    have e : (1 : ℝ) + 1 < exp 1 := Real.add_one_lt_exp one_ne_zero
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · have h := rl_successMass_le href one_pos hlo hhi {1}
    have hb : successMass halfHalfZero {1} = 1 / 2 := by
      simp [successMass, halfHalfZero]
    rw [hb] at h
    simpa using h

end LeanInterp.RLvsSFT
