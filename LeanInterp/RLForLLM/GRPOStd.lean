import LeanInterp.RLForLLM.GRPO
import LeanInterp.RLForLLM.Softmax

/-!
# Does dividing by the group's standard deviation bias GRPO?

GRPO normalizes each advantage by the standard deviation of the group's rewards:
`Aᵢ = (Rᵢ - mean) / std`. The standard deviation depends on every sample in the group,
including `yᵢ`, so the argument that makes a baseline unbiased (`RLForLLM.GRPO`) no longer
applies.

**Answer: yes, it biases the gradient, and the bias is not a rescaling.** We give a concrete
counterexample with groups of size `G = 2`, a softmax policy over three responses with equal
logits, and rewards `(0, 1, 10)`.

* The true policy gradient, in the direction that raises the logit of response `k`, is
  `π(k) (r(k) - J) = (-11/9, -8/9, 19/9)` for `k = 0, 1, 2`.
* The expectation of the std-normalized estimator is `(-2/9, 0, 2/9)`.

The second vector is not a multiple of the first, so no constant rescaling repairs the
estimator. For `G = 2` the normalized advantage is `±1`, the sign of the reward difference. The
estimator then follows the **rank** of the rewards, not their size. The response with the middle
reward gets no push at all.

Conventions. The standard deviation is the population one, `√((1/G) ∑ (Rᵢ - mean)²)`. A sample
standard deviation differs by a positive constant factor (informal remark; not formalized).
In Lean `x / 0 = 0`, so a group with equal rewards has zero advantages. This matches GRPO, which
divides by `std + ε` and gets advantages exactly `0` there, since the numerator is `0`.

Main declarations:

* `groupStd`, `stdAdvantage`.
* `stdAdvantage_two`: for `G = 2` the normalized advantage depends on the sign of `R₀ - R₁`.
* `stdGrpo_expectation`: the expectation of the estimator in the example.
* `stdGrpo_not_proportional`: **no constant `c` makes it equal `c ·` the true gradient.**
-/

open Finset

namespace LeanInterp.RLForLLM

variable {G : ℕ}

/-- **The group's (population) standard deviation** of the rewards `R`. -/
noncomputable def groupStd (R : Fin G → ℝ) : ℝ :=
  Real.sqrt ((∑ j, (R j - (∑ k, R k) / G) ^ 2) / G)

/-- **The std-normalized advantage** `(Rᵢ - mean) / std`. -/
noncomputable def stdAdvantage (R : Fin G → ℝ) (i : Fin G) : ℝ :=
  (R i - (∑ j, R j) / G) / groupStd R

/-- For two samples the standard deviation is `|R₀ - R₁| / 2`. -/
theorem groupStd_two (R : Fin 2 → ℝ) : groupStd R = |R 0 - R 1| / 2 := by
  unfold groupStd
  simp only [Fin.sum_univ_two, Nat.cast_ofNat]
  have : ((R 0 - (R 0 + R 1) / 2) ^ 2 + (R 1 - (R 0 + R 1) / 2) ^ 2) / 2
      = ((R 0 - R 1) / 2) ^ 2 := by ring
  rw [this, Real.sqrt_sq_eq_abs, abs_div]
  norm_num

/-- **Two samples.** The normalized advantages are `(R₀ - R₁) / |R₀ - R₁|` and its negative:
`+1`, `-1` or `0` according to which reward is larger. -/
theorem stdAdvantage_two (R : Fin 2 → ℝ) :
    stdAdvantage R 0 = (R 0 - R 1) / |R 0 - R 1| ∧
    stdAdvantage R 1 = (R 1 - R 0) / |R 0 - R 1| := by
  unfold stdAdvantage
  rw [groupStd_two]
  simp only [Fin.sum_univ_two, Nat.cast_ofNat]
  constructor
  · by_cases h : |R 0 - R 1| = 0
    · simp [h]
    · field_simp
      ring
  · by_cases h : |R 0 - R 1| = 0
    · simp [h]
    · field_simp
      ring

/-- **A two-sample group expectation as a double sum.** -/
theorem groupExpectation_two {Y : Type*} [Fintype Y] (π : Y → ℝ) (f : (Fin 2 → Y) → ℝ) :
    groupExpectation π f = ∑ a, ∑ b, π a * π b * f ![a, b] := by
  have pair_eq : ∀ ys : Fin 2 → Y, ys = ![ys 0, ys 1] := fun ys => by
    funext k
    fin_cases k <;> rfl
  calc groupExpectation π f
      = ∑ p : Y × Y, π p.1 * π p.2 * f ![p.1, p.2] := by
        refine Fintype.sum_equiv (finTwoArrowEquiv Y) _ _ fun ys => ?_
        rw [Fin.prod_univ_two]
        have : ((finTwoArrowEquiv Y) ys) = (ys 0, ys 1) := rfl
        rw [this]
        exact congrArg (π (ys 0) * π (ys 1) * ·) (congrArg f (pair_eq ys))
    _ = ∑ a, ∑ b, π a * π b * f ![a, b] := Fintype.sum_prod_type _

/-- **The std-normalized estimator for a group of two**:
`(1/2) · (R₀ - R₁) / |R₀ - R₁| · (s(y₀) - s(y₁))`. -/
theorem stdEstimator_two {Y : Type*} (r s : Y → ℝ) (a b : Y) :
    gradientEstimator stdAdvantage r s ![a, b]
      = (1 / 2) * ((r a - r b) / |r a - r b| * (s a - s b)) := by
  have adv := stdAdvantage_two (fun j : Fin 2 => r (![a, b] j))
  unfold gradientEstimator
  simp only [Fin.sum_univ_two, adv.1, adv.2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have : (r b - r a) / |r a - r b| = -((r a - r b) / |r a - r b|) := by
    rw [← neg_div, neg_sub]
  rw [this]
  ring

/-! ### The counterexample -/

/-- The softmax score at equal logits in the direction of the logit of `k`:
`1{y = k} - 1/3`. -/
noncomputable def uniformScore (k y : Fin 3) : ℝ := (if y = k then 1 else 0) - 1 / 3

/-- `uniformScore k` is `RLForLLM.softmaxScore` for the equal-logit softmax policy on three
responses, in the coordinate direction `e_k`. -/
theorem uniformScore_eq_softmaxScore (k : Fin 3) :
    uniformScore k = softmaxScore (0 : Fin 3 → ℝ) (Pi.single k 1) := by
  funext y
  simp [uniformScore, softmaxScore, softmaxPolicy, Pi.single_apply, eq_comm]

/-- The rewards of the counterexample. -/
noncomputable def exampleReward : Fin 3 → ℝ := ![0, 1, 10]

/-- The equal-logit policy on three responses. -/
noncomputable def exampleLaw : Fin 3 → ℝ := fun _ => 1 / 3

/-- **The true gradient in the example**, along the logit of response `k`:
`π(k) (r(k) - J) = (-11/9, -8/9, 19/9)`. -/
theorem example_gradient (k : Fin 3) :
    policyGradient exampleLaw exampleReward (uniformScore k) = ![-11 / 9, -8 / 9, 19 / 9] k := by
  fin_cases k <;>
    simp [policyGradient, exampleLaw, exampleReward, uniformScore, Fin.sum_univ_three] <;>
    norm_num

/-- **The expectation of the std-normalized GRPO estimator in the example**, for groups of two,
along the logit of response `k`: `(-2/9, 0, 2/9)`. -/
theorem stdGrpo_expectation (k : Fin 3) :
    groupExpectation exampleLaw
        (gradientEstimator stdAdvantage exampleReward (uniformScore k) : (Fin 2 → Fin 3) → ℝ)
      = ![-2 / 9, 0, 2 / 9] k := by
  rw [groupExpectation_two]
  simp only [stdEstimator_two]
  fin_cases k <;>
    simp [exampleLaw, exampleReward, uniformScore, Fin.sum_univ_three] <;>
    norm_num

/-- **Dividing by the standard deviation biases the gradient, and no rescaling repairs it.**
In the example there is no constant `c` with `E[std-normalized estimate] = c · ∇J` in every
coordinate direction. -/
theorem stdGrpo_not_proportional :
    ¬ ∃ c : ℝ, ∀ k : Fin 3,
      groupExpectation exampleLaw
        (gradientEstimator stdAdvantage exampleReward (uniformScore k) : (Fin 2 → Fin 3) → ℝ)
        = c * policyGradient exampleLaw exampleReward (uniformScore k) := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  rw [stdGrpo_expectation, example_gradient] at h0 h1
  simp at h0 h1
  linarith

/-- **Contrast: in the same example the leave-one-out estimate is exactly unbiased.** Its
expectation is the true gradient `(-11/9, -8/9, 19/9)`. The mean-centered advantage is a rescaling
of the leave-one-out one (`meanAdvantage_eq_scaled_loo`), so the bias of `stdGrpo_expectation`
comes from dividing by the standard deviation. -/
theorem loo_example (k : Fin 3) :
    groupExpectation exampleLaw
        (gradientEstimator looAdvantage exampleReward (uniformScore k) : (Fin 2 → Fin 3) → ℝ)
      = ![-11 / 9, -8 / 9, 19 / 9] k := by
  have total : ∑ y, exampleLaw y = 1 := by simp [exampleLaw]
  have mean_zero : ∑ y, exampleLaw y * uniformScore k y = 0 := by
    fin_cases k <;> simp [exampleLaw, uniformScore, Fin.sum_univ_three] <;> norm_num
  rw [loo_unbiased total mean_zero le_rfl, example_gradient]

end LeanInterp.RLForLLM
