import LeanInterp.Homogenization.AxisCovariance

/-!
# Ideal properties of a behavior characterization: concrete counterexamples (Section 5)

Small finite instances for the general results of `AxisProperties.lean` and
`AxisCovariance.lean`. Every distribution here is uniform on a few responses.

* **Uncorrelated is not independent.** On three responses the axis `b = (0, 1/2, 1)` is
  symmetric about `1/2`. The axis `4 (b − 1/2)² = (1, 0, 1)` has covariance `0` with it, yet the two
  axes are not independent (`symmetricAxes_uncorrelated`, `centeredSquare_not_independent`).
* **Duplicating one of two axes changes the deviance** (`duplicate_changes_deviance`).
* **Negating an axis in place changes the profile entropy** (`negate_changes_profileEntropy`),
  while it leaves every deviance unchanged (`localDeviance_negateAxisAt`).
* **The covariance rank stays at one under duplication** (`evenSplit_covarianceRank`,
  `evenSplit_duplicate_covarianceRank`), while `exp H` moves from `1` to `2`.

## Main declarations

* `symmetricAxes`, `twoRareAxes`: the two characterizations.
* The theorems listed above.
-/

namespace LeanInterp.Homogenization

open Finset

/-! ### Uncorrelated but not independent -/

/-- Two axes on three responses. Axis `0` scores `(0, 1/2, 1)`. Axis `1` scores `(1, 0, 1)`,
which is `4 (b₀ − 1/2)²`. -/
noncomputable def symmetricAxes : BehaviorCharacterization (Fin 3) 2 where
  score y := ![![0, 1 / 2, 1] y, ![1, 0, 1] y]
  score_mem y i := by fin_cases i <;> fin_cases y <;> norm_num

/-- **Sanity check: axis `0` is symmetric about `1/2`** under the uniform distribution, so the
hypothesis of `covariance_centered_square` holds. -/
theorem symmetricAxes_symmetric (h : ℝ → ℝ) :
    expectation (uniformResponses (Fin 3)) (fun y => h (axisFunctions symmetricAxes 0 y)) =
      expectation (uniformResponses (Fin 3))
        (fun y => h (1 - axisFunctions symmetricAxes 0 y)) := by
  simp only [expectation_uniformResponses, Fin.sum_univ_three, axisFunctions, symmetricAxes]
  norm_num
  ring

/-- Axis `1` is the centered square `4 (b₀ − 1/2)²` of axis `0`. -/
theorem symmetricAxes_square :
    axisFunctions symmetricAxes 1 = fun y => 4 * (axisFunctions symmetricAxes 0 y - 1 / 2) ^ 2 := by
  funext y
  fin_cases y <;> simp [axisFunctions, symmetricAxes] <;> norm_num

/-- **The two axes are uncorrelated** under the uniform distribution. -/
theorem symmetricAxes_uncorrelated :
    covariance (uniformResponses (Fin 3)) (axisFunctions symmetricAxes 0)
      (axisFunctions symmetricAxes 1) = 0 := by
  rw [symmetricAxes_square]
  exact covariance_centered_square _ _ symmetricAxes_symmetric

/-- **Uncorrelated does not imply independent** (item 2c). Take `φ(x) = x²` and `ψ(x) = x`. Then
`E[b₀² b₁] = 1/3`, while `E[b₀²] E[b₁] = 5/12 · 2/3 = 5/18`. -/
theorem centeredSquare_not_independent :
    ¬ AxesIndependent (uniformResponses (Fin 3)) (axisFunctions symmetricAxes 0)
      (axisFunctions symmetricAxes 1) := by
  intro h
  have := h (fun x => x ^ 2) id
  simp only [expectation_uniformResponses, Fin.sum_univ_three, axisFunctions, symmetricAxes,
    id] at this
  norm_num at this

/-! ### Duplicating and negating one of two axes -/

/-- Two rare axes on four responses: axis `0` asks "is it response `0`?", axis `1` asks "is it
response `1`?". Under the uniform distribution each has default `1/4`. -/
noncomputable def twoRareAxes : BehaviorCharacterization (Fin 4) 2 where
  score y := ![if y = 0 then 1 else 0, if y = 1 then 1 else 0]
  score_mem y i := by fin_cases i <;> fin_cases y <;> simp

/-- The default behavior of the two rare axes is `(1/4, 1/4)`. -/
theorem twoRareAxes_default :
    defaultBehavior (uniformResponses (Fin 4)) twoRareAxes = ![1 / 4, 1 / 4] := by
  funext i
  fin_cases i <;> simp [defaultBehavior, expectation_uniformResponses, twoRareAxes]

/-- Response `0` has orientation `(3/4, −1/4)` and squared deviance `5/16`. -/
theorem twoRareAxes_localDeviance_sq :
    localDeviance (uniformResponses (Fin 4)) twoRareAxes 0 ^ 2 = 5 / 16 := by
  rw [localDeviance, deviance, rms_sq (by norm_num), twoRareAxes_default]
  simp [orientation, twoRareAxes, Fin.sum_univ_two]
  norm_num

/-- **Duplicating one of two axes changes the deviance** (item 3). Response `0` has orientation
`(3/4, −1/4)`. Its squared deviance is `5/16`, but the squared orientation on axis `0` is `9/16`.
So duplicating axis `0` moves the deviance (`localDeviance_duplicateAxisAt_eq_iff`). -/
theorem duplicate_changes_deviance :
    localDeviance (uniformResponses (Fin 4)) (duplicateAxisAt twoRareAxes 0) 0 ≠
      localDeviance (uniformResponses (Fin 4)) twoRareAxes 0 := by
  rw [ne_eq, localDeviance_duplicateAxisAt_eq_iff (by norm_num), twoRareAxes_localDeviance_sq,
    twoRareAxes_default]
  simp [twoRareAxes]
  norm_num

/-- **Negating an axis in place changes the profile entropy** (item 3). The default `(1/4, 1/4)`
has the uniform profile and entropy `log 2`. Negating axis `0` gives the default `(3/4, 1/4)`,
whose profile entropy is strictly smaller. The deviance of every response is unchanged
(`localDeviance_negateAxisAt`). -/
theorem negate_changes_profileEntropy :
    profileEntropy (defaultBehavior (uniformResponses (Fin 4)) twoRareAxes) = Real.log 2 ∧
      profileEntropy (defaultBehavior (uniformResponses (Fin 4)) (negateAxisAt twoRareAxes 0)) <
        Real.log 2 := by
  have hneg : defaultBehavior (uniformResponses (Fin 4)) (negateAxisAt twoRareAxes 0) =
      ![3 / 4, 1 - 3 / 4] := by
    funext i
    rw [defaultBehavior_negateAxisAt, twoRareAxes_default]
    fin_cases i <;> norm_num
  have hp1 : profile (![1 / 4, 1 / 4] : Fin 2 → ℝ) = ![2⁻¹, 1 - 2⁻¹] := by
    funext i
    fin_cases i <;> simp [profile, Fin.sum_univ_two] <;> norm_num
  have hp2 : profile (![3 / 4, 1 - 3 / 4] : Fin 2 → ℝ) = ![3 / 4, 1 - 3 / 4] := by
    funext i
    fin_cases i <;> simp [profile, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [twoRareAxes_default, profileEntropy, hp1, shannonEntropy_two_eq_binEntropy,
      Real.binEntropy_two_inv]
  · rw [hneg, profileEntropy, hp2, shannonEntropy_two_eq_binEntropy]
    exact Real.binEntropy_lt_log_two.2 (by norm_num)

/-! ### Covariance rank under duplication -/

/-- Both responses of the uniform distribution on `Bool` have positive probability. -/
theorem uniformResponses_bool_ne_zero (y : Bool) : uniformResponses Bool y ≠ 0 := by
  intro h0
  have hP : (uniformResponses Bool y).toReal = 1 / 2 := by
    rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
    simp
  rw [h0] at hP
  norm_num at hP

/-- **The even split has covariance rank one.** -/
theorem evenSplit_covarianceRank : covarianceRank (uniformResponses Bool) evenSplit = 1 := by
  refine le_antisymm (Matrix.rank_le_width _) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  have h1 := congrFun ((covarianceRank_eq_zero_iff _ _).1 h true
    (uniformResponses_bool_ne_zero true)) 0
  rw [evenSplit_default] at h1
  norm_num [evenSplit] at h1

/-- **Sanity check: duplicating keeps the covariance rank at one**, while the effective number
of axes `exp H` moves from `1` to `2` (`duplicate_changes_profile_not_responses`). -/
theorem evenSplit_duplicate_covarianceRank :
    covarianceRank (uniformResponses Bool) (duplicateAxisAt evenSplit 0) = 1 := by
  rw [covarianceRank_duplicateAxisAt, evenSplit_covarianceRank]

end LeanInterp.Homogenization
