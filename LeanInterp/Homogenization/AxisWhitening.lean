import LeanInterp.Homogenization.AxisCovariance

/-!
# Ideal properties of a behavior characterization: whitened deviance (Section 5)

The deviance of Eq. 11 weighs every axis equally. Duplicating an axis therefore changes it
(`localDeviance_duplicateAxisAt_eq_iff`), and so does any rescaling that mixes axes. A standard
remedy is to **whiten**: measure the orientation in the metric of a covariance matrix. To keep the
metric from moving with the model, we fix a reference distribution `P₀` once and for all, with
covariance matrix `Σ₀`. The **whitened deviance** (Mahalanobis distance) of a response is

  `∂_w(y) = √((B(y) − d)ᵀ Σ₀⁻¹ (B(y) − d))`,

where `d` is the default behavior of the response distribution `P` under study.

We prove that `∂_w` is invariant under every invertible affine re-encoding `B ↦ A B + c` of the
axes, with `Σ₀` and `d` transformed along. Negating and permuting axes are such re-encodings.
When `Σ₀` is positive definite, `∂_w` is zero exactly at the default.

Duplication is not covered: it makes `Σ₀` singular. Lean sets the inverse of a singular matrix
to `0`, so the whitened deviance is then `0` for every response. A pseudo-inverse version is
open.

## Main declarations

* `whitenedNorm`, `whitenedDeviance`, `behaviorWhitenedDeviance`.
* `whitenedNorm_linear`, `whitenedDeviance_affine`: invariance under `A B + c`.
* `whitenedDeviance_negateAxisAt`, `whitenedDeviance_permuteAxes`: two instances.
* `whitenedNorm_eq_zero_iff`, `behaviorWhitenedDeviance_eq_zero_iff`: zero exactly at the
  default, for positive definite `Σ₀`.
* `stairAxes_covarianceMatrix`, `stairAxes_whitenedDeviance`: a two-axis sanity check with a
  non-diagonal `Σ₀`.
-/

namespace LeanInterp.Homogenization

open Finset Matrix

variable {Y : Type*} {n : ℕ}

/-- **Whitened norm** of a vector `u` in the metric of a matrix `S`: `√(uᵀ S⁻¹ u)`. For a
covariance matrix `S` it is the Mahalanobis norm. If `S` is singular, Lean sets `S⁻¹ = 0` and
the norm is `0`. -/
noncomputable def whitenedNorm (S : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ (S⁻¹ *ᵥ u))

/-- **Whitened deviance** of a response `y`. The metric is the covariance matrix of the score `f`
under a fixed reference distribution `P₀`. The orientation is measured from the default of the
response distribution `P` under study. The score `f` may be any real vector, so re-encoded axes
need not stay in `[0, 1]`. -/
noncomputable def whitenedDeviance (P₀ P : PMF Y) (f : Y → Fin n → ℝ) (y : Y) : ℝ :=
  whitenedNorm (covMat P₀ f) (f y - meanVec P f)

/-- **Whitened deviance of a behavior characterization** `B`, with reference `P₀`. The reference
point is the default behavior of `P` (Eq. 6). -/
noncomputable def behaviorWhitenedDeviance (P₀ P : PMF Y) (B : BehaviorCharacterization Y n)
    (y : Y) : ℝ :=
  whitenedDeviance P₀ P B.score y

/-- The whitened norm is nonnegative. -/
theorem whitenedNorm_nonneg (S : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    0 ≤ whitenedNorm S u :=
  Real.sqrt_nonneg _

/-- **The whitened norm is invariant under an invertible linear map.** It is the linear core of
`whitenedDeviance_affine`; the shift cancels in the orientation. For invertible `A`, the
norm of `A u` in the metric `A S Aᵀ` is the norm of `u` in the metric `S`. -/
theorem whitenedNorm_linear (S A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (u : Fin n → ℝ) : whitenedNorm (A * S * Aᵀ) (A *ᵥ u) = whitenedNorm S u := by
  have hinv : (A * S * Aᵀ)⁻¹ = Aᵀ⁻¹ * (S⁻¹ * A⁻¹) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have hAu : A⁻¹ *ᵥ (A *ᵥ u) = u := by rw [mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  have hquad : A *ᵥ u ⬝ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ (A *ᵥ u)) = u ⬝ᵥ (S⁻¹ *ᵥ u) := by
    rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, hAu, dotProduct_mulVec, ← transpose_nonsing_inv,
      vecMul_transpose, hAu]
  rw [whitenedNorm, hquad, whitenedNorm]

/-- **Invariance of the whitened deviance under affine re-encoding.** Map every behavior vector
to `A B(y) + c`, with `A` invertible. The reference covariance becomes `A Σ₀ Aᵀ` and the default
becomes `A d + c` (`covMat_affine`, `meanVec_affine`). The whitened deviance of every response is
unchanged. -/
theorem whitenedDeviance_affine [Finite Y] (P₀ P : PMF Y) (f : Y → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (c : Fin n → ℝ) (y : Y) :
    whitenedDeviance P₀ P (fun y => A *ᵥ f y + c) y = whitenedDeviance P₀ P f y := by
  rw [whitenedDeviance, covMat_affine, meanVec_affine, add_sub_add_right_eq_sub, ← mulVec_sub,
    whitenedNorm_linear _ _ hA, whitenedDeviance]

/-- **Negating an axis does not change the whitened deviance.** -/
theorem whitenedDeviance_negateAxisAt [Finite Y] (P₀ P : PMF Y) (B : BehaviorCharacterization Y n)
    (k : Fin n) (y : Y) :
    behaviorWhitenedDeviance P₀ P (negateAxisAt B k) y = behaviorWhitenedDeviance P₀ P B y := by
  have h : (negateAxisAt B k).score = fun y => flipSign k *ᵥ B.score y + Pi.single k 1 :=
    funext (negateAxisAt_score_eq B k)
  rw [behaviorWhitenedDeviance, h, whitenedDeviance_affine _ _ _ _
    (isUnit_det_of_left_inverse (flipSign_mul_self k)), behaviorWhitenedDeviance]

/-- **Permuting the axes does not change the whitened deviance.** -/
theorem whitenedDeviance_permuteAxes [Finite Y] (P₀ P : PMF Y)
    (B : BehaviorCharacterization Y n) (σ : Equiv.Perm (Fin n)) (y : Y) :
    behaviorWhitenedDeviance P₀ P (permuteAxes B σ) y = behaviorWhitenedDeviance P₀ P B y := by
  have h : (permuteAxes B σ).score = fun y => selector σ *ᵥ B.score y + 0 := by
    funext y; rw [add_zero, selector_mulVec]; rfl
  have hσ : selector σ.symm * selector σ = 1 := selector_mul_selector σ.apply_symm_apply
  rw [behaviorWhitenedDeviance, h,
    whitenedDeviance_affine _ _ _ _ (isUnit_det_of_left_inverse hσ), behaviorWhitenedDeviance]

/-- **The whitened norm vanishes only at zero**, when the metric `S` is positive definite. -/
theorem whitenedNorm_eq_zero_iff {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (u : Fin n → ℝ) : whitenedNorm S u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [whitenedNorm, h]⟩
  by_contra hu
  have hpos := hS.inv.dotProduct_mulVec_pos hu
  rw [star_trivial] at hpos
  rw [whitenedNorm, Real.sqrt_eq_zero'] at h
  linarith

/-- **The whitened deviance is zero exactly at the default behavior**, when the reference
covariance `Σ₀` of `B` under `P₀` is positive definite. -/
theorem behaviorWhitenedDeviance_eq_zero_iff {P₀ : PMF Y} (P : PMF Y)
    {B : BehaviorCharacterization Y n} (hS : (covarianceMatrix P₀ B).PosDef) (y : Y) :
    behaviorWhitenedDeviance P₀ P B y = 0 ↔ B.score y = defaultBehavior P B := by
  rw [behaviorWhitenedDeviance, whitenedDeviance, ← covarianceMatrix,
    whitenedNorm_eq_zero_iff hS, sub_eq_zero]
  rfl

/-! ### Sanity check: two correlated axes on three responses -/

/-- Two nested axes on three responses: axis `0` scores `(0, 1, 1)` and axis `1` scores
`(0, 0, 1)`. They are positively correlated under the uniform distribution. -/
noncomputable def stairAxes : BehaviorCharacterization (Fin 3) 2 where
  score y := ![if y = 0 then 0 else 1, if y = 2 then 1 else 0]
  score_mem y i := by fin_cases i <;> fin_cases y <;> simp

/-- The reference covariance of the stair axes under the uniform distribution. It is not
diagonal: the two axes are correlated. -/
theorem stairAxes_covarianceMatrix :
    covarianceMatrix (uniformResponses (Fin 3)) stairAxes = !![2 / 9, 1 / 9; 1 / 9, 2 / 9] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covarianceMatrix, covMat, covariance_eq_sub, expectation_uniformResponses,
      Fin.sum_univ_three, stairAxes] <;> norm_num

/-- **Sanity check: the reference covariance of `stairAxes_covarianceMatrix` is positive
definite**, so `whitenedNorm_eq_zero_iff` applies to it. -/
theorem stairAxes_posDef : (!![2 / 9, 1 / 9; 1 / 9, 2 / 9] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    by_contra hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i => by fin_cases i <;> simp [h0, h1])

/-- **Sanity check: the hypothesis of `behaviorWhitenedDeviance_eq_zero_iff` holds** for the stair
axes under the uniform reference distribution. -/
theorem stairAxes_reference_posDef :
    (covarianceMatrix (uniformResponses (Fin 3)) stairAxes).PosDef := by
  rw [stairAxes_covarianceMatrix]
  exact stairAxes_posDef

/-- The inverse of the reference covariance of the stair axes. -/
theorem stairAxes_covariance_inv :
    (!![2 / 9, 1 / 9; 1 / 9, 2 / 9] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![6, -3; -3, 6] := by
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Sanity check: the whitened deviance of response `0` is `√2`.** Both the reference `P₀`
and the distribution `P` are uniform on the three responses. The orientation is `(−2/3, −1/3)`
and `Σ₀⁻¹ = [[6, −3], [−3, 6]]`, so the quadratic form is `2`. -/
theorem stairAxes_whitenedDeviance :
    behaviorWhitenedDeviance (uniformResponses (Fin 3)) (uniformResponses (Fin 3)) stairAxes 0 =
      Real.sqrt 2 := by
  have hmean : meanVec (uniformResponses (Fin 3)) stairAxes.score = ![2 / 3, 1 / 3] := by
    funext i
    fin_cases i
    · simp [meanVec, expectation_uniformResponses, Fin.sum_univ_three, stairAxes]; norm_num
    · simp [meanVec, expectation_uniformResponses, stairAxes]
  rw [behaviorWhitenedDeviance, whitenedDeviance, ← covarianceMatrix, stairAxes_covarianceMatrix,
    whitenedNorm, stairAxes_covariance_inv, hmean]
  congr 1
  simp [stairAxes, dotProduct, mulVec, Fin.sum_univ_two]
  norm_num

/-- A shear that mixes the two axes: the new first axis is the sum of the old two. -/
def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- **Sanity check: the shear is invertible**, so `whitenedDeviance_affine` applies to it. -/
theorem shear_isUnit_det : IsUnit shear.det := by
  simp [shear, det_fin_two_of]

/-- **Sanity check: re-encoding the stair axes by the shear and any shift keeps `√2`.** -/
theorem stairAxes_shear_whitenedDeviance (c : Fin 2 → ℝ) :
    whitenedDeviance (uniformResponses (Fin 3)) (uniformResponses (Fin 3))
      (fun y => shear *ᵥ stairAxes.score y + c) 0 = Real.sqrt 2 := by
  rw [whitenedDeviance_affine _ _ _ _ shear_isUnit_det]
  exact stairAxes_whitenedDeviance

end LeanInterp.Homogenization
