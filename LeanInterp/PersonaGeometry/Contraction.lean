import LeanInterp.PersonaGeometry.Readings

/-!
# What the axial contraction measures (Rios-Sialer, *Breaking Character*, Eqs. 10 and 11)

The paper says: "The contraction `ζ` is the fraction of the cast's axial spread that the fine-tune
removes." Write `xᵣ` for a role's position on the axis before the fine-tune and `pᵣ` for its
on-axis shift, so that its position after is `x′ᵣ = xᵣ + pᵣ` (`organismPosition_eq`). Then
`ζ = −cov(x, p) / var x` is minus the least-squares slope of `p` on `x`.

Least squares splits the shift into a line in `x` and a **residual** `e` that is uncorrelated with
`x`. This gives an exact identity for the spread after the fine-tune (`castVar_add_eq`):

  `var x′ = (1 − ζ)² var x + var e`.

We measure the spread by the standard deviation `sd`, and the fraction of spread removed is
`(sd x − sd x′) / sd x`.

* When `p` is exactly affine in `x`, the residual vanishes and `sd x′ = |1 − ζ| sd x`
  (`castSd_add_of_affine`). For `ζ ≤ 1` the fraction of the spread removed is exactly `ζ`
  (`spreadRemoved_of_affine`). A negative `ζ` is an expansion.
* For `ζ ≥ 1` the cast flips along the axis. Then the fraction removed is `2 − ζ`
  (`spreadRemoved_of_affine_ge_one`), and `ζ = 2` removes nothing (`flip_example`).
* When `p` is not affine, `ζ` and the spread come apart: `ζ = 0` while the spread doubles
  (`contraction_zero_spread_doubles`).

So the paper's sentence holds for affine shifts with `ζ ≤ 1`. In general `1 − ζ` is the
slope of `x′` on `x`, and the residual adds spread that `ζ` does not see.

## Main declarations

* `contraction`, `contractionResidual`, `castCov_residual`, `castVar_add_eq`.
* `contraction_of_affine`, `castSd_add_of_affine`, `spreadRemoved_of_affine`,
  `spreadRemoved_of_affine_ge_one`.
* `contraction_zero_spread_doubles`, `flip_example`.
-/

namespace LeanInterp.PersonaGeometry

open Finset

variable {R : Type*} [Fintype R]

/-- **The contraction of a shift `p` against positions `x`**, `−cov(x, p) / var x`. The axial
contraction of Eqs. 10 and 11 is this number for the on-axis positions and shifts. -/
noncomputable def contraction (x p : R → ℝ) : ℝ := -(castCov x p / castVar x)

/-- The axial contraction is the contraction of the on-axis shifts against the on-axis positions. -/
theorem axialContraction_eq_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : PersonaShift R E) :
    P.axialContraction = contraction P.position P.axialShift := rfl

/-- **The residual** `eᵣ = pᵣ − mean p + ζ (xᵣ − mean x)`: what is left of the shift after the
least-squares line in the position. That line has slope `−ζ`, which is why `ζ (xᵣ − mean x)` is
added back. -/
noncomputable def contractionResidual (x p : R → ℝ) (r : R) : ℝ :=
  p r - castMean p + contraction x p * (x r - castMean x)

/-- The residual written as the shift plus a multiple of the position plus a constant. A helper
for the covariance rewrites below. -/
theorem contractionResidual_eq (x p : R → ℝ) :
    contractionResidual x p = fun r =>
      (p r + contraction x p * x r) + -(castMean p + contraction x p * castMean x) := by
  funext r
  simp only [contractionResidual]
  ring

/-- **The residual is uncorrelated with the position.** -/
theorem castCov_residual [Nonempty R] (x p : R → ℝ) :
    castCov x (contractionResidual x p) = 0 := by
  by_cases hvar : castVar x = 0
  · rw [castCov_comm]
    exact castCov_eq_zero_of_castVar_eq_zero hvar _
  · rw [contractionResidual_eq, castCov_add_const_right, castCov_add_right, castCov_smul_right,
      ← castVar, contraction]
    field_simp
    ring

/-- **The spread after the fine-tune**: `var(x + p) = (1 − ζ)² var x + var e`. -/
theorem castVar_add_eq [Nonempty R] (x p : R → ℝ) :
    castVar (fun r => x r + p r) =
      (1 - contraction x p) ^ 2 * castVar x + castVar (contractionResidual x p) := by
  have hsplit : (fun r => x r + p r) = fun r =>
      ((1 - contraction x p) * x r + contractionResidual x p r) +
        (castMean p + contraction x p * castMean x) := by
    funext r
    simp only [contractionResidual]
    ring
  rw [hsplit, castVar_add_const, castVar_add, castVar_smul, castCov_smul_left,
    castCov_residual]
  ring

/-- **An affine shift** `pᵣ = α + β xᵣ` has contraction `ζ = −β` and zero residual, when the
positions vary. -/
theorem contraction_of_affine [Nonempty R] {x p : R → ℝ} {α β : ℝ} (h : ∀ r, p r = α + β * x r)
    (hvar : castVar x ≠ 0) :
    contraction x p = -β ∧ ∀ r, contractionResidual x p r = 0 := by
  have hp : p = fun r => β * x r + α := funext fun r => by rw [h r]; ring
  have hζ : contraction x p = -β := by
    rw [contraction, hp, castCov_add_const_right, castCov_smul_right, ← castVar,
      mul_div_assoc, div_self hvar, mul_one]
  refine ⟨hζ, fun r => ?_⟩
  rw [contractionResidual, hζ, hp, castMean_add_const, castMean_mul_left]
  ring

/-- **For an affine shift, `sd x′ = |1 − ζ| sd x`.** -/
theorem castSd_add_of_affine [Nonempty R] {x p : R → ℝ} {α β : ℝ} (h : ∀ r, p r = α + β * x r)
    (hvar : castVar x ≠ 0) :
    castSd (fun r => x r + p r) = |1 - contraction x p| * castSd x := by
  have hres := (contraction_of_affine h hvar).2
  have hzero : castVar (contractionResidual x p) = 0 := castVar_of_const hres
  rw [castSd, castVar_add_eq, hzero, add_zero, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    castSd]

/-- **For an affine shift with `ζ ≤ 1`, the fraction of the axial spread removed is `ζ`**, the
paper's reading of the contraction. -/
theorem spreadRemoved_of_affine [Nonempty R] {x p : R → ℝ} {α β : ℝ}
    (h : ∀ r, p r = α + β * x r) (hvar : castVar x ≠ 0) (hζ : contraction x p ≤ 1) :
    (castSd x - castSd (fun r => x r + p r)) / castSd x = contraction x p := by
  have hsd : castSd x ≠ 0 := fun h0 => hvar (by rw [← castSd_sq, h0]; ring)
  rw [castSd_add_of_affine h hvar, abs_of_nonneg (sub_nonneg.2 hζ)]
  field_simp
  ring

/-- **For an affine shift with `ζ ≥ 1`, the fraction of the axial spread removed is `2 − ζ`.** The
cast flips along the axis. -/
theorem spreadRemoved_of_affine_ge_one [Nonempty R] {x p : R → ℝ} {α β : ℝ}
    (h : ∀ r, p r = α + β * x r) (hvar : castVar x ≠ 0) (hζ : 1 ≤ contraction x p) :
    (castSd x - castSd (fun r => x r + p r)) / castSd x = 2 - contraction x p := by
  have hsd : castSd x ≠ 0 := fun h0 => hvar (by rw [← castSd_sq, h0]; ring)
  rw [castSd_add_of_affine h hvar, abs_of_nonpos (sub_nonpos.2 hζ)]
  field_simp
  ring

/-! ### Two numerical examples on a cast of three roles -/

/-- The positions `(−1, 0, 1)`. -/
def threePositions : Fin 3 → ℝ := ![-1, 0, 1]

/-- The variance of `(−1, 0, 1)` is `2/3`. -/
theorem castVar_threePositions : castVar threePositions = 2 / 3 := by
  simp only [castVar, castCov, castMean, Fin.sum_univ_three, threePositions, Fintype.card_fin]
  norm_num

/-- **`ζ = 0` while the spread doubles.** The shift `(1, −2, 1)` is uncorrelated with the
positions `(−1, 0, 1)`, so `ζ = 0`. The new positions `(0, −2, 2)` have twice the standard
deviation. The fraction of spread removed is `−1`. -/
theorem contraction_zero_spread_doubles :
    contraction threePositions ![1, -2, 1] = 0 ∧
      castSd (fun r => threePositions r + ![1, -2, 1] r) = 2 * castSd threePositions ∧
      (castSd threePositions - castSd (fun r => threePositions r + ![1, -2, 1] r)) /
        castSd threePositions = -1 := by
  have hcov : castCov threePositions ![1, -2, 1] = 0 := by
    simp only [castCov, castMean, Fin.sum_univ_three, threePositions, Fintype.card_fin]
    norm_num
  have hvar' : castVar (fun r => threePositions r + ![1, -2, 1] r) = 4 * (2 / 3) := by
    simp only [castVar, castCov, castMean, Fin.sum_univ_three, threePositions, Fintype.card_fin]
    norm_num
  have hsd : castSd (fun r => threePositions r + ![1, -2, 1] r) = 2 * castSd threePositions := by
    rw [castSd, hvar', Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), castSd, castVar_threePositions]
  have hpos : castSd threePositions ≠ 0 := by
    rw [castSd, castVar_threePositions]
    positivity
  refine ⟨by rw [contraction, hcov, zero_div, neg_zero], hsd, ?_⟩
  rw [hsd]
  field_simp
  ring

/-- **`ζ = 2` while the spread stays.** The shift `(2, 0, −2) = −2x` flips the cast. It is affine,
`ζ = 2`, and the new positions `(1, 0, −1)` have the same spread. The fraction removed is `0`,
which is `2 − ζ`. -/
theorem flip_example :
    contraction threePositions ![2, 0, -2] = 2 ∧
      castSd (fun r => threePositions r + ![2, 0, -2] r) = castSd threePositions := by
  have hvar : castVar threePositions ≠ 0 := by rw [castVar_threePositions]; norm_num
  have haff : ∀ r, (![2, 0, -2] : Fin 3 → ℝ) r = 0 + (-2) * threePositions r := by
    intro r
    fin_cases r <;> simp [threePositions]
  have hζ : contraction threePositions ![2, 0, -2] = 2 := by
    rw [(contraction_of_affine haff hvar).1]
    norm_num
  refine ⟨hζ, ?_⟩
  rw [castSd_add_of_affine haff hvar, hζ]
  norm_num

end LeanInterp.PersonaGeometry
