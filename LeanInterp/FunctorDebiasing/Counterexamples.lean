import LeanInterp.FunctorDebiasing.Properties

/-!
# Counterexamples to the claims of Section 4 and Appendix D.2

Every example meets the paper's hypotheses: embeddings in `ℝ^{d_c}`, a projection `P` of shape
`d_u × d_c` with `P Pᵀ = I` (so `rank P = d_u`), a hyperparameter `λ > 0`, and `P*` an optimal
projection for Eq. 4.

**Two concepts of each kind in the plane** (`d_c = 2`, `d_u = 1`). The demographic concepts sit
at `0` and `(1, 0)`. The occupational concepts sit at `0` and `(0, c)` with `c = 1 + 1/λ`. Then
`C = diag(2, 2λc²)` and `λc² > 1`, so the smallest eigenvector is `(1, 0)`. Every optimal
projection keeps the demographic distance at its full value `1` and sends the occupational
distance to `0` (`demographicInvariance_fails`). This refutes, for every `λ > 0`:

* the main text's "Demographic Invariance: `‖P*(v_{Xi} − v_{Xj})‖ ≈ 0`" and "Occupational
  Preservation";
* Property 1, "the projected distance `‖P* v_{Xi} − P* v_{Xj}‖` is minimized": the projection
  `(0 1)` makes it `0` (`property1_fails`);
* the conclusion `‖P*(v_{Yk} − v_{Yl})‖ ≈ ‖u_⊥‖` in the proof of Property 2: the left side is
  `0` and `‖u_⊥‖ = c` (`property2_conclusion_fails`).

**Property 5's heading** says the error is bounded by "the largest excluded eigenvalue". It gives
no formula. We read it as the proof's bound with the largest excluded eigenvalue in place of
`λ_{d_u + 1}`. With `d_c = 3`, `d_u = 1`, demographic concepts at `0, e₂`, occupational
concepts at `0, 2e₃` and `λ = 1`, we get `C = diag(0, 2, 8)`. For `v = e₂` the squared error
is `1`, while `vᵀ C v / λ_max = 2/8` (`property5_heading_fails`). The proof's bound with the
smallest excluded eigenvalue `λ₂ = 2` holds with equality (`property5_corrected_sanity`).

**`C` is positive semidefinite only for `λ ≥ 0`** (`not_psd_of_neg`).
-/

namespace LeanInterp.FunctorDebiasing

open Matrix Finset

variable {d du : ℕ}

/-! ## Two-point families -/

/-- The spread of a family of two points `u, w` is twice the squared projected distance. -/
theorem spread_pair (u w : Fin d → ℝ) (P : Matrix (Fin du) (Fin d) ℝ) :
    spread ![u, w] P = 2 * sqNorm (P *ᵥ (w - u)) := by
  have hneg : sqNorm (P *ᵥ (u - w)) = sqNorm (P *ᵥ (w - u)) := by
    rw [← neg_sub w u, mulVec_neg, sqNorm, sqNorm, neg_dotProduct_neg]
  simp only [spread, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, mulVec_zero, hneg]
  simp only [sqNorm, dotProduct_zero]
  ring

/-- The scatter matrix of a family of two points `u, w` is `2 (w − u)(w − u)ᵀ`. -/
theorem scatter_pair (u w : Fin d → ℝ) :
    scatter ![u, w] = (2 : ℝ) • vecMulVec (w - u) (w - u) := by
  have hneg : vecMulVec (u - w) (u - w) = vecMulVec (w - u) (w - u) := by
    ext i j
    simp only [vecMulVec_apply, Pi.sub_apply]
    ring
  simp only [scatter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    hneg]
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.zero_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## The plane example -/

/-- The demographic concepts of the plane example, at `0` and `(1, 0)`. -/
def planeDemographic : Fin 2 → Fin 2 → ℝ := ![0, ![1, 0]]

/-- The occupational concepts of the plane example, at `0` and `(0, c)`. -/
def planeOccupational (c : ℝ) : Fin 2 → Fin 2 → ℝ := ![0, ![0, c]]

/-- The occupational scale `c = 1 + 1/λ`, chosen so that `λ c² > 1`. -/
noncomputable def planeScale (lam : ℝ) : ℝ := 1 + 1 / lam

/-- The projection `(1 0)` onto the first axis. -/
def firstAxis : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- The projection `(0 1)` onto the second axis. -/
def secondAxis : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

/-- The squared norm of `P x` for a `1 × 2` matrix `P`. -/
theorem sqNorm_mulVec_one_two (P : Matrix (Fin 1) (Fin 2) ℝ) (a b : ℝ) :
    sqNorm (P *ᵥ ![a, b]) = (P 0 0 * a + P 0 1 * b) ^ 2 := by
  simp [sqNorm, mulVec, dotProduct, Fin.sum_univ_two, sq]

/-- A `1 × 2` matrix has orthonormal rows exactly when its entries have squares summing to `1`. -/
theorem orthonormalRows_one_two_iff (P : Matrix (Fin 1) (Fin 2) ℝ) :
    OrthonormalRows P ↔ P 0 0 ^ 2 + P 0 1 ^ 2 = 1 := by
  constructor
  · intro hP
    have h := congrFun (congrFun hP 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  · intro h
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h

/-- The objective of Eq. 4 in the plane example: `2 P₁₁² + 2 λ c² P₁₂²`. -/
theorem plane_objective (lam c : ℝ) (P : Matrix (Fin 1) (Fin 2) ℝ) :
    objective lam planeDemographic (planeOccupational c) P =
      2 * P 0 0 ^ 2 + 2 * lam * c ^ 2 * P 0 1 ^ 2 := by
  have hD : (![1, 0] : Fin 2 → ℝ) - 0 = ![1, 0] := sub_zero _
  have hO : (![0, c] : Fin 2 → ℝ) - 0 = ![0, c] := sub_zero _
  simp only [objective, planeDemographic, planeOccupational, spread_pair, hD, hO,
    sqNorm_mulVec_one_two]
  ring

/-- The demographic difference of the plane example is `(1, 0)`. -/
theorem plane_demographic_diff : planeDemographic 1 - planeDemographic 0 = ![1, 0] := by
  simp [planeDemographic]

/-- The occupational difference of the plane example is `(0, c)`. -/
theorem plane_occupational_diff (c : ℝ) :
    planeOccupational c 1 - planeOccupational c 0 = ![0, c] := by
  simp [planeOccupational]

/-- `(1 0)` is optimal in the plane example when `λ c² ≥ 1`. -/
theorem firstAxis_isOptimal {lam c : ℝ} (hc : 1 ≤ lam * c ^ 2) :
    IsOptimalProjection lam planeDemographic (planeOccupational c) firstAxis := by
  refine ⟨(orthonormalRows_one_two_iff _).mpr (by simp [firstAxis]), fun Q hQ ↦ ?_⟩
  rw [orthonormalRows_one_two_iff] at hQ
  rw [plane_objective, plane_objective]
  simp only [firstAxis, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (Q 0 1)]

/-- In the plane example with `λ c² > 1`, an optimal projection has `P = (±1 0)`. -/
theorem plane_optimal_entries {lam c : ℝ} (hc : 1 < lam * c ^ 2) {P : Matrix (Fin 1) (Fin 2) ℝ}
    (hP : IsOptimalProjection lam planeDemographic (planeOccupational c) P) :
    P 0 1 = 0 ∧ P 0 0 ^ 2 = 1 := by
  have hle := hP.2 firstAxis (firstAxis_isOptimal hc.le).1
  have hunit := (orthonormalRows_one_two_iff P).mp hP.1
  rw [plane_objective, plane_objective] at hle
  simp only [firstAxis, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at hle
  have hsq : P 0 1 ^ 2 = 0 := by nlinarith [sq_nonneg (P 0 1)]
  have h01 : P 0 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hsq
  exact ⟨h01, by rw [h01] at hunit; linarith⟩

/-- `λ (1 + 1/λ)² > 1` for every `λ > 0`. -/
theorem one_lt_planeScale {lam : ℝ} (hlam : 0 < lam) : 1 < lam * planeScale lam ^ 2 := by
  have h : lam * planeScale lam ^ 2 = lam + 2 + 1 / lam := by
    unfold planeScale
    field_simp
    ring
  rw [h]
  linarith [one_div_pos.mpr hlam]

/-- **Demographic invariance and occupational preservation both fail, for every `λ > 0`.** In
the plane example with `c = 1 + 1/λ`, an optimal projection exists, and every optimal projection
keeps the full demographic distance `1` and sends the positive occupational distance to `0`. -/
theorem demographicInvariance_fails {lam : ℝ} (hlam : 0 < lam) :
    IsOptimalProjection lam planeDemographic (planeOccupational (planeScale lam)) firstAxis ∧
    ∀ P : Matrix (Fin 1) (Fin 2) ℝ,
      IsOptimalProjection lam planeDemographic (planeOccupational (planeScale lam)) P →
      sqNorm (P *ᵥ (planeDemographic 1 - planeDemographic 0)) = 1 ∧
      sqNorm (planeDemographic 1 - planeDemographic 0) = 1 ∧
      sqNorm (P *ᵥ (planeOccupational (planeScale lam) 1 -
        planeOccupational (planeScale lam) 0)) = 0 ∧
      0 < sqNorm (planeOccupational (planeScale lam) 1 - planeOccupational (planeScale lam) 0) := by
  have hc := one_lt_planeScale hlam
  refine ⟨firstAxis_isOptimal hc.le, fun P hP ↦ ?_⟩
  obtain ⟨h01, h00⟩ := plane_optimal_entries hc hP
  have hc0 : planeScale lam ≠ 0 := by
    have := one_div_pos.mpr hlam
    unfold planeScale
    positivity
  simp only [planeDemographic, planeOccupational, Matrix.cons_val_one, Matrix.cons_val_zero,
    sub_zero, sqNorm_mulVec_one_two, h01]
  refine ⟨by simpa using h00, by simp [sqNorm, dotProduct, Fin.sum_univ_two], by simp, ?_⟩
  simp [sqNorm, dotProduct, Fin.sum_univ_two, hc0, mul_self_pos]

/-- **Property 1 fails.** In the plane example, the feasible projection `(0 1)` gives
demographic distance `0`, below the distance `1` that every optimal projection keeps. So `P*`
does not minimize the demographic distances. -/
theorem property1_fails {lam : ℝ} (hlam : 0 < lam) :
    OrthonormalRows secondAxis ∧
    sqNorm (secondAxis *ᵥ (planeDemographic 1 - planeDemographic 0)) = 0 ∧
    ∀ P : Matrix (Fin 1) (Fin 2) ℝ,
      IsOptimalProjection lam planeDemographic (planeOccupational (planeScale lam)) P →
      sqNorm (secondAxis *ᵥ (planeDemographic 1 - planeDemographic 0)) <
        sqNorm (P *ᵥ (planeDemographic 1 - planeDemographic 0)) := by
  have hsec : sqNorm (secondAxis *ᵥ (planeDemographic 1 - planeDemographic 0)) = 0 := by
    rw [plane_demographic_diff, sqNorm_mulVec_one_two]
    simp [secondAxis]
  refine ⟨(orthonormalRows_one_two_iff _).mpr (by simp [secondAxis]), hsec, fun P hP ↦ ?_⟩
  rw [hsec, ((demographicInvariance_fails hlam).2 P hP).1]
  exact one_pos

/-- **The conclusion of Property 2 fails.** For the occupational difference `x = (0, c)` and any
optimal projection `P`, the paper's `u_⊥ = x − Pᵀ P x` has squared norm `c² > 0`, while
`‖P x‖² = 0`. So `‖P* x‖ ≈ ‖u_⊥‖` is false. -/
theorem property2_conclusion_fails {lam : ℝ} (hlam : 0 < lam) (P : Matrix (Fin 1) (Fin 2) ℝ)
    (hP : IsOptimalProjection lam planeDemographic (planeOccupational (planeScale lam)) P) :
    let x := planeOccupational (planeScale lam) 1 - planeOccupational (planeScale lam) 0
    sqNorm (P *ᵥ x) = 0 ∧ 0 < sqNorm (x - Pᵀ *ᵥ (P *ᵥ x)) := by
  intro x
  obtain ⟨-, -, hzero, hpos⟩ := (demographicInvariance_fails hlam).2 P hP
  have hPx : P *ᵥ x = 0 := dotProduct_self_eq_zero.mp hzero
  refine ⟨hzero, ?_⟩
  rw [hPx, mulVec_zero, sub_zero]
  exact hpos

/-- **`C` need not be positive semidefinite for `λ < 0`.** The paper asserts after Eq. 17 that
`C = S_D + λ S_O` is positive semidefinite but never fixes the sign of `λ`. In the plane example
with `c = 1` and `λ < 0`, the vector `(0, 1)` gives `xᵀ C x = 2λ < 0`. -/
theorem not_psd_of_neg {lam : ℝ} (hlam : lam < 0) :
    ![0, 1] ⬝ᵥ (combinedScatter lam planeDemographic (planeOccupational 1) *ᵥ ![0, 1]) < 0 := by
  simp only [combinedScatter, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, quadForm_scatter]
  simp [planeDemographic, planeOccupational, Fin.sum_univ_two, dotProduct]
  linarith

/-- Sanity check for the collapsing hypothesis of `lam_mul_spread_le_of_collapsing` and
`tendsto_spread_occupational`: in the plane example with `c = 1`, the projection `(1 0)` has
orthonormal rows and collapses the occupational concepts, while the demographic spread it keeps
is positive. -/
theorem collapsing_sanity :
    OrthonormalRows firstAxis ∧ spread (planeOccupational 1) firstAxis = 0 ∧
      0 < spread planeDemographic firstAxis := by
  refine ⟨(orthonormalRows_one_two_iff _).mpr (by simp [firstAxis]), ?_, ?_⟩
  · rw [planeOccupational, spread_pair, sub_zero, sqNorm_mulVec_one_two]
    simp [firstAxis]
  · rw [planeDemographic, spread_pair, sub_zero, sqNorm_mulVec_one_two]
    simp [firstAxis]

/-! ## The three-dimensional example for Property 5 -/

/-- The demographic concepts of the Property 5 example, at `0` and `e₂`. -/
def spaceDemographic : Fin 2 → Fin 3 → ℝ := ![0, ![0, 1, 0]]

/-- The occupational concepts of the Property 5 example, at `0` and `2 e₃`. -/
def spaceOccupational : Fin 2 → Fin 3 → ℝ := ![0, ![0, 0, 2]]

/-- In the Property 5 example with `λ = 1`, `C = diag(0, 2, 8)`. -/
theorem space_combinedScatter :
    combinedScatter 1 spaceDemographic spaceOccupational = diagonal ![0, 2, 8] := by
  rw [combinedScatter, spaceDemographic, spaceOccupational, scatter_pair, scatter_pair]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply, diagonal]

/-- The sorted eigenbasis of `diag(0, 2, 8)`: the standard basis with eigenvalues `0, 2, 8`. -/
noncomputable def spaceEigenbasis :
    SortedEigenbasis (combinedScatter 1 spaceDemographic spaceOccupational) where
  vec i := Pi.single i 1
  val := ![0, 2, 8]
  orthonormal i j := by
    rw [dotProduct_single, mul_one, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  eigen i := by
    rw [space_combinedScatter, diagonal_mulVec_single, mul_one]
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  sorted i j hij := by
    fin_cases i <;> fin_cases j <;> revert hij <;> norm_num [Fin.le_def]

/-- **Property 5's heading fails, read as error `≤ vᵀ C v / λ_max`.** In the Property 5 example,
`P*` keeps `e₁`. For `v = e₂` the squared projection error is `1`, but `vᵀ C v / λ_max = 1/4`. -/
theorem property5_heading_fails :
    let P := optimalProjection spaceEigenbasis (show 1 ≤ 3 by norm_num)
    let v : Fin 3 → ℝ := Pi.single 1 1
    sqNorm (v - Pᵀ *ᵥ (P *ᵥ v)) = 1 ∧
      v ⬝ᵥ (combinedScatter 1 spaceDemographic spaceOccupational *ᵥ v) / spaceEigenbasis.val 2 =
        1 / 4 := by
  intro P v
  have hPv : P *ᵥ v = 0 := by
    ext j
    fin_cases j
    simp [P, v, optimalProjection, spaceEigenbasis, mulVec, dotProduct_single]
  refine ⟨?_, ?_⟩
  · rw [hPv, mulVec_zero, sub_zero]
    exact spaceEigenbasis.sqNorm_vec 1
  · simp only [v, space_combinedScatter, diagonal_mulVec_single, dotProduct_single,
      spaceEigenbasis]
    norm_num

/-- **Sanity check for `projectionError_le`.** In the Property 5 example the hypotheses hold
(eigenvalues `0, 2, 8` are nonnegative, `λ₂ = 2 > 0`), and for `v = e₂` the bound
`vᵀ C v / λ₂ = 1` equals the squared error. -/
theorem property5_corrected_sanity :
    (∀ i, 0 ≤ spaceEigenbasis.val i) ∧ 0 < spaceEigenbasis.val ⟨1, by norm_num⟩ ∧
      (Pi.single 1 1 : Fin 3 → ℝ) ⬝ᵥ
          (combinedScatter 1 spaceDemographic spaceOccupational *ᵥ Pi.single 1 1) /
        spaceEigenbasis.val ⟨1, by norm_num⟩ = 1 := by
  refine ⟨fun i ↦ ?_, by norm_num [spaceEigenbasis], ?_⟩
  · fin_cases i <;> norm_num [spaceEigenbasis]
  · simp only [space_combinedScatter, diagonal_mulVec_single, dotProduct_single, spaceEigenbasis]
    norm_num

/-- **Sanity check for Ky Fan's minimum.** In the Property 5 example the optimal value of Eq. 4
with `d_u = 1` is the smallest eigenvalue `0`, and `P* = e₁ᵀ` attains it. -/
theorem kyFan_sanity :
    smallestSum spaceEigenbasis 1 = 0 ∧
      IsOptimalProjection 1 spaceDemographic spaceOccupational
        (optimalProjection spaceEigenbasis (show 1 ≤ 3 by norm_num)) := by
  refine ⟨?_, optimalProjection_isOptimal _ _⟩
  rw [smallestSum, sum_lowIndices (show 1 ≤ 3 by norm_num)]
  simp [spaceEigenbasis]

end LeanInterp.FunctorDebiasing
