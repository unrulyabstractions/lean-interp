import LeanInterp.Homogenization.AxisEffective

/-!
# Effective number of axes: bounds, and a graded count (Section 5)

The participation ratio of `AxisEffective.lean` behaves like a count of axes. When the model is
not homogenized it lies between `1` and the covariance rank of the model, and it never exceeds
the rank of the reference covariance (`one_le_effectiveAxisCount`,
`effectiveAxisCount_le_covarianceRank`, `effectiveAxisCount_le_rank_reference`). The proof reads
both traces from the eigenvalues `μᵢ ≥ 0` of the whitened spread: `(∑ μᵢ)² ≥ ∑ μᵢ²`, and
Cauchy–Schwarz over the nonzero `μᵢ`.

The participation ratio is invariant under scaling the variance, so it jumps from at least `1` to
`0` at homogenization. The whitened variance does see the amount, but it can exceed the number of
axes. Their minimum keeps the good properties of both:

  `N_graded = min(tr(Σ₀⁺ Σ_P), (tr M)² / tr(M²))`.

It is invariant under every affine re-encoding with a left inverse, including duplication. It is
the rank of `Σ₀` at `P = P₀`. It lies between `0` and the rank of `Σ₀`, and below the covariance
rank of the model. It is `0` exactly at homogenization. Near homogenization it is at most the
whitened variance, which is small (`gradedAxisCount_le_axisWhitenedVariance`).

## Main declarations

* `trace_eq_sum_eigenvalues_real`, `trace_mul_self_eq_sum_sq`: traces from the spectrum.
* `trace_mul_self_le_sq_trace`, `sq_trace_le_rank_mul_trace_mul_self`: the two inequalities.
* `one_le_participationRatio`, `participationRatio_le_rank_spread`, `rank_whitenedSpread_le_left`,
  `rank_whitenedSpread_le_right`.
* `one_le_effectiveAxisCount`, `effectiveAxisCount_le_rank_reference`,
  `effectiveAxisCount_le_covarianceRank`, `effectiveAxisCount_le_numAxes`.
* `gradedAxisCount` and its properties.
-/

namespace LeanInterp.Homogenization

open Matrix Finset

variable {Y : Type*} {n m : ℕ}

/-! ### Traces from the spectrum -/

/-- **The trace of a symmetric real matrix is the sum of its eigenvalues.** -/
theorem trace_eq_sum_eigenvalues_real {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    trace M = ∑ i, hM.eigenvalues i := by
  conv_lhs => rw [eq_eigenMatrix_mul hM]
  rw [trace_mul_cycle, eigenMatrix_transpose_mul, Matrix.one_mul, trace_diagonal]

/-- **The trace of `M M` is the sum of the squared eigenvalues.** -/
theorem trace_mul_self_eq_sum_sq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    trace (M * M) = ∑ i, hM.eigenvalues i ^ 2 := by
  set U := eigenMatrix hM
  set Λ := diagonal hM.eigenvalues
  have hspec : M = U * Λ * Uᵀ := eq_eigenMatrix_mul hM
  have hUU : Uᵀ * U = 1 := eigenMatrix_transpose_mul hM
  calc trace (M * M) = trace (U * Λ * Uᵀ * (U * Λ * Uᵀ)) := by rw [← hspec]
    _ = trace (U * (Λ * (Uᵀ * U) * Λ * Uᵀ)) := by simp only [Matrix.mul_assoc]
    _ = trace (Λ * (Uᵀ * U) * Λ * Uᵀ * U) := trace_mul_comm _ _
    _ = trace (Λ * Λ) := by
        rw [Matrix.mul_assoc _ Uᵀ U, hUU, Matrix.mul_one, Matrix.mul_one]
    _ = ∑ i, hM.eigenvalues i ^ 2 := by
        rw [diagonal_mul_diagonal, trace_diagonal]
        simp only [sq]

/-- `tr(M M) ≥ 0` for a symmetric real matrix. -/
theorem trace_mul_self_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    0 ≤ trace (M * M) := by
  rw [trace_mul_self_eq_sum_sq hM]
  exact sum_nonneg fun i _ => sq_nonneg _

/-- **`tr(M²) ≤ (tr M)²` for a positive semidefinite matrix**: `∑ μᵢ² ≤ (∑ μᵢ)²` when every
`μᵢ ≥ 0`. -/
theorem trace_mul_self_le_sq_trace {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    trace (M * M) ≤ trace M ^ 2 := by
  have hμ := hM.eigenvalues_nonneg
  rw [trace_mul_self_eq_sum_sq hM.1, trace_eq_sum_eigenvalues_real hM.1, sq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hμ j) (mem_univ i)) (hμ i)

/-- **`(tr M)² ≤ rank M · tr(M²)`**, by Cauchy–Schwarz over the nonzero eigenvalues. -/
theorem sq_trace_le_rank_mul_trace_mul_self {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : trace M ^ 2 ≤ M.rank * trace (M * M) := by
  set μ := hM.eigenvalues
  set F := univ.filter fun i => μ i ≠ 0
  have hsum : ∑ i, μ i = ∑ i ∈ F, 1 * μ i := by
    simp only [one_mul, F]
    exact (sum_filter_ne_zero univ).symm
  have hcard : (M.rank : ℝ) = ∑ i ∈ F, (1 : ℝ) ^ 2 := by
    rw [hM.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, F, μ]
  have hsq : ∑ i ∈ F, μ i ^ 2 ≤ ∑ i, μ i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ F) fun i _ _ => sq_nonneg _
  have hF : 0 ≤ ∑ i ∈ F, (1 : ℝ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [trace_eq_sum_eigenvalues_real hM, trace_mul_self_eq_sum_sq hM, hsum, hcard]
  exact (sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) μ).trans
    (mul_le_mul_of_nonneg_left hsq hF)

/-! ### Bounds on the participation ratio -/

/-- **The participation ratio is at most the rank of the whitened spread.** -/
theorem participationRatio_le_rank_spread (S : Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) :
    participationRatio S T ≤ (whitenedSpread S T).rank := by
  have hM := (whitenedSpread_posSemidef S hT).1
  rcases (trace_mul_self_nonneg hM).eq_or_lt with h | h
  · rw [participationRatio, ← h, div_zero]
    exact Nat.cast_nonneg _
  · rw [participationRatio, div_le_iff₀ h, whitenedVariance]
    exact sq_trace_le_rank_mul_trace_mul_self hM

/-- **The participation ratio is at least `1`** when the whitened spread is not zero. -/
theorem one_le_participationRatio (S : Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) (hne : whitenedSpread S T ≠ 0) :
    1 ≤ participationRatio S T := by
  have hM := whitenedSpread_posSemidef S hT
  have hpos : 0 < trace (whitenedSpread S T * whitenedSpread S T) :=
    (trace_mul_self_nonneg hM.1).lt_of_ne fun h => hne ((trace_mul_self_eq_zero_iff hM.1).1 h.symm)
  rw [participationRatio, le_div_iff₀ hpos, one_mul, whitenedVariance]
  exact trace_mul_self_le_sq_trace hM

/-- The participation ratio is nonnegative when `T` is positive semidefinite. -/
theorem participationRatio_nonneg (S : Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) : 0 ≤ participationRatio S T :=
  div_nonneg (sq_nonneg _) (trace_mul_self_nonneg (whitenedSpread_posSemidef S hT).1)

/-- **The whitened spread has rank at most that of `T`.** -/
theorem rank_whitenedSpread_le_right (S T : Matrix (Fin n) (Fin n) ℝ) :
    (whitenedSpread S T).rank ≤ T.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- **The whitening matrix of a positive semidefinite `S` has the rank of `S`.** It is a
diagonal matrix with a nonzero entry exactly at each nonzero eigenvalue, times an orthogonal
matrix. -/
theorem rank_whitening {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (whitening S).rank = S.rank := by
  have hdet : IsUnit (eigenMatrix hS.1)ᵀ.det :=
    isUnit_det_of_left_inverse (eigenMatrix_mul_transpose hS.1)
  rw [whitening_eq hS.1, rank_mul_eq_left_of_isUnit_det _ _ hdet, rank_diagonal,
    hS.1.rank_eq_card_non_zero_eigs]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  rw [ne_eq, inv_eq_zero, Real.sqrt_eq_zero (hS.eigenvalues_nonneg i)]

/-- **The whitened spread has rank at most that of `S`.** -/
theorem rank_whitenedSpread_le_left {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (T : Matrix (Fin n) (Fin n) ℝ) : (whitenedSpread S T).rank ≤ S.rank := by
  rw [← rank_whitening hS]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)

/-! ### Bounds on the effective number of axes -/

/-- **The effective number of axes never exceeds the rank of the reference covariance.** -/
theorem effectiveAxisCount_le_rank_reference [Finite Y] (P₀ P : PMF Y) (f : Y → Fin n → ℝ) :
    effectiveAxisCount P₀ P f ≤ (covMat P₀ f).rank :=
  (participationRatio_le_rank_spread _ (covMat_posSemidef P f)).trans
    (Nat.cast_le.2 (rank_whitenedSpread_le_left (covMat_posSemidef P₀ f) _))

/-- **The effective number of axes never exceeds the covariance rank of the model.** So it is a
graded count below the covariance rank of `AxisCovariance.lean`. -/
theorem effectiveAxisCount_le_covarianceRank [Finite Y] (P₀ P : PMF Y)
    (B : BehaviorCharacterization Y n) : effectiveAxisCount P₀ P B.score ≤ covarianceRank P B :=
  (participationRatio_le_rank_spread _ (covMat_posSemidef P B.score)).trans
    (Nat.cast_le.2 (rank_whitenedSpread_le_right _ _))

/-- **The effective number of axes never exceeds the number of axes.** -/
theorem effectiveAxisCount_le_numAxes [Finite Y] (P₀ P : PMF Y) (f : Y → Fin n → ℝ) :
    effectiveAxisCount P₀ P f ≤ n :=
  (effectiveAxisCount_le_rank_reference P₀ P f).trans (Nat.cast_le.2 (rank_le_width _))

/-- **The effective number of axes is at least `1` when the model is not homogenized**, assuming
`P ≪ P₀`. So it jumps from at least `1` to `0` at homogenization. -/
theorem one_le_effectiveAxisCount [Finite Y] {P₀ P : PMF Y} (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0)
    {f : Y → Fin n → ℝ} (hP : ¬ ∀ y, P y ≠ 0 → f y = meanVec P f) :
    1 ≤ effectiveAxisCount P₀ P f := by
  refine one_le_participationRatio _ (covMat_posSemidef P f) fun h => hP ?_
  rw [← covMat_eq_zero_iff]
  exact (whitenedSpread_eq_zero_iff (covMat_posSemidef P₀ f) (covMat_posSemidef P f).1
    (kernelLE_covMat hsupp f)).1 h

/-- The effective number of axes is nonnegative. -/
theorem effectiveAxisCount_nonneg [Finite Y] (P₀ P : PMF Y) (f : Y → Fin n → ℝ) :
    0 ≤ effectiveAxisCount P₀ P f :=
  participationRatio_nonneg _ (covMat_posSemidef P f)

/-! ### A graded count: the minimum of the two -/

/-- **The graded number of axes** `min(tr(Σ₀⁺ Σ_P), (tr M)² / tr(M²))`: the smaller of the
whitened variance and the effective number of axes. It counts axes like the effective number,
and it is at most the whitened variance (`gradedAxisCount_le_axisWhitenedVariance`). -/
noncomputable def gradedAxisCount (P₀ P : PMF Y) (f : Y → Fin n → ℝ) : ℝ :=
  min (axisWhitenedVariance P₀ P f) (effectiveAxisCount P₀ P f)

/-- **The graded count is invariant under affine re-encoding** `A f + c` with `L A = 1`,
assuming `P ≪ P₀`. -/
theorem gradedAxisCount_affine [Finite Y] {P₀ P : PMF Y} (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0)
    (f : Y → Fin n → ℝ) {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin n) (Fin m) ℝ}
    (hLA : L * A = 1) (c : Fin m → ℝ) :
    gradedAxisCount P₀ P (fun y => A *ᵥ f y + c) = gradedAxisCount P₀ P f := by
  rw [gradedAxisCount, axisWhitenedVariance_affine hsupp f hLA c,
    effectiveAxisCount_affine hsupp f hLA c, gradedAxisCount]

/-- **Duplicating axis `k` keeps the graded count**, when `P ≪ P₀`. -/
theorem gradedAxisCount_duplicateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) :
    gradedAxisCount P₀ P (duplicateAxisAt B k).score = gradedAxisCount P₀ P B.score := by
  rw [gradedAxisCount, axisWhitenedVariance_duplicateAxisAt hsupp,
    effectiveAxisCount_duplicateAxisAt hsupp, gradedAxisCount]

/-- **Negating axis `k` keeps the graded count**, when `P ≪ P₀`. -/
theorem gradedAxisCount_negateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) :
    gradedAxisCount P₀ P (negateAxisAt B k).score = gradedAxisCount P₀ P B.score := by
  rw [gradedAxisCount, axisWhitenedVariance_negateAxisAt hsupp,
    effectiveAxisCount_negateAxisAt hsupp, gradedAxisCount]

/-- **Permuting the axes keeps the graded count**, when `P ≪ P₀`. -/
theorem gradedAxisCount_permuteAxes [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) :
    gradedAxisCount P₀ P (permuteAxes B σ).score = gradedAxisCount P₀ P B.score := by
  rw [gradedAxisCount, axisWhitenedVariance_permuteAxes hsupp,
    effectiveAxisCount_permuteAxes hsupp, gradedAxisCount]

/-- **At `P = P₀` the graded count is the rank of `Σ₀`**, so it is `n` when `Σ₀` has full rank. -/
theorem gradedAxisCount_self [Finite Y] (P₀ : PMF Y) (f : Y → Fin n → ℝ) :
    gradedAxisCount P₀ P₀ f = (covMat P₀ f).rank := by
  rw [gradedAxisCount, axisWhitenedVariance_self, effectiveAxisCount_self, min_self]

/-- **The graded count is zero exactly when the model is homogenized**, assuming `P ≪ P₀`. -/
theorem gradedAxisCount_eq_zero_iff [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (f : Y → Fin n → ℝ) :
    gradedAxisCount P₀ P f = 0 ↔ ∀ y, P y ≠ 0 → f y = meanVec P f := by
  have h1 := axisWhitenedVariance_nonneg P₀ P f
  have h2 := effectiveAxisCount_nonneg P₀ P f
  rw [gradedAxisCount]
  constructor
  · intro h
    rcases min_choice (axisWhitenedVariance P₀ P f) (effectiveAxisCount P₀ P f) with hm | hm
    · exact (axisWhitenedVariance_eq_zero_iff hsupp f).1 (hm ▸ h)
    · exact (effectiveAxisCount_eq_zero_iff hsupp f).1 (hm ▸ h)
  · intro h
    rw [(axisWhitenedVariance_eq_zero_iff hsupp f).2 h, min_eq_left h2]

/-- **The graded count is at most the whitened variance**, which goes to `0` as the model
concentrates. -/
theorem gradedAxisCount_le_axisWhitenedVariance (P₀ P : PMF Y) (f : Y → Fin n → ℝ) :
    gradedAxisCount P₀ P f ≤ axisWhitenedVariance P₀ P f :=
  min_le_left _ _

/-- **The graded count lies between `0` and the rank of the reference covariance.** -/
theorem gradedAxisCount_mem_Icc [Finite Y] (P₀ P : PMF Y) (f : Y → Fin n → ℝ) :
    0 ≤ gradedAxisCount P₀ P f ∧ gradedAxisCount P₀ P f ≤ (covMat P₀ f).rank :=
  ⟨le_min (axisWhitenedVariance_nonneg P₀ P f) (effectiveAxisCount_nonneg P₀ P f),
    (min_le_right _ _).trans (effectiveAxisCount_le_rank_reference P₀ P f)⟩

/-- **The graded count never exceeds the covariance rank of the model.** -/
theorem gradedAxisCount_le_covarianceRank [Finite Y] (P₀ P : PMF Y)
    (B : BehaviorCharacterization Y n) : gradedAxisCount P₀ P B.score ≤ covarianceRank P B :=
  (min_le_right _ _).trans (effectiveAxisCount_le_covarianceRank P₀ P B)

end LeanInterp.Homogenization
