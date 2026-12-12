import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real

/-!
# The pseudo-inverse of a covariance matrix and the whitened spread (Section 5)

This file holds the matrix algebra behind an effective number of axes that does not change when
the axes are re-encoded. It mentions no responses or models. `AxisEffective.lean` applies it to
covariance matrices.

A **reference covariance** `S` (the covariance `Σ₀` of the axes under a fixed reference model) may
be singular: a duplicated axis makes it so. We therefore whiten with the **pseudo-inverse**. We
write `S = U Λ Uᵀ` with `U` orthogonal and `Λ` the diagonal of eigenvalues, and set

  `W = Λ^{+1/2} Uᵀ`, where `Λ^{+1/2}` takes `λ ↦ 1/√λ` on nonzero eigenvalues and `0 ↦ 0`.

The **whitened spread** of a second covariance `T` (the covariance `Σ_P` under the model) is
`M = W T Wᵀ`. It is `Σ₀^{+1/2} Σ_P Σ₀^{+1/2}` up to the orthogonal change of basis `U`, so it has
the same trace and the same spectrum. From it we read two numbers.

* The **whitened variance** `tr M = tr(S⁺ T)`: the total variance of the model, in units of the
  reference.
* The **participation ratio** `(tr M)² / tr(M²)`: how many directions carry that variance.

The main algebraic fact is that both numbers depend on `S` only through any generalized inverse
`G` with `S G S = S`, as long as the range of `T` lies in the range of `S` (`KernelLE S T`). So
both are invariant under every re-encoding with a left inverse, including duplication.

## Main declarations

* `whitening`, `pseudoInverse`, `whitenedSpread`, `whitenedVariance`, `participationRatio`.
* `KernelLE`: the kernel of `S` lies in the kernel of `T`.
* `mul_pseudoInverse_mul_self`: `S S⁺ S = S` for positive semidefinite `S`.
* `whitenedVariance_conj`, `participationRatio_conj`: invariance under `X ↦ A X Aᵀ` for `A` with a
  left inverse.
* `whitenedVariance_self`, `participationRatio_self`: both are `rank S` when `T = S`.
* `whitenedVariance_eq_zero_iff`, `participationRatio_eq_zero_iff`: zero exactly when `T = 0`.
* `participationRatio_smul`: the participation ratio is invariant under scaling `T` by `c ≠ 0`.
-/

namespace LeanInterp.Homogenization

open Matrix Finset

variable {n m : ℕ}

/-! ### The spectral decomposition of a real symmetric matrix -/

/-- The orthogonal matrix whose columns are an orthonormal basis of eigenvectors of a symmetric
real matrix `S` (Mathlib's `eigenvectorUnitary`, read as a real matrix). -/
noncomputable def eigenMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- The eigenvector matrix is orthogonal: `Uᵀ U = 1`. -/
theorem eigenMatrix_transpose_mul {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    (eigenMatrix hS)ᵀ * eigenMatrix hS = 1 := by
  have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- The eigenvector matrix is orthogonal: `U Uᵀ = 1`. -/
theorem eigenMatrix_mul_transpose {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    eigenMatrix hS * (eigenMatrix hS)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- **The spectral theorem for a real symmetric matrix**: `S = U Λ Uᵀ`, with `Λ` the diagonal
matrix of eigenvalues. -/
theorem eq_eigenMatrix_mul {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    S = eigenMatrix hS * diagonal hS.eigenvalues * (eigenMatrix hS)ᵀ := by
  conv_lhs => rw [hS.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Conjugating by the eigenvector matrix and then by its transpose cancels:
`Uᵀ (U D Uᵀ) U = D`. -/
theorem eigenMatrix_conj_cancel {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    (eigenMatrix hS)ᵀ * (eigenMatrix hS * D * (eigenMatrix hS)ᵀ) * eigenMatrix hS = D := by
  simp only [← Matrix.mul_assoc, eigenMatrix_transpose_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eigenMatrix_transpose_mul, Matrix.mul_one]

/-! ### Whitening and the pseudo-inverse -/

/-- **The whitening matrix** `W = Λ^{+1/2} Uᵀ` of a symmetric real matrix `S = U Λ Uᵀ`. Each
eigen-direction with eigenvalue `λ > 0` is rescaled by `1/√λ`. A direction with eigenvalue `0`
is sent to `0`, because Lean sets `0⁻¹ = 0`. A negative eigenvalue is also sent to `0`, since
Lean sets `√λ = 0` for `λ < 0`; we only use `W` on positive semidefinite matrices. For a matrix
that is not symmetric we return `0`. -/
noncomputable def whitening (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if hS : S.IsHermitian then
    diagonal (fun i => (Real.sqrt (hS.eigenvalues i))⁻¹) * (eigenMatrix hS)ᵀ
  else 0

/-- **The pseudo-inverse** `S⁺ = Wᵀ W`. For a positive semidefinite matrix it equals `U Λ⁺ Uᵀ`
(`pseudoInverse_eq`), the usual Moore–Penrose formula, and `S S⁺ S = S`
(`mul_pseudoInverse_mul_self`). On a matrix with a negative eigenvalue it is not a
pseudo-inverse. -/
noncomputable def pseudoInverse (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (whitening S)ᵀ * whitening S

/-- The whitening matrix of a symmetric matrix, unfolded. -/
theorem whitening_eq {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    whitening S = diagonal (fun i => (Real.sqrt (hS.eigenvalues i))⁻¹) * (eigenMatrix hS)ᵀ :=
  by simp only [whitening, hS, ↓reduceDIte]

/-- The pseudo-inverse is symmetric. -/
theorem pseudoInverse_transpose (S : Matrix (Fin n) (Fin n) ℝ) :
    (pseudoInverse S)ᵀ = pseudoInverse S := by
  rw [pseudoInverse, transpose_mul, transpose_transpose]

/-- For `λ ≥ 0`, `(1/√λ)² = 1/λ`, with `0` at `0`. -/
theorem inv_sqrt_mul_inv_sqrt {l : ℝ} (hl : 0 ≤ l) : (Real.sqrt l)⁻¹ * (Real.sqrt l)⁻¹ = l⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hl]

/-- **The pseudo-inverse is `U Λ⁺ Uᵀ`** for a positive semidefinite matrix, where `Λ⁺` inverts
the nonzero eigenvalues and keeps the zero ones. -/
theorem pseudoInverse_eq {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    pseudoInverse S =
      eigenMatrix hS.1 * diagonal (fun i => (hS.1.eigenvalues i)⁻¹) * (eigenMatrix hS.1)ᵀ := by
  rw [pseudoInverse, whitening_eq hS.1, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
  congr 3
  funext i
  exact inv_sqrt_mul_inv_sqrt (hS.eigenvalues_nonneg i)

/-- **`S S⁺ S = S`**: the pseudo-inverse of a positive semidefinite matrix is a generalized
inverse. In the eigenbasis this is `λ λ⁻¹ λ = λ`, true also at `λ = 0`. -/
theorem mul_pseudoInverse_mul_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    S * pseudoInverse S * S = S := by
  set U := eigenMatrix hS.1
  set Λ := diagonal hS.1.eigenvalues
  set D := diagonal fun i => (hS.1.eigenvalues i)⁻¹
  have hspec : S = U * Λ * Uᵀ := eq_eigenMatrix_mul hS.1
  have hUU : Uᵀ * U = 1 := eigenMatrix_transpose_mul hS.1
  have hcore : Λ * D * Λ = Λ := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_inv_mul_cancel _
  rw [pseudoInverse_eq hS]
  calc S * (U * D * Uᵀ) * S = U * Λ * Uᵀ * (U * D * Uᵀ) * (U * Λ * Uᵀ) := by rw [← hspec]
    _ = U * (Λ * (Uᵀ * U) * D * (Uᵀ * U) * Λ) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Λ * D * Λ) * Uᵀ := by rw [hUU, Matrix.mul_one, Matrix.mul_one]
    _ = S := by rw [hcore, hspec]

/-- **`S⁺ = S⁻¹` when `S` is invertible.** The pseudo-inverse extends the inverse. -/
theorem pseudoInverse_eq_inv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdet : IsUnit S.det) : pseudoInverse S = S⁻¹ := by
  have h := mul_pseudoInverse_mul_self hS
  calc pseudoInverse S = S⁻¹ * S * pseudoInverse S * (S * S⁻¹) := by
        rw [nonsing_inv_mul S hdet, mul_nonsing_inv S hdet, Matrix.one_mul, Matrix.mul_one]
    _ = S⁻¹ * (S * pseudoInverse S * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ := by rw [h, nonsing_inv_mul S hdet, Matrix.one_mul]

/-- The `0/1` diagonal matrix with a `1` at each nonzero eigenvalue. In the eigenbasis of `S` it
is the projection on the range of `S`. -/
noncomputable def rangeProjection {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => if hS.eigenvalues i = 0 then 0 else 1

/-- **Whitening the reference itself gives the `0/1` diagonal matrix `rangeProjection`**: `W S Wᵀ`
has entry `1` at each nonzero eigenvalue and `0` at each zero eigenvalue. -/
theorem whitening_mul_mul_transpose {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    whitening S * S * (whitening S)ᵀ = rangeProjection hS.1 := by
  set U := eigenMatrix hS.1
  have hspec := eq_eigenMatrix_mul hS.1
  rw [whitening_eq hS.1, transpose_mul, transpose_transpose, diagonal_transpose]
  conv_lhs => enter [1, 2]; rw [hspec]
  have hmid : Uᵀ * (U * diagonal hS.1.eigenvalues * Uᵀ) * U = diagonal hS.1.eigenvalues :=
    eigenMatrix_conj_cancel hS.1 _
  calc diagonal (fun i => (Real.sqrt (hS.1.eigenvalues i))⁻¹) * Uᵀ *
        (U * diagonal hS.1.eigenvalues * Uᵀ) * (U * diagonal fun i =>
          (Real.sqrt (hS.1.eigenvalues i))⁻¹)
      = diagonal (fun i => (Real.sqrt (hS.1.eigenvalues i))⁻¹) *
          (Uᵀ * (U * diagonal hS.1.eigenvalues * Uᵀ) * U) *
          diagonal (fun i => (Real.sqrt (hS.1.eigenvalues i))⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = rangeProjection hS.1 := by
        rw [hmid, diagonal_mul_diagonal, diagonal_mul_diagonal, rangeProjection]
        congr 1
        funext i
        have hl := hS.eigenvalues_nonneg i
        rw [mul_right_comm, inv_sqrt_mul_inv_sqrt hl]
        split_ifs with h
        · rw [h, mul_zero]
        · exact inv_mul_cancel₀ h

/-- The range projection is idempotent. -/
theorem rangeProjection_mul_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    rangeProjection hS * rangeProjection hS = rangeProjection hS := by
  rw [rangeProjection, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> norm_num

/-- **The trace of the range projection is the rank** (`rank_eq_card_non_zero_eigs`). -/
theorem trace_rangeProjection {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    trace (rangeProjection hS) = S.rank := by
  have hflip : ∀ i, (if hS.eigenvalues i = 0 then (0 : ℝ) else 1) =
      if hS.eigenvalues i ≠ 0 then 1 else 0 := fun i => by
    by_cases h : hS.eigenvalues i = 0 <;> simp [h]
  rw [rangeProjection, trace_diagonal, hS.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  simp_rw [hflip]
  rw [sum_boole]

/-! ### Generalized inverses: what the traces depend on -/

/-- **The kernel condition** (`LE` for the inclusion of kernels): every vector that `S` maps to
`0`, `T` maps to `0` too. For symmetric matrices this says the range of `T` lies in the range of
`S`. -/
def KernelLE (S T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, S *ᵥ x = 0 → T *ᵥ x = 0

/-- **`T` factors through `S`.** If `S, T, G` are symmetric, `S G S = S` and the kernel of `S`
lies in the kernel of `T`, then `T = S (G T G) S`. -/
theorem eq_mul_mul_of_kernelLE {S T G : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (hT : Tᵀ = T)
    (hGt : Gᵀ = G) (hG : S * G * S = S) (hST : KernelLE S T) : T = S * (G * T * G) * S := by
  -- `T` kills the columns of `1 − G S`, since `S` does.
  have hkill : T * (1 - G * S) = 0 := by
    refine Matrix.ext fun i j => ?_
    have hcol : S *ᵥ ((1 - G * S) *ᵥ Pi.single j 1) = 0 := by
      rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG, sub_self,
        zero_mulVec]
    have h := congrFun (hST _ hcol) i
    rwa [mulVec_mulVec, mulVec_single_one, col_apply] at h
  have hTGS : T = T * G * S := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hkill
    rw [Matrix.mul_assoc]
    exact hkill
  have hSGT : T = S * G * T := by
    have h := congrArg transpose hTGS
    rwa [transpose_mul, transpose_mul, hS, hT, hGt, ← Matrix.mul_assoc] at h
  calc T = T * G * S := hTGS
    _ = S * G * T * G * S := by rw [← hSGT]
    _ = S * (G * T * G) * S := by simp only [Matrix.mul_assoc]

/-- **The trace `tr(G T)` does not depend on the generalized inverse.** If `S G S = S` and
`T = S C S`, then `tr(G T) = tr(S C)`. -/
theorem trace_mul_of_genInverse {S G C : Matrix (Fin n) (Fin n) ℝ} (hG : S * G * S = S) :
    trace (G * (S * C * S)) = trace (S * C) :=
  calc trace (G * (S * C * S)) = trace (G * S * C * S) := by simp only [Matrix.mul_assoc]
    _ = trace (S * (G * S * C)) := trace_mul_comm _ _
    _ = trace (S * G * S * C) := by simp only [Matrix.mul_assoc]
    _ = trace (S * C) := by rw [hG]

/-- **The trace `tr((G T)²)` does not depend on the generalized inverse.** If `S G S = S` and
`T = S C S`, then `tr(G T G T) = tr(S C S C)`. -/
theorem trace_sq_of_genInverse {S G C : Matrix (Fin n) (Fin n) ℝ} (hG : S * G * S = S) :
    trace (G * (S * C * S) * (G * (S * C * S))) = trace (S * C * (S * C)) :=
  calc trace (G * (S * C * S) * (G * (S * C * S)))
      = trace (G * S * C * S * G * S * C * S) := by simp only [Matrix.mul_assoc]
    _ = trace (S * (G * S * C * S * G * S * C)) := trace_mul_comm _ _
    _ = trace (S * G * S * C * (S * G * S) * C) := by simp only [Matrix.mul_assoc]
    _ = trace (S * C * (S * C)) := by rw [hG]; simp only [Matrix.mul_assoc]

/-- **A factorization survives conjugation.** If `L A = 1` and `T = S C S`, then
`A T Aᵀ = (A S Aᵀ) (Lᵀ C L) (A S Aᵀ)`. -/
theorem conj_eq_of_factor {S C : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin m) ℝ} (hLA : L * A = 1) :
    A * (S * C * S) * Aᵀ = A * S * Aᵀ * (Lᵀ * C * L) * (A * S * Aᵀ) := by
  have hAL : Aᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLA, transpose_one]
  calc A * (S * C * S) * Aᵀ = A * S * (Aᵀ * Lᵀ) * C * (L * A) * S * Aᵀ := by
        rw [hAL, hLA]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = A * S * Aᵀ * (Lᵀ * C * L) * (A * S * Aᵀ) := by simp only [Matrix.mul_assoc]

/-- The trace `tr(S C)` survives the conjugation of `conj_eq_of_factor`. -/
theorem trace_conj_factor {S C : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin m) ℝ} (hLA : L * A = 1) :
    trace (A * S * Aᵀ * (Lᵀ * C * L)) = trace (S * C) := by
  have hAL : Aᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLA, transpose_one]
  calc trace (A * S * Aᵀ * (Lᵀ * C * L)) = trace (A * (S * (Aᵀ * Lᵀ) * C * L)) := by
        simp only [Matrix.mul_assoc]
    _ = trace (S * (Aᵀ * Lᵀ) * C * L * A) := trace_mul_comm _ _
    _ = trace (S * C) := by rw [hAL, Matrix.mul_assoc _ L A, hLA]; simp

/-- The trace `tr(S C S C)` survives the conjugation of `conj_eq_of_factor`. -/
theorem trace_sq_conj_factor {S C : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin m) ℝ} (hLA : L * A = 1) :
    trace (A * S * Aᵀ * (Lᵀ * C * L) * (A * S * Aᵀ * (Lᵀ * C * L))) =
      trace (S * C * (S * C)) := by
  have hAL : Aᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLA, transpose_one]
  calc trace (A * S * Aᵀ * (Lᵀ * C * L) * (A * S * Aᵀ * (Lᵀ * C * L)))
      = trace (A * (S * (Aᵀ * Lᵀ) * C * (L * A) * S * (Aᵀ * Lᵀ) * C * L)) := by
        simp only [Matrix.mul_assoc]
    _ = trace (S * (Aᵀ * Lᵀ) * C * (L * A) * S * (Aᵀ * Lᵀ) * C * L * A) := trace_mul_comm _ _
    _ = trace (S * C * (S * C)) := by
        rw [hAL, hLA, Matrix.mul_assoc _ L A, hLA]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-! ### Whitened spread, whitened variance and the participation ratio -/

/-- **The whitened spread** `M = W T Wᵀ` of `T` in the metric of `S`. -/
noncomputable def whitenedSpread (S T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  whitening S * T * (whitening S)ᵀ

/-- **The whitened variance** `tr M = tr(S⁺ T)`: the total variance of `T` measured in the units
of `S`, on the range of `S`. -/
noncomputable def whitenedVariance (S T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  trace (whitenedSpread S T)

/-- **The participation ratio** `(tr M)² / tr(M²)` of the whitened spread. Intuitively, if `M` has
`k` equal nonzero eigenvalues and the rest zero, it is `k`; `participationRatio_self` proves the
case `T = S`. It counts the directions that carry the
variance, weighted by how much each carries. Lean sets `0 / 0 = 0`, so it is `0` when `M = 0`. -/
noncomputable def participationRatio (S T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  whitenedVariance S T ^ 2 / trace (whitenedSpread S T * whitenedSpread S T)

/-- The whitened variance is `tr(S⁺ T)`. -/
theorem whitenedVariance_eq_trace (S T : Matrix (Fin n) (Fin n) ℝ) :
    whitenedVariance S T = trace (pseudoInverse S * T) := by
  rw [whitenedVariance, whitenedSpread, trace_mul_cycle, pseudoInverse]

/-- The trace of the squared whitened spread is `tr(S⁺ T S⁺ T)`. -/
theorem trace_whitenedSpread_sq (S T : Matrix (Fin n) (Fin n) ℝ) :
    trace (whitenedSpread S T * whitenedSpread S T) =
      trace (pseudoInverse S * T * (pseudoInverse S * T)) := by
  rw [whitenedSpread, pseudoInverse]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (whitening S)ᵀ]
  simp only [Matrix.mul_assoc]

/-- **With an invertible reference, the whitened variance is `tr(S⁻¹ T)`.** -/
theorem whitenedVariance_of_isUnit {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdet : IsUnit S.det) (T : Matrix (Fin n) (Fin n) ℝ) :
    whitenedVariance S T = trace (S⁻¹ * T) := by
  rw [whitenedVariance_eq_trace, pseudoInverse_eq_inv hS hdet]

/-- **With an invertible reference, the participation ratio is
`tr(S⁻¹ T)² / tr(S⁻¹ T S⁻¹ T)`.** -/
theorem participationRatio_of_isUnit {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdet : IsUnit S.det) (T : Matrix (Fin n) (Fin n) ℝ) :
    participationRatio S T = trace (S⁻¹ * T) ^ 2 / trace (S⁻¹ * T * (S⁻¹ * T)) := by
  rw [participationRatio, whitenedVariance_of_isUnit hS hdet, trace_whitenedSpread_sq,
    pseudoInverse_eq_inv hS hdet]

/-- A positive semidefinite real matrix is symmetric. -/
theorem posSemidef_transpose_eq {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) : Sᵀ = S := by
  have h := hS.1.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- A Hermitian real matrix is symmetric. -/
theorem isHermitian_transpose_eq {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian) : Tᵀ = T := by
  have h := hT.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Under the kernel condition, `T = S C S` with `C = S⁺ T S⁺`. -/
theorem eq_factor_pseudoInverse {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hT : T.IsHermitian) (hST : KernelLE S T) :
    T = S * (pseudoInverse S * T * pseudoInverse S) * S :=
  eq_mul_mul_of_kernelLE (posSemidef_transpose_eq hS) (isHermitian_transpose_eq hT)
    (pseudoInverse_transpose S) (mul_pseudoInverse_mul_self hS) hST

/-- The conjugate `A S Aᵀ` of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_conj {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) : (A * S * Aᵀ).PosSemidef := by
  have h := hS.mul_mul_conjTranspose_same A
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- **The whitened variance is invariant under re-encoding by a map with a left inverse.** Let
`L A = 1`. Replace `S` by `A S Aᵀ` and `T` by `A T Aᵀ`. If `S` is positive semidefinite, `T` is
symmetric and the kernel of `S` lies in the kernel of `T`, the whitened variance is unchanged.
`A` need not be square: duplicating an axis is such a map. -/
theorem whitenedVariance_conj {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hT : T.IsHermitian) (hST : KernelLE S T) {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin m) ℝ} (hLA : L * A = 1) :
    whitenedVariance (A * S * Aᵀ) (A * T * Aᵀ) = whitenedVariance S T := by
  set C := pseudoInverse S * T * pseudoInverse S
  have hfac : T = S * C * S := eq_factor_pseudoInverse hS hT hST
  have hG' := mul_pseudoInverse_mul_self (posSemidef_conj hS A)
  rw [whitenedVariance_eq_trace, whitenedVariance_eq_trace, hfac, conj_eq_of_factor hLA,
    trace_mul_of_genInverse hG', trace_conj_factor hLA,
    trace_mul_of_genInverse (mul_pseudoInverse_mul_self hS)]

/-- **The participation ratio is invariant under re-encoding by a map with a left inverse**, under
the hypotheses of `whitenedVariance_conj`. -/
theorem participationRatio_conj {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hT : T.IsHermitian) (hST : KernelLE S T) {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin m) ℝ} (hLA : L * A = 1) :
    participationRatio (A * S * Aᵀ) (A * T * Aᵀ) = participationRatio S T := by
  set C := pseudoInverse S * T * pseudoInverse S
  have hfac : T = S * C * S := eq_factor_pseudoInverse hS hT hST
  have hG' := mul_pseudoInverse_mul_self (posSemidef_conj hS A)
  have hsq : trace (whitenedSpread (A * S * Aᵀ) (A * T * Aᵀ) *
      whitenedSpread (A * S * Aᵀ) (A * T * Aᵀ)) =
      trace (whitenedSpread S T * whitenedSpread S T) := by
    rw [trace_whitenedSpread_sq, trace_whitenedSpread_sq, hfac, conj_eq_of_factor hLA,
      trace_sq_of_genInverse hG', trace_sq_conj_factor hLA,
      trace_sq_of_genInverse (mul_pseudoInverse_mul_self hS)]
  rw [participationRatio, participationRatio, whitenedVariance_conj hS hT hST hLA, hsq]

/-! ### The reference against itself -/

/-- **The whitened variance of the reference against itself is its rank.** -/
theorem whitenedVariance_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    whitenedVariance S S = S.rank := by
  rw [whitenedVariance, whitenedSpread, whitening_mul_mul_transpose hS, trace_rangeProjection]

/-- **The participation ratio of the reference against itself is its rank.** All nonzero
eigenvalues of the whitened spread are `1`. -/
theorem participationRatio_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    participationRatio S S = S.rank := by
  rw [participationRatio, whitenedVariance_self hS, whitenedSpread,
    whitening_mul_mul_transpose hS, rangeProjection_mul_self, trace_rangeProjection]
  rcases eq_or_ne (S.rank : ℝ) 0 with h | h
  · rw [h]; norm_num
  · field_simp

/-! ### Zero exactly at homogenization -/

/-- The whitened spread of a positive semidefinite `T` is positive semidefinite. -/
theorem whitenedSpread_posSemidef (S : Matrix (Fin n) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosSemidef) : (whitenedSpread S T).PosSemidef :=
  posSemidef_conj hT _

/-- **The whitened variance is nonnegative** when `T` is positive semidefinite. -/
theorem whitenedVariance_nonneg (S : Matrix (Fin n) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosSemidef) : 0 ≤ whitenedVariance S T :=
  (whitenedSpread_posSemidef S hT).trace_nonneg

/-- **The whitened spread vanishes exactly when `T` does**, under the kernel condition. If
`M = W T Wᵀ = 0` then `T = S (Wᵀ M W) S = 0`. -/
theorem whitenedSpread_eq_zero_iff {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hT : T.IsHermitian) (hST : KernelLE S T) : whitenedSpread S T = 0 ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [whitenedSpread, h, Matrix.mul_zero, Matrix.zero_mul]⟩
  have hC : pseudoInverse S * T * pseudoInverse S =
      (whitening S)ᵀ * whitenedSpread S T * whitening S := by
    rw [whitenedSpread, pseudoInverse]; simp only [Matrix.mul_assoc]
  rw [eq_factor_pseudoInverse hS hT hST, hC, h]
  simp

/-- **The whitened variance is zero exactly when `T` is zero**, for positive semidefinite `S` and
`T` with the kernel condition. -/
theorem whitenedVariance_eq_zero_iff {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (hST : KernelLE S T) : whitenedVariance S T = 0 ↔ T = 0 := by
  rw [whitenedVariance, (whitenedSpread_posSemidef S hT).trace_eq_zero_iff,
    whitenedSpread_eq_zero_iff hS hT.1 hST]

/-- The trace of `M M` is zero exactly when the symmetric matrix `M` is zero. -/
theorem trace_mul_self_eq_zero_iff {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    trace (M * M) = 0 ↔ M = 0 := by
  have h := trace_mul_conjTranspose_self_eq_zero_iff (A := M)
  rwa [hM.eq] at h

/-- **The participation ratio is zero exactly when `T` is zero**, under the hypotheses of
`whitenedVariance_eq_zero_iff`. -/
theorem participationRatio_eq_zero_iff {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (hST : KernelLE S T) : participationRatio S T = 0 ↔ T = 0 := by
  have hM := (whitenedSpread_posSemidef S hT).1
  rw [participationRatio, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero,
    whitenedVariance_eq_zero_iff hS hT hST, trace_mul_self_eq_zero_iff hM,
    whitenedSpread_eq_zero_iff hS hT.1 hST, or_self]

/-! ### Scale -/

/-- The whitened spread is linear in `T`. -/
theorem whitenedSpread_smul (S T : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    whitenedSpread S (c • T) = c • whitenedSpread S T := by
  rw [whitenedSpread, whitenedSpread, Matrix.mul_smul, Matrix.smul_mul]

/-- **The participation ratio is invariant under scaling `T`**: multiplying `T` by any `c ≠ 0`
leaves it unchanged. So it need not shrink to `0` as a model concentrates
(`effectiveAxisCount_jumps` in `AxisEffectiveExamples.lean`). -/
theorem participationRatio_smul (S T : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0) :
    participationRatio S (c • T) = participationRatio S T := by
  rw [participationRatio, participationRatio, whitenedVariance, whitenedVariance,
    whitenedSpread_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, mul_pow]
  rcases eq_or_ne (trace (whitenedSpread S T * whitenedSpread S T)) 0 with h | h
  · rw [h]; simp
  · field_simp

end LeanInterp.Homogenization
