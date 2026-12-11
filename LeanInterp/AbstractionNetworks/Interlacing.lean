import LeanInterp.AbstractionNetworks.CLCA
import LeanInterp.Common.Spectral

/-!
# Cauchy interlacing for Stiefel compressions, and Corollary 24

D'Acunto, Di Lorenzo and Barbarossa, Section 6.5, Equations (2) and (31), Corollary 24.

Compress a symmetric matrix `C ∈ ℝ^{ℓ×ℓ}` by a Stiefel matrix `V ∈ St(ℓ, h)`: `K = Vᵀ C V`. The
eigenvalues of `K` then **interlace** those of `C`. In decreasing order,
`λ↓_{j + ℓ - h} ≤ κ↓_j ≤ λ↓_j`. The paper cites this Ostrowski-type fact for Equation (2) and uses
it for Corollary 24 on mixture covariances.

The proof is the classical Courant–Fischer counting argument. It does not depend on the paper,
so it lives in `LeanInterp/Common/Spectral.lean`, which states it for symmetric operators on any
finite-dimensional real inner product space and for real matrices with `Vᵀ V = 1`
(`Matrix.IsHermitian.eigenvalues₀_compression_le`,
`Matrix.IsHermitian.le_eigenvalues₀_compression`). The general lemmas keep their names
(`Submodule.exists_mem_inf_ne_zero`, `LinearMap.IsSymmetric.eigenSpan`,
`LinearMap.IsSymmetric.eigenvalues_le_of_compression` and the others). This file specializes them
to the paper's Stiefel matrices.

## Main declarations

* `AbstractionNetworks.inner_compression`, `AbstractionNetworks.sortedEigenvalues_apply`.
* `AbstractionNetworks.cauchyInterlacing`: the statement `CauchyInterlacing` of `CLCA.lean`.
* `AbstractionNetworks.corollary24`: Corollary 24 (`Corollary24Statement`).
-/

open Module InnerProductSpace

/-! ## Stiefel compressions of matrices -/

namespace AbstractionNetworks

open Matrix

variable {ℓ h : ℕ}

/-- The quadratic form of the compression `Vᵀ C V` at `y` is the quadratic form of `C` at `V y`. -/
theorem inner_compression (V : Matrix (Fin ℓ) (Fin h) ℝ) (C : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (y : EuclideanSpace ℝ (Fin h)) :
    ⟪toEuclideanLin V y, toEuclideanLin C (toEuclideanLin V y)⟫_ℝ =
      ⟪y, toEuclideanLin (Vᵀ * C * V) y⟫_ℝ :=
  inner_toEuclideanLin_compression V C y

/-- The sorted eigenvalues of a symmetric matrix are the eigenvalues of its map between Euclidean
spaces, re-indexed by `Fin.cast`. -/
theorem sortedEigenvalues_apply {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHermitian)
    (k : Fin d) :
    sortedEigenvalues hC k = (isSymmetric_toEuclideanLin_iff.mpr hC).eigenvalues
      finrank_euclideanSpace (Fin.cast (Fintype.card_fin d).symm k) := rfl

/-- **Cauchy interlacing for a Stiefel compression.** For `V ∈ St(ℓ, h)` and a symmetric `C`, the
eigenvalues of `Vᵀ C V` interlace those of `C`: in decreasing order,
`λ↓_{j + ℓ - h} ≤ κ↓_j ≤ λ↓_j` (Equations 2 and 31). This proves `CauchyInterlacing`. -/
theorem cauchyInterlacing : CauchyInterlacing := by
  intro ℓ h V C hV hC hK j
  refine ⟨IsHermitian.le_eigenvalues₀_compression hV hC hK _ _ ?_,
    IsHermitian.eigenvalues₀_compression_le hV hC hK _ _ ?_⟩
  · simp only [Fin.val_cast, Fintype.card_fin]
  · simp only [Fin.val_cast]

/-- **Corollary 24 (spectral interlacing for Gaussian mixtures).** If a CLCA that satisfies SEP
abstracts the mixture `χℓ` to `χh`, the eigenvalues of the two mixture covariances interlace
(Equation 31). The mixture step is `corollary24_of_cauchyInterlacing`; the interlacing is
`cauchyInterlacing`. -/
theorem corollary24 : Corollary24Statement :=
  corollary24_of_cauchyInterlacing cauchyInterlacing

end AbstractionNetworks
