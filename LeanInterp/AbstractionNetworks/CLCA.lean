import LeanInterp.AbstractionNetworks.GaussianMixture

/-!
# Constructive linear causal abstraction (D'Acunto, Di Lorenzo and Barbarossa, Sections 4 and 6.1)

A **constructive linear causal abstraction** (CLCA) compresses a low-level model with `ℓ` variables
into a high-level model with `h` variables in two steps. First a **partition** sends every low-level
variable to exactly one high-level variable, its cell (the binary matrix `Bᵀ`). Then a real matrix
`Vᵀ ∈ ℝ^{h×ℓ}` reads each high-level value as a linear combination of the values in its cell: the
entries of `Vᵀ` can be nonzero only where `Bᵀ` has a one.

We store the **embedding** `V ∈ ℝ^{ℓ×h}`; the abstraction is its transpose. The paper's
**semantic embedding principle** (SEP) asks that embedding a high-level state and abstracting it
back recovers it: `Vᵀ V = I`. Such a `V` lies on the **Stiefel manifold** `St(ℓ, h)` (Equation 1).

On causal knowledge, a CLCA acts by pushforward: the high-level Gaussian mixture is the image of the
low-level one under `Vᵀ` (Equation 11). Lemma 6 says CLCAs compose. Lemma 22 says that
conjugating a covariance by a Stiefel matrix keeps its nonzero eigenvalues.

## Main declarations

* `IsStiefel`: Equation (1), `Vᵀ V = I`.
* `IsStiefel.mul`, `IsStiefel.mulVec_injective`, `IsStiefel.transpose_mulVec_mulVec`.
* `CLCA`: the partition and the embedding matrix with the support condition.
* `CLCA.comp`, `CLCA.comp_structure`, `CLCA.comp_isStiefel`: Lemma 6.
* `CLCA.AbstractsMixture`: the high-level mixture is the abstraction of the low-level one
  (Equation 11).
* `charpoly_conj_stiefel`: Lemma 22, as an identity of characteristic polynomials.
* `CauchyInterlacing`, `Corollary24Statement`, `corollary24_of_cauchyInterlacing`: Corollary 24
  and Equation (2), reduced to Cauchy interlacing. `Interlacing.lean` proves interlacing
  (`cauchyInterlacing`) and so Corollary 24 (`corollary24`).
-/

namespace AbstractionNetworks

open Matrix Polynomial

/-- **Equation (1).** The matrix `V ∈ ℝ^{ℓ×h}` lies on the **Stiefel manifold** `St(ℓ, h)`: its
columns are orthonormal, `Vᵀ V = I_h`. For an embedding `V` of a CLCA this is the semantic
embedding principle: abstracting an embedded state gives it back. -/
def IsStiefel {ℓ h : ℕ} (V : Matrix (Fin ℓ) (Fin h) ℝ) : Prop := Vᵀ * V = 1

namespace IsStiefel

variable {ℓ m h : ℕ}

/-- The semantic embedding principle on vectors: `Vᵀ (V y) = y`. -/
theorem transpose_mulVec_mulVec {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V)
    (y : Fin h → ℝ) : Vᵀ *ᵥ (V *ᵥ y) = y := by
  rw [mulVec_mulVec, hV, one_mulVec]

/-- A Stiefel embedding is injective. -/
theorem mulVec_injective {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V) :
    Function.Injective (V *ᵥ ·) := fun y z hyz ↦ by
  simpa [hV.transpose_mulVec_mulVec] using congrArg (Vᵀ *ᵥ ·) hyz

/-- Stiefel matrices compose: if `V₁ ∈ St(ℓ, m)` and `V₂ ∈ St(m, h)` then `V₁ V₂ ∈ St(ℓ, h)`. -/
theorem mul {V₁ : Matrix (Fin ℓ) (Fin m) ℝ} {V₂ : Matrix (Fin m) (Fin h) ℝ}
    (h₁ : IsStiefel V₁) (h₂ : IsStiefel V₂) : IsStiefel (V₁ * V₂) := by
  unfold IsStiefel at *
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₁ᵀ, h₁, Matrix.one_mul, h₂]

/-- The identity is a Stiefel matrix. -/
theorem one : IsStiefel (1 : Matrix (Fin h) (Fin h) ℝ) := by
  simp [IsStiefel]

end IsStiefel

/-! ## Matrices as maps of Euclidean spaces -/

section EuclideanMaps

variable {ℓ m h : ℕ}

/-- The map of a product of matrices is the composite of their maps. -/
theorem toEuclideanLin_mul_apply (A : Matrix (Fin ℓ) (Fin m) ℝ) (B : Matrix (Fin m) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin h)) :
    toEuclideanLin (A * B) y = toEuclideanLin A (toEuclideanLin B y) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-- The transpose of a real matrix is the adjoint of its map between Euclidean spaces:
`⟪y, Vᵀ x⟫ = ⟪V y, x⟫`. -/
theorem inner_toEuclideanLin_transpose (V : Matrix (Fin ℓ) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin ℓ)) :
    inner ℝ y (toEuclideanLin Vᵀ x) = inner ℝ (toEuclideanLin V y) x := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-- **Abstracting an embedded vector gives it back** for a Stiefel embedding: `Vᵀ (V y) = y`. -/
theorem IsStiefel.toEuclideanLin_transpose_apply {V : Matrix (Fin ℓ) (Fin h) ℝ}
    (hV : IsStiefel V) (y : EuclideanSpace ℝ (Fin h)) :
    toEuclideanLin Vᵀ (toEuclideanLin V y) = y := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, hV.transpose_mulVec_mulVec]

/-- **A Stiefel embedding keeps lengths:** `‖V y‖ = ‖y‖` when `Vᵀ V = I`. -/
theorem IsStiefel.norm_toEuclideanLin {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V)
    (y : EuclideanSpace ℝ (Fin h)) : ‖toEuclideanLin V y‖ = ‖y‖ := by
  have hsq : ‖toEuclideanLin V y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_transpose, hV.toEuclideanLin_transpose_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

end EuclideanMaps

/-- A **constructive linear causal abstraction** (CLCA) from a model with `ℓ` variables to a model
with `h` variables (Section 4). The partition `cell` is the structural map `Bᵀ`: every low-level
variable is relevant and belongs to exactly one cell, and every high-level variable has a non-empty
cell. The embedding `V ∈ ℝ^{ℓ×h}` gives the abstraction `Vᵀ`; its entries vanish outside the
partition. -/
structure CLCA (ℓ h : ℕ) where
  /-- The cell of each low-level variable: the high-level variable it is aggregated into. -/
  cell : Fin ℓ → Fin h
  /-- Every high-level variable has a non-empty cell (the structural map is surjective). -/
  cell_surjective : Function.Surjective cell
  /-- The embedding `V`; the abstraction map on values is `Vᵀ`. -/
  embedding : Matrix (Fin ℓ) (Fin h) ℝ
  /-- The nonzero entries of `Vᵀ` are determined by the ones in `Bᵀ`: the low-level variable `i`
  contributes only to the high-level variable of its cell. -/
  support : ∀ i j, embedding i j ≠ 0 → cell i = j

namespace CLCA

variable {ℓ m h : ℕ}

/-- The binary **structure matrix** `B ∈ {0,1}^{ℓ×h}` of the partition: `B i j = 1` exactly when
the low-level variable `i` lies in the cell of the high-level variable `j`. -/
def structureMatrix (α : CLCA ℓ h) : Matrix (Fin ℓ) (Fin h) ℝ :=
  fun i j ↦ if α.cell i = j then 1 else 0

/-- The abstraction map on values, `x ↦ Vᵀ x`. -/
def abstract (α : CLCA ℓ h) (x : Fin ℓ → ℝ) : Fin h → ℝ := α.embeddingᵀ *ᵥ x

/-- The abstraction reads each high-level variable from its own cell only. -/
theorem abstract_apply (α : CLCA ℓ h) (x : Fin ℓ → ℝ) (j : Fin h) :
    α.abstract x j = ∑ i with α.cell i = j, α.embedding i j * x i := by
  simp only [abstract, mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · rw [not_not.1 (mt (α.support i j) hi), zero_mul]

/-- **Lemma 6 (composition of CLCAs).** A CLCA from `ℓ` to `m` variables followed by a CLCA from
`m` to `h` variables is a CLCA from `ℓ` to `h`. Its partition is the composite partition and its
embedding is the product `V₁ V₂`, so its abstraction is `V₂ᵀ V₁ᵀ` (Equation 60). -/
def comp (α₁ : CLCA ℓ m) (α₂ : CLCA m h) : CLCA ℓ h where
  cell := α₂.cell ∘ α₁.cell
  cell_surjective := α₂.cell_surjective.comp α₁.cell_surjective
  embedding := α₁.embedding * α₂.embedding
  support i k hik := by
    rw [Matrix.mul_apply] at hik
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) hik
    have h₁ := α₁.support i j (left_ne_zero_of_mul hj)
    have h₂ := α₂.support j k (right_ne_zero_of_mul hj)
    simp [h₁, h₂]

/-- Lemma 6, Equation (60): the abstraction of the composite is the product of the abstractions. -/
theorem comp_abstract (α₁ : CLCA ℓ m) (α₂ : CLCA m h) (x : Fin ℓ → ℝ) :
    (α₁.comp α₂).abstract x = α₂.abstract (α₁.abstract x) := by
  simp [abstract, comp, transpose_mul, mulVec_mulVec]

/-- Lemma 6, Equation (60): the structure matrix of the composite is the product `B₁ B₂`. -/
theorem comp_structure (α₁ : CLCA ℓ m) (α₂ : CLCA m h) :
    (α₁.comp α₂).structureMatrix = α₁.structureMatrix * α₂.structureMatrix := by
  ext i k
  simp only [structureMatrix, comp, Function.comp_apply, Matrix.mul_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (α₁.cell i)]
  · by_cases hk : α₂.cell (α₁.cell i) = k <;> simp [hk]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Lemma 6 with the semantic embedding principle: the composite of two CLCAs that satisfy SEP
satisfies SEP. -/
theorem comp_isStiefel {α₁ : CLCA ℓ m} {α₂ : CLCA m h} (h₁ : IsStiefel α₁.embedding)
    (h₂ : IsStiefel α₂.embedding) : IsStiefel (α₁.comp α₂).embedding :=
  h₁.mul h₂

/-- The CLCA **abstracts** the low-level Gaussian mixture `χℓ` to the high-level mixture `χh`: the
high-level mixture has the same weights, and each component is the image of the low-level
component under `Vᵀ` (Section 6.1, after Equation 11). -/
def AbstractsMixture {S : ℕ} (α : CLCA ℓ h) (χℓ : GaussianMixture ℓ S)
    (χh : GaussianMixture h S) : Prop :=
  χh = χℓ.map α.embeddingᵀ

/-- Under a CLCA, the mixture covariances satisfy `Σ_h = Vᵀ Σ_ℓ V` (Equation 78), the identity
that Corollary 24 starts from. -/
theorem AbstractsMixture.covariance_eq {S : ℕ} {α : CLCA ℓ h} {χℓ : GaussianMixture ℓ S}
    {χh : GaussianMixture h S} (hα : α.AbstractsMixture χℓ χh) :
    χh.covariance = α.embeddingᵀ * χℓ.covariance * α.embedding := by
  rw [hα, GaussianMixture.covariance_map, transpose_transpose]

/-- Abstractions of mixtures compose along composite CLCAs (Lemma 6 on causal knowledge). -/
theorem AbstractsMixture.comp {S : ℕ} {α₁ : CLCA ℓ m} {α₂ : CLCA m h}
    {χℓ : GaussianMixture ℓ S} {χm : GaussianMixture m S} {χh : GaussianMixture h S}
    (h₁ : α₁.AbstractsMixture χℓ χm) (h₂ : α₂.AbstractsMixture χm χh) :
    (α₁.comp α₂).AbstractsMixture χℓ χh := by
  unfold AbstractsMixture at *
  rw [h₂, h₁, GaussianMixture.map_map]
  change _ = χℓ.map (α₁.embedding * α₂.embedding)ᵀ
  rw [transpose_mul]

end CLCA

/-! ## Lemma 22 and Corollary 24 -/

/-- **Lemma 22.** If `Σ_i = V Σ_j Vᵀ` with `V ∈ St(d_i, d_j)`, then `Σ_i` and `Σ_j` have the same
nonzero eigenvalues, with multiplicity. We state it as the identity of characteristic polynomials
`X^{d_j} χ_{Σ_i} = X^{d_i} χ_{Σ_j}`: the two polynomials differ only by a power of `X`, so their
nonzero roots agree with multiplicity. -/
theorem charpoly_conj_stiefel {di dj : ℕ} {V : Matrix (Fin di) (Fin dj) ℝ} (hV : IsStiefel V)
    (C : Matrix (Fin dj) (Fin dj) ℝ) :
    X ^ dj * (V * C * Vᵀ).charpoly = X ^ di * C.charpoly := by
  have h := charpoly_mul_comm' (V * C) Vᵀ
  simp only [Fintype.card_fin] at h
  rw [h, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- A Stiefel matrix `V ∈ St(ℓ, h)` has at least as many rows as columns: `h ≤ ℓ`. -/
theorem IsStiefel.le {ℓ h : ℕ} {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V) : h ≤ ℓ := by
  have h1 : (Vᵀ * V).rank = h := by rw [hV, rank_one, Fintype.card_fin]
  have h2 := Matrix.rank_mul_le_right Vᵀ V
  have h3 := Matrix.rank_le_card_height V
  simp only [Fintype.card_fin] at h3
  omega

/-- The eigenvalues of a symmetric matrix in decreasing order, `λ↓_0 ≥ λ↓_1 ≥ …`. -/
noncomputable def sortedEigenvalues {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHermitian) :
    Fin d → ℝ :=
  hC.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin d).symm

/-- The interlacing inequalities between the eigenvalues of `C ∈ ℝ^{ℓ×ℓ}` and `K ∈ ℝ^{h×h}`, for
`h ≤ ℓ`: in decreasing order, `λ↓_{j + ℓ - h} ≤ κ↓_j ≤ λ↓_j` for every `j < h`. In the paper's
increasing order this reads `λ_i ≤ κ_i ≤ λ_{i + ℓ - h}` (Equations 2 and 31). -/
def Interlace {ℓ h : ℕ} (hhℓ : h ≤ ℓ) {C : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {K : Matrix (Fin h) (Fin h) ℝ} (hC : C.IsHermitian) (hK : K.IsHermitian) : Prop :=
  ∀ j : Fin h, sortedEigenvalues hC ⟨j + (ℓ - h), by omega⟩ ≤ sortedEigenvalues hK j ∧
    sortedEigenvalues hK j ≤ sortedEigenvalues hC ⟨j, by omega⟩

/-- **Cauchy interlacing for a Stiefel compression, as a statement.** For `V ∈ St(ℓ, h)` and a
symmetric `C`, the eigenvalues of `Vᵀ C V` interlace those of `C`. This is the Ostrowski-type
theorem the paper cites for Equation (2). It is proved in `Interlacing.lean`
(`cauchyInterlacing`). -/
def CauchyInterlacing : Prop :=
  ∀ (ℓ h : ℕ) (V : Matrix (Fin ℓ) (Fin h) ℝ) (C : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (hV : IsStiefel V) (hC : C.IsHermitian) (hK : (Vᵀ * C * V).IsHermitian),
    Interlace hV.le hC hK

/-- **Corollary 24 (spectral interlacing for Gaussian mixtures), as a statement.** If a CLCA that
satisfies SEP abstracts the mixture `χℓ` to `χh`, the eigenvalues of the two mixture covariances
interlace. -/
def Corollary24Statement : Prop :=
  ∀ (ℓ h S : ℕ) (α : CLCA ℓ h) (χℓ : GaussianMixture ℓ S) (χh : GaussianMixture h S)
    (hV : IsStiefel α.embedding), α.AbstractsMixture χℓ χh →
    ∀ (hC : χℓ.covariance.IsHermitian) (hK : χh.covariance.IsHermitian), Interlace hV.le hC hK

/-- **Corollary 24 reduces to Cauchy interlacing.** This is the mixture step of the paper's proof
(Equation 78): once `CauchyInterlacing` holds, Corollary 24 follows. `Interlacing.lean` supplies
it (`corollary24`). -/
theorem corollary24_of_cauchyInterlacing (hI : CauchyInterlacing) : Corollary24Statement := by
  intro ℓ h S α χℓ χh hV hα hC hK
  have hcov := hα.covariance_eq
  have hK' : (α.embeddingᵀ * χℓ.covariance * α.embedding).IsHermitian := hcov ▸ hK
  have := hI ℓ h α.embedding χℓ.covariance hV hC hK'
  intro j
  have hj := this j
  have heq : sortedEigenvalues hK = sortedEigenvalues hK' := by
    unfold sortedEigenvalues
    congr 1
    revert hK
    rw [hcov]
    intro hK
    rfl
  rw [heq]
  exact hj

end AbstractionNetworks
