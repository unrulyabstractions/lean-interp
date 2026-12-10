import LeanInterp.AbstractionNetworks.CLCA

/-!
# Cauchy interlacing for Stiefel compressions, and Corollary 24

D'Acunto, Di Lorenzo and Barbarossa, Section 6.5, Equations (2) and (31), Corollary 24.

Compress a symmetric matrix `C ∈ ℝ^{ℓ×ℓ}` by a Stiefel matrix `V ∈ St(ℓ, h)`: `K = Vᵀ C V`. The
eigenvalues of `K` then **interlace** those of `C`. In decreasing order,
`λ↓_{j + ℓ - h} ≤ κ↓_j ≤ λ↓_j`. The paper cites this Ostrowski-type fact for Equation (2) and uses
it for Corollary 24 on mixture covariances.

The proof is the classical Courant–Fischer counting argument. Write a vector in the orthonormal
eigenvector basis of a symmetric operator. Its quadratic form is then a weighted sum of squared
coordinates, with the eigenvalues as weights. So on the span of eigenvectors whose eigenvalues are
at most `c`, the quadratic form is at most `c` times the squared norm, and similarly from below.
Two subspaces whose dimensions add up to more than the ambient dimension share a non-zero vector.
For `κ↓_j ≤ λ↓_j` we embed the span of the top `j + 1` eigenvectors of `K` and meet it with the
span of the eigenvectors of `C` from index `j` on. The embedding keeps norms and quadratic forms,
so the two bounds meet in one vector and compare the eigenvalues. The other inequality is the same
argument with the roles of top and bottom exchanged.

Mathlib has no Courant–Fischer theorem. The first section is stated for symmetric operators on
any finite-dimensional real inner product space and does not depend on the paper.

## Main declarations

* `LinearMap.IsSymmetric.inner_apply_self_eq_sum`: the quadratic form in the eigenvector basis.
* `LinearMap.IsSymmetric.eigenSpan`, `finrank_eigenSpan`: the span of chosen eigenvectors.
* `LinearMap.IsSymmetric.inner_apply_self_le`, `le_inner_apply_self`: the two Rayleigh bounds.
* `Submodule.exists_mem_inf_ne_zero`: dimension counting.
* `LinearMap.IsSymmetric.eigenvalues_le_of_compression`,
  `LinearMap.IsSymmetric.eigenvalues_le_of_compression'`: interlacing for any compression by an
  isometry.
* `AbstractionNetworks.cauchyInterlacing`: the statement `CauchyInterlacing` of `CLCA.lean`.
* `AbstractionNetworks.corollary24`: Corollary 24 (`Corollary24Statement`).
-/

open Module InnerProductSpace

/-! ## Dimension counting and Rayleigh bounds, in general -/

/-- **Dimension counting.** Two subspaces of a finite-dimensional space whose dimensions add up to
more than the dimension of the space share a non-zero vector. -/
theorem Submodule.exists_mem_inf_ne_zero {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A B : Submodule K V)
    (h : finrank K V < finrank K A + finrank K B) : ∃ x ∈ A, x ∈ B ∧ x ≠ 0 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup := Submodule.finrank_le (A ⊔ B)
  have hpos : finrank K ↥(A ⊓ B) ≠ 0 := by omega
  have hne : A ⊓ B ≠ ⊥ := fun hbot ↦ hpos (by rw [hbot, finrank_bot])
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, (Submodule.mem_inf.1 hx).1, (Submodule.mem_inf.1 hx).2, hx0⟩

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

/-- The coordinate of `T x` along the `i`-th eigenvector is the eigenvalue times the coordinate
of `x`. -/
theorem inner_eigenvectorBasis_apply (i : Fin n) (x : E) :
    ⟪hT.eigenvectorBasis hn i, T x⟫_ℝ =
      hT.eigenvalues hn i * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ := by
  rw [← hT (hT.eigenvectorBasis hn i) x, hT.apply_eigenvectorBasis hn i]
  exact real_inner_smul_left _ _ _

/-- **The quadratic form in the eigenvector basis:** `⟪x, T x⟫ = Σ λ_i ⟪b_i, x⟫²`. -/
theorem inner_apply_self_eq_sum (x : E) :
    ⟪x, T x⟫_ℝ = ∑ i, hT.eigenvalues hn i * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner x (T x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT.inner_eigenvectorBasis_apply hn i x, real_inner_comm x]
  ring

/-- The squared norm in the eigenvector basis: `‖x‖² = Σ ⟪b_i, x⟫²`. -/
theorem norm_sq_eq_sum (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (hT.eigenvectorBasis hn).sum_inner_mul_inner x x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm x]
  ring

/-- The **span of the eigenvectors** whose index lies in the finite set `s`. -/
noncomputable def eigenSpan (s : Finset (Fin n)) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun k : s ↦ hT.eigenvectorBasis hn k)

/-- The span of `|s|` orthonormal eigenvectors has dimension `|s|`. -/
theorem finrank_eigenSpan (s : Finset (Fin n)) : finrank ℝ (hT.eigenSpan hn s) = s.card := by
  have hli : LinearIndependent ℝ fun k : s ↦ hT.eigenvectorBasis hn k :=
    (hT.eigenvectorBasis hn).orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [eigenSpan, finrank_span_eq_card hli, Fintype.card_coe]

/-- A vector in the span of the eigenvectors indexed by `s` has no coordinate outside `s`. -/
theorem inner_eq_zero_of_mem_eigenSpan {s : Finset (Fin n)} {x : E}
    (hx : x ∈ hT.eigenSpan hn s) {i : Fin n} (hi : i ∉ s) :
    ⟪hT.eigenvectorBasis hn i, x⟫_ℝ = 0 := by
  have hle : hT.eigenSpan hn s ≤ LinearMap.ker (innerₛₗ ℝ (hT.eigenvectorBasis hn i)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have hik : i ≠ k := fun h ↦ hi (h ▸ k.property)
    simpa using (hT.eigenvectorBasis hn).orthonormal.inner_eq_zero hik
  simpa using hle hx

/-- **Rayleigh bound from above.** On the span of eigenvectors whose eigenvalues are at most `c`,
the quadratic form is at most `c ‖x‖²`. -/
theorem inner_apply_self_le {s : Finset (Fin n)} {c : ℝ} (hc : ∀ i ∈ s, hT.eigenvalues hn i ≤ c)
    {x : E} (hx : x ∈ hT.eigenSpan hn s) : ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
  rw [hT.inner_apply_self_eq_sum hn, hT.norm_sq_eq_sum hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
  · simp [hT.inner_eq_zero_of_mem_eigenSpan hn hx hi]

/-- **Rayleigh bound from below.** On the span of eigenvectors whose eigenvalues are at least `c`,
the quadratic form is at least `c ‖x‖²`. -/
theorem le_inner_apply_self {s : Finset (Fin n)} {c : ℝ} (hc : ∀ i ∈ s, c ≤ hT.eigenvalues hn i)
    {x : E} (hx : x ∈ hT.eigenSpan hn s) : c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ := by
  rw [hT.inner_apply_self_eq_sum hn, hT.norm_sq_eq_sum hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
  · simp [hT.inner_eq_zero_of_mem_eigenSpan hn hx hi]

/-! ## Compression by an isometry -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : F →ₗ[ℝ] F} (hS : S.IsSymmetric) {m : ℕ} (hm : finrank ℝ F = m)
  {J : F →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A linear map that keeps norms is injective. -/
theorem injective_of_norm_eq (hJ : ∀ y, ‖J y‖ = ‖y‖) : Function.Injective J := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h := hJ y
  rw [hy, norm_zero] at h
  exact norm_eq_zero.1 h.symm

include hT hS in
/-- **The common vector of the counting argument.** Let `J` keep norms. If `|s| + |t| > n`, some
non-zero `y` lies in the eigen-span of `S` indexed by `s` while `J y` lies in the eigen-span of
`T` indexed by `t`. -/
theorem exists_common_vector (hJ : ∀ y, ‖J y‖ = ‖y‖) (s : Finset (Fin m)) (t : Finset (Fin n))
    (hst : n < s.card + t.card) :
    ∃ y, y ∈ hS.eigenSpan hm s ∧ J y ∈ hT.eigenSpan hn t ∧ y ≠ 0 := by
  have hJinj := injective_of_norm_eq hJ
  have hmap : finrank ℝ ((hS.eigenSpan hm s).map J) = s.card := by
    rw [← (Submodule.equivMapOfInjective J hJinj _).finrank_eq, hS.finrank_eigenSpan hm]
  obtain ⟨x, hxA, hxB, hx0⟩ := Submodule.exists_mem_inf_ne_zero ((hS.eigenSpan hm s).map J)
    (hT.eigenSpan hn t) (by rw [hmap, hT.finrank_eigenSpan hn, hn]; exact hst)
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hxA
  exact ⟨y, hy, hxB, fun h ↦ hx0 (by rw [h, map_zero])⟩

include hT hS in
/-- **Upper interlacing for a compression.** Let `J : F → E` keep norms and quadratic forms,
`⟪J y, T (J y)⟫ = ⟪y, S y⟫`. Then, in decreasing order, the `j`-th eigenvalue of `S` is at most
the `j`-th eigenvalue of `T`. -/
theorem eigenvalues_le_of_compression (hJ : ∀ y, ‖J y‖ = ‖y‖)
    (hQ : ∀ y, ⟪J y, T (J y)⟫_ℝ = ⟪y, S y⟫_ℝ) (j : Fin m) (i : Fin n) (hij : (i : ℕ) = j) :
    hS.eigenvalues hm j ≤ hT.eigenvalues hn i := by
  have hcount : n < (Finset.Iic j).card + (Finset.Ici i).card := by
    rw [Fin.card_Iic, Fin.card_Ici]
    omega
  obtain ⟨y, hyS, hyT, hy0⟩ := exists_common_vector hT hn hS hm hJ _ _ hcount
  have hlow : hS.eigenvalues hm j * ‖y‖ ^ 2 ≤ ⟪y, S y⟫_ℝ :=
    hS.le_inner_apply_self hm (fun k hk ↦ hS.eigenvalues_antitone hm (Finset.mem_Iic.1 hk)) hyS
  have hhigh : ⟪J y, T (J y)⟫_ℝ ≤ hT.eigenvalues hn i * ‖J y‖ ^ 2 :=
    hT.inner_apply_self_le hn (fun k hk ↦ hT.eigenvalues_antitone hn (Finset.mem_Ici.1 hk)) hyT
  rw [hQ, hJ] at hhigh
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (hlow.trans hhigh) hpos

include hT hS in
/-- **Lower interlacing for a compression.** Under the hypotheses of
`eigenvalues_le_of_compression`, in decreasing order, the `(j + n - m)`-th eigenvalue of `T` is at
most the `j`-th eigenvalue of `S`. -/
theorem eigenvalues_le_of_compression' (hJ : ∀ y, ‖J y‖ = ‖y‖)
    (hQ : ∀ y, ⟪J y, T (J y)⟫_ℝ = ⟪y, S y⟫_ℝ) (j : Fin m) (i : Fin n)
    (hij : (i : ℕ) = j + (n - m)) : hT.eigenvalues hn i ≤ hS.eigenvalues hm j := by
  have hmn : m ≤ n := by
    rw [← hm, ← hn]
    exact LinearMap.finrank_le_finrank_of_injective (injective_of_norm_eq hJ)
  have hcount : n < (Finset.Ici j).card + (Finset.Iic i).card := by
    rw [Fin.card_Ici, Fin.card_Iic]
    omega
  obtain ⟨y, hyS, hyT, hy0⟩ := exists_common_vector hT hn hS hm hJ _ _ hcount
  have hhigh : ⟪y, S y⟫_ℝ ≤ hS.eigenvalues hm j * ‖y‖ ^ 2 :=
    hS.inner_apply_self_le hm (fun k hk ↦ hS.eigenvalues_antitone hm (Finset.mem_Ici.1 hk)) hyS
  have hlow : hT.eigenvalues hn i * ‖J y‖ ^ 2 ≤ ⟪J y, T (J y)⟫_ℝ :=
    hT.le_inner_apply_self hn (fun k hk ↦ hT.eigenvalues_antitone hn (Finset.mem_Iic.1 hk)) hyT
  rw [hQ, hJ] at hlow
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (hlow.trans hhigh) hpos

end LinearMap.IsSymmetric

/-! ## Stiefel compressions of matrices -/

namespace AbstractionNetworks

open Matrix

variable {ℓ h : ℕ}

/-- The transpose of a real matrix is the adjoint of its map between Euclidean spaces:
`⟪y, Vᵀ x⟫ = ⟪V y, x⟫`. -/
theorem inner_toEuclideanLin_transpose (V : Matrix (Fin ℓ) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪y, toEuclideanLin Vᵀ x⟫_ℝ = ⟪toEuclideanLin V y, x⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-- The map of a product of matrices is the composite of their maps. -/
theorem toEuclideanLin_mul_apply {k : ℕ} (A : Matrix (Fin ℓ) (Fin h) ℝ)
    (B : Matrix (Fin h) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    toEuclideanLin (A * B) y = toEuclideanLin A (toEuclideanLin B y) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-- **A Stiefel embedding keeps lengths:** `‖V y‖ = ‖y‖` when `Vᵀ V = I`. -/
theorem IsStiefel.norm_toEuclideanLin {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V)
    (y : EuclideanSpace ℝ (Fin h)) : ‖toEuclideanLin V y‖ = ‖y‖ := by
  have hsq : ‖toEuclideanLin V y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_transpose, ← toEuclideanLin_mul_apply, hV]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The quadratic form of the compression `Vᵀ C V` at `y` is the quadratic form of `C` at `V y`. -/
theorem inner_compression (V : Matrix (Fin ℓ) (Fin h) ℝ) (C : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (y : EuclideanSpace ℝ (Fin h)) :
    ⟪toEuclideanLin V y, toEuclideanLin C (toEuclideanLin V y)⟫_ℝ =
      ⟪y, toEuclideanLin (Vᵀ * C * V) y⟫_ℝ := by
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, inner_toEuclideanLin_transpose]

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
  have hTC := isSymmetric_toEuclideanLin_iff.mpr hC
  have hTK := isSymmetric_toEuclideanLin_iff.mpr hK
  have hJ := hV.norm_toEuclideanLin
  have hQ := inner_compression V C
  simp only [sortedEigenvalues_apply]
  refine ⟨?_, ?_⟩
  · refine hTC.eigenvalues_le_of_compression' _ hTK _ hJ hQ _ _ ?_
    simp only [Fin.val_cast, Fintype.card_fin]
  · refine hTC.eigenvalues_le_of_compression _ hTK _ hJ hQ _ _ ?_
    simp only [Fin.val_cast]

/-- **Corollary 24 (spectral interlacing for Gaussian mixtures).** If a CLCA that satisfies SEP
abstracts the mixture `χℓ` to `χh`, the eigenvalues of the two mixture covariances interlace
(Equation 31). The mixture step is `corollary24_of_cauchyInterlacing`; the interlacing is
`cauchyInterlacing`. -/
theorem corollary24 : Corollary24Statement :=
  corollary24_of_cauchyInterlacing cauchyInterlacing

end AbstractionNetworks
