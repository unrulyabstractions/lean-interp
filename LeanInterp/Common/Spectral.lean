import Mathlib

/-!
# Eigenvalues of symmetric operators and matrices

This file gathers general facts about the eigenvalues of a symmetric (self-adjoint) operator on a
finite-dimensional real inner product space, and of a real symmetric matrix. Nothing here depends
on a paper. Two formalizations use it: D'Acunto, Di Lorenzo and Barbarossa (Cauchy interlacing for
Corollary 24) and Rios-Sialer (the spectrum of a graph, for the spectral distance of Section 6).

**Courant–Fischer counting.** Write a vector in an orthonormal eigenvector basis of a symmetric
operator. Its quadratic form is then a weighted sum of squared coordinates, with the eigenvalues
as weights. So on the span of eigenvectors whose eigenvalues are at most `c`, the quadratic form
is at most `c` times the squared norm, and similarly from below (the Rayleigh bounds). Two
subspaces whose dimensions add up to more than the ambient dimension share a non-zero vector.
Mathlib has no Courant–Fischer theorem; these counting lemmas are what interlacing needs.

**Cauchy interlacing.** Compress a symmetric operator `T` by a map `J` that keeps norms:
`S = J* T J`. In decreasing order, the `j`-th eigenvalue of `S` lies between the `j`-th and the
`(j + n - m)`-th eigenvalue of `T`. For matrices, `J` is a matrix `V` with `Vᵀ V = 1`.

**The spectrum as a multiset.** The roots of the characteristic polynomial of a real symmetric
`n × n` matrix are its `n` eigenvalues, counted with multiplicity. A positive semidefinite gap
`A - a` or `b - A` bounds every eigenvalue.

## Main declarations

* `Submodule.exists_mem_inf_ne_zero`: dimension counting.
* `LinearMap.IsSymmetric.inner_apply_self_eq_sum`, `eigenSpan`, `inner_apply_self_le`,
  `le_inner_apply_self`: the quadratic form in the eigenbasis and the two Rayleigh bounds.
* `LinearMap.IsSymmetric.eigenvalues_le_of_compression`,
  `LinearMap.IsSymmetric.eigenvalues_le_of_compression'`: interlacing for operators.
* `Matrix.IsHermitian.eigenvalues₀_compression_le`,
  `Matrix.IsHermitian.le_eigenvalues₀_compression`: Cauchy interlacing for real matrices.
* `Matrix.IsHermitian.roots_charpoly_eq_map_eigenvalues`, `card_roots_charpoly`,
  `mem_roots_charpoly_iff`: the spectrum as a multiset with one element per row.
* `Matrix.IsHermitian.eigenvalues_le_of_posSemidef_sub`,
  `Matrix.IsHermitian.le_eigenvalues_of_posSemidef_sub`: eigenvalue bounds from definiteness.
-/

open Module InnerProductSpace

/-! ## Dimension counting and Rayleigh bounds -/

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

/-! ## Cauchy interlacing for real matrices -/

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The map of `A * B` between Euclidean spaces is the composite of the maps of `A` and `B`. -/
theorem toEuclideanLin_mul_apply' {l : Type*} (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (y : EuclideanSpace ℝ n) :
    toEuclideanLin (A * B) y = toEuclideanLin A (toEuclideanLin B y) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-- The transpose of a real matrix is the adjoint of its map between Euclidean spaces. -/
theorem inner_toEuclideanLin_transpose' (V : Matrix m n ℝ) (y : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ m) :
    ⟪y, toEuclideanLin Vᵀ x⟫_ℝ = ⟪toEuclideanLin V y, x⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

omit [DecidableEq m] in
/-- A matrix with `Vᵀ V = 1` keeps Euclidean norms. -/
theorem norm_toEuclideanLin_of_transpose_mul_self {V : Matrix m n ℝ} (hV : Vᵀ * V = 1)
    (y : EuclideanSpace ℝ n) : ‖toEuclideanLin V y‖ = ‖y‖ := by
  classical
  have hback : toEuclideanLin Vᵀ (toEuclideanLin V y) = y := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec, hV]
  have hsq : ‖toEuclideanLin V y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_transpose', hback]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The quadratic form of the compression `Vᵀ C V` at `y` is the quadratic form of `C` at `V y`. -/
theorem inner_toEuclideanLin_compression (V : Matrix m n ℝ) (C : Matrix m m ℝ)
    (y : EuclideanSpace ℝ n) :
    ⟪toEuclideanLin V y, toEuclideanLin C (toEuclideanLin V y)⟫_ℝ =
      ⟪y, toEuclideanLin (Vᵀ * C * V) y⟫_ℝ := by
  rw [toEuclideanLin_mul_apply', toEuclideanLin_mul_apply', inner_toEuclideanLin_transpose']

namespace IsHermitian

variable {V : Matrix m n ℝ} {C : Matrix m m ℝ}

/-- **Cauchy interlacing, upper half.** Let `Vᵀ V = 1` and `C` be symmetric. In decreasing order
(Mathlib's `eigenvalues₀`), the `j`-th eigenvalue of the compression `Vᵀ C V` is at most the
`j`-th eigenvalue of `C`. -/
theorem eigenvalues₀_compression_le (hV : Vᵀ * V = 1) (hC : C.IsHermitian)
    (hK : (Vᵀ * C * V).IsHermitian) (j : Fin (Fintype.card n)) (i : Fin (Fintype.card m))
    (hij : (i : ℕ) = j) : hK.eigenvalues₀ j ≤ hC.eigenvalues₀ i :=
  (isSymmetric_toEuclideanLin_iff.mpr hC).eigenvalues_le_of_compression _
    (isSymmetric_toEuclideanLin_iff.mpr hK) _ (norm_toEuclideanLin_of_transpose_mul_self hV)
    (inner_toEuclideanLin_compression V C) j i hij

/-- **Cauchy interlacing, lower half.** Under the hypotheses of `eigenvalues₀_compression_le`,
the `(j + |m| - |n|)`-th eigenvalue of `C` is at most the `j`-th eigenvalue of `Vᵀ C V`. -/
theorem le_eigenvalues₀_compression (hV : Vᵀ * V = 1) (hC : C.IsHermitian)
    (hK : (Vᵀ * C * V).IsHermitian) (j : Fin (Fintype.card n)) (i : Fin (Fintype.card m))
    (hij : (i : ℕ) = j + (Fintype.card m - Fintype.card n)) :
    hC.eigenvalues₀ i ≤ hK.eigenvalues₀ j :=
  (isSymmetric_toEuclideanLin_iff.mpr hC).eigenvalues_le_of_compression' _
    (isSymmetric_toEuclideanLin_iff.mpr hK) _ (norm_toEuclideanLin_of_transpose_mul_self hV)
    (inner_toEuclideanLin_compression V C) j i (by simpa [finrank_euclideanSpace] using hij)

end IsHermitian

/-! ## The spectrum of a real symmetric matrix as a multiset -/

namespace IsHermitian

variable {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- **The spectrum as a multiset.** The roots of the characteristic polynomial of a real
symmetric matrix are its eigenvalues, one for each row, counted with multiplicity. -/
theorem roots_charpoly_eq_map_eigenvalues :
    A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  rfl

include hA in
/-- A real symmetric `n × n` matrix has exactly `n` eigenvalues, counted with multiplicity. -/
theorem card_roots_charpoly : Multiset.card A.charpoly.roots = Fintype.card n := by
  rw [hA.roots_charpoly_eq_map_eigenvalues, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- A real number is a root of the characteristic polynomial exactly when it is one of the
eigenvalues. -/
theorem mem_roots_charpoly_iff {μ : ℝ} : μ ∈ A.charpoly.roots ↔ ∃ i, hA.eigenvalues i = μ := by
  simp [hA.roots_charpoly_eq_map_eigenvalues]

/-- **Upper bound from definiteness.** If `c - A` is positive semidefinite, every eigenvalue of `A`
is at most `c`. -/
theorem eigenvalues_le_of_posSemidef_sub {c : ℝ} (h : (c • (1 : Matrix n n ℝ) - A).PosSemidef)
    (i : n) : hA.eigenvalues i ≤ c := by
  set v := hA.eigenvectorBasis i
  have hunit : (star ⇑v ⬝ᵥ ⇑v : ℝ) = 1 := by
    have h1 := (hA.eigenvectorBasis.orthonormal.1 i)
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
      h1, one_pow]
  have hgap := h.dotProduct_mulVec_nonneg (⇑v)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hunit,
    hA.mulVec_eigenvectorBasis, dotProduct_smul, hunit] at hgap
  simpa using hgap

/-- **Lower bound from definiteness.** If `A - c` is positive semidefinite, every eigenvalue of `A`
is at least `c`. -/
theorem le_eigenvalues_of_posSemidef_sub {c : ℝ} (h : (A - c • (1 : Matrix n n ℝ)).PosSemidef)
    (i : n) : c ≤ hA.eigenvalues i := by
  set v := hA.eigenvectorBasis i
  have hunit : (star ⇑v ⬝ᵥ ⇑v : ℝ) = 1 := by
    have h1 := (hA.eigenvectorBasis.orthonormal.1 i)
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
      h1, one_pow]
  have hgap := h.dotProduct_mulVec_nonneg (⇑v)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hunit,
    hA.mulVec_eigenvectorBasis, dotProduct_smul, hunit] at hgap
  simpa using hgap

end IsHermitian

end Matrix
