import LeanInterp.FunctorDebiasing.Objective

/-!
# The optimal projection (Section 4, Eq. 8; Appendix D.1, Eqs. 18 to 36)

The paper eigendecomposes the combined matrix `C = Φ Λ Φᵀ` with the eigenvalues in ascending
order (Eq. 18). It takes as `P*` the matrix whose rows are the eigenvectors of the `d_u`
smallest eigenvalues (Eq. 8), and claims that `P*` minimizes `Tr(P C Pᵀ)` under `P Pᵀ = I`
with minimum `λ₁ + ⋯ + λ_{d_u}` (Eq. 30).

This is the minimum half of Ky Fan's trace theorem. The paper's derivation (Eqs. 24 to 29)
writes `Tr(P C Pᵀ) = ∑ᵢ λᵢ wᵢ` with weights `wᵢ = ∑ⱼ q_{ji}²` and then asserts the optimum. It
uses only that each row of `Q` has norm one. The step also needs `wᵢ ≤ 1`, which comes from the
orthonormality of the rows. We prove both facts and the **bathtub lemma**: weights in `[0, 1]`
summing to `d_u` give `∑ᵢ λᵢ wᵢ ≥ λ₁ + ⋯ + λ_{d_u}` when the `λᵢ` ascend.

Mathlib has no Ky Fan theorem. Mathlib's spectral theorem gives an orthonormal eigenbasis of a
symmetric matrix; we sort it with `Tuple.sort` to get the ascending order of Eq. 18.

## Main declarations

* `SortedEigenbasis`: the decomposition of Eq. 18. `exists_sortedEigenbasis` builds one.
* `optimalProjection`: `P*` of Eq. 8. `orthonormalRows_optimalProjection`: Eqs. 34 to 36.
* `smallestSum`: the sum of the `d_u` smallest eigenvalues (Eq. 30).
* `sum_mul_le_of_weights`: the bathtub lemma.
* `smallestSum_le_trace`, `trace_optimalProjection`: Ky Fan's minimum.
* `optimalProjection_isOptimal`: `P*` solves Eq. 4.
-/

namespace LeanInterp.FunctorDebiasing

open Matrix Finset

variable {d du : ℕ}

/-! ## Sorted eigenbases -/

/-- **The eigendecomposition of Eq. 18.** An orthonormal family of `d` eigenvectors `φᵢ` of a
`d × d` matrix `C`, with eigenvalues `λᵢ` in ascending order. -/
structure SortedEigenbasis (C : Matrix (Fin d) (Fin d) ℝ) where
  /-- The eigenvector `φᵢ`. -/
  vec : Fin d → Fin d → ℝ
  /-- The eigenvalue `λᵢ`. -/
  val : Fin d → ℝ
  /-- The eigenvectors are orthonormal: `φᵢ · φⱼ` is `1` when `i = j` and `0` otherwise. -/
  orthonormal : ∀ i j, vec i ⬝ᵥ vec j = if i = j then 1 else 0
  /-- Each `φᵢ` is an eigenvector: `C φᵢ = λᵢ φᵢ`. -/
  eigen : ∀ i, C *ᵥ vec i = val i • vec i
  /-- The eigenvalues ascend: `λ₁ ≤ λ₂ ≤ ⋯` (Eq. 18). -/
  sorted : Monotone val

namespace SortedEigenbasis

variable {C : Matrix (Fin d) (Fin d) ℝ} (E : SortedEigenbasis C)

/-- The matrix `Φ` of Eq. 18, whose columns are the eigenvectors. -/
def basisMatrix : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r i ↦ E.vec i r

/-- `Φᵀ Φ = I`, from the orthonormality of the eigenvectors. -/
theorem basisMatrix_transpose_mul : E.basisMatrixᵀ * E.basisMatrix = 1 := by
  ext i j
  have h := E.orthonormal i j
  simp only [dotProduct] at h
  simp only [basisMatrix, Matrix.mul_apply, transpose_apply, of_apply, h, Matrix.one_apply]

/-- `Φ Φᵀ = I`: a square matrix with orthonormal columns also has orthonormal rows. -/
theorem basisMatrix_mul_transpose : E.basisMatrix * E.basisMatrixᵀ = 1 :=
  mul_eq_one_comm.mp E.basisMatrix_transpose_mul

/-- **Completeness.** Every vector is the sum of its components along the eigenvectors:
`x = ∑ᵢ (φᵢ · x) φᵢ` (Eqs. 39 and 42 use this expansion). -/
theorem expand (x : Fin d → ℝ) : x = ∑ i, (E.vec i ⬝ᵥ x) • E.vec i := by
  have h := congrArg (· *ᵥ x) E.basisMatrix_mul_transpose
  simp only [one_mulVec, ← mulVec_mulVec] at h
  ext r
  conv_lhs => rw [← h]
  simp only [mulVec, dotProduct, basisMatrix, transpose_apply, of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Parseval.** The squared norm of `x` is the sum of its squared components along the
eigenvectors. -/
theorem sqNorm_eq_sum (x : Fin d → ℝ) : sqNorm x = ∑ i, (E.vec i ⬝ᵥ x) ^ 2 := by
  have h : sqNorm x = (∑ i, (E.vec i ⬝ᵥ x) • E.vec i) ⬝ᵥ x := by rw [← E.expand x]; rfl
  simp only [h, sum_dotProduct, smul_dotProduct, smul_eq_mul, sq]

/-- **The quadratic form in the eigenbasis** (Eqs. 25 and 44):
`xᵀ C x = ∑ᵢ λᵢ (φᵢ · x)²`. -/
theorem quadForm_eq_sum (x : Fin d → ℝ) :
    x ⬝ᵥ (C *ᵥ x) = ∑ i, E.val i * (E.vec i ⬝ᵥ x) ^ 2 := by
  have hC : C *ᵥ x = ∑ i, (E.vec i ⬝ᵥ x) • (E.val i • E.vec i) := by
    conv_lhs => rw [E.expand x]
    simp only [mulVec_sum, mulVec_smul, E.eigen]
  rw [hC, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, dotProduct_smul, dotProduct_comm x (E.vec i), smul_eq_mul, smul_eq_mul]
  ring

/-- Each eigenvector has squared norm `1`. -/
theorem sqNorm_vec (i : Fin d) : sqNorm (E.vec i) = 1 := by
  rw [sqNorm, E.orthonormal, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

end SortedEigenbasis

/-! ## Projections with orthonormal rows -/

/-- Moving `Pᵀ` across a dot product: `y · (Pᵀ z) = (P y) · z`. -/
theorem dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℝ) (y : n → ℝ) (z : m → ℝ) : y ⬝ᵥ (Pᵀ *ᵥ z) = (P *ᵥ y) ⬝ᵥ z := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- **Pythagoras for a projection with orthonormal rows.** The squared norm of `y` splits into
the part `P y` kept by the projection and the residual `y − Pᵀ P y` (Eqs. 42 and 43 in general
form). -/
theorem sqNorm_eq_add_residual {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P)
    (y : Fin d → ℝ) : sqNorm y = sqNorm (P *ᵥ y) + sqNorm (y - Pᵀ *ᵥ (P *ᵥ y)) := by
  have hback : (P *ᵥ (Pᵀ *ᵥ (P *ᵥ y))) = P *ᵥ y := by
    rw [mulVec_mulVec, show P * Pᵀ = 1 from hP, one_mulVec]
  have h1 : y ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ y)) = sqNorm (P *ᵥ y) := dotProduct_transpose_mulVec _ _ _
  have h2 : (Pᵀ *ᵥ (P *ᵥ y)) ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ y)) = sqNorm (P *ᵥ y) := by
    rw [dotProduct_transpose_mulVec, hback]; rfl
  have h3 : (Pᵀ *ᵥ (P *ᵥ y)) ⬝ᵥ y = sqNorm (P *ᵥ y) := by rw [dotProduct_comm, h1]
  simp only [sqNorm, sub_dotProduct, dotProduct_sub, h2, h3] at *
  rw [h1]
  ring

/-- **Bessel's inequality.** A projection with orthonormal rows never lengthens a vector. -/
theorem sqNorm_mulVec_le {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P)
    (y : Fin d → ℝ) : sqNorm (P *ᵥ y) ≤ sqNorm y := by
  rw [sqNorm_eq_add_residual hP y]
  exact le_add_of_nonneg_right (sqNorm_nonneg _)

/-- The squared norm of `P y` is the sum of the squared dot products of `y` with the rows. -/
theorem sqNorm_mulVec_eq_sum {m n : Type*} [Fintype m] [Fintype n] (P : Matrix m n ℝ)
    (y : n → ℝ) : sqNorm (P *ᵥ y) = ∑ j, (y ⬝ᵥ P j) ^ 2 := by
  change ∑ j, (P *ᵥ y) j * (P *ᵥ y) j = _
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [sq, show (P *ᵥ y) j = P j ⬝ᵥ y from rfl, dotProduct_comm]

/-- Each row of a matrix with orthonormal rows has squared norm `1`. -/
theorem sqNorm_row {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P) (j : Fin du) :
    sqNorm (P j) = 1 := by
  have h := congrFun (congrFun hP j) j
  simpa [Matrix.mul_apply, dotProduct, sqNorm] using h

/-! ## The bathtub lemma -/

/-- **The bathtub lemma.** Let `s` be a set of indices whose values `λᵢ` lie at or below a
threshold `t`, and let every other value lie at or above `t`. Weights `wᵢ ∈ [0, 1]` with total
`|s|` then give `∑ᵢ λᵢ wᵢ ≥ ∑_{i ∈ s} λᵢ`. The weights cannot beat filling `s` exactly. -/
theorem sum_mul_le_of_weights {ι : Type*} [Fintype ι] (lam w : ι → ℝ)
    (s : Finset ι) (t : ℝ) (hlow : ∀ i ∈ s, lam i ≤ t) (hhigh : ∀ i ∉ s, t ≤ lam i)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hsum : ∑ i, w i = s.card) :
    ∑ i ∈ s, lam i ≤ ∑ i, lam i * w i := by
  classical
  have hind : ∑ i ∈ s, lam i = ∑ i, lam i * (if i ∈ s then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hcard : ∑ i : ι, (if i ∈ s then (1 : ℝ) else 0) = s.card := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hterm : ∀ i, 0 ≤ (lam i - t) * (w i - if i ∈ s then 1 else 0) := by
    intro i
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hlow i hi]) (by linarith [hw1 i])
    · simp only [hi, ↓reduceIte, sub_zero]
      exact mul_nonneg (by linarith [hhigh i hi]) (hw0 i)
  have hsplit : ∑ i, lam i * w i - ∑ i, lam i * (if i ∈ s then 1 else 0) =
      ∑ i, (lam i - t) * (w i - if i ∈ s then 1 else 0) +
        t * (∑ i, w i - ∑ i : ι, (if i ∈ s then (1 : ℝ) else 0)) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [hsum, hcard, sub_self, mul_zero, add_zero] at hsplit
  rw [hind]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i]

/-! ## Ky Fan's minimum and the optimal projection -/

/-- The indices `0, …, d_u − 1` of the `d_u` smallest eigenvalues. -/
def lowIndices (du d : ℕ) : Finset (Fin d) := Finset.univ.filter fun i ↦ i.val < du

/-- The first `d_u` indices of `Fin d_c` are the image of `Fin d_u`. -/
theorem lowIndices_eq_map (h : du ≤ d) :
    lowIndices du d = (Finset.univ : Finset (Fin du)).map (Fin.castLEEmb h) := by
  ext i
  simp only [lowIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castLEEmb_apply]
  exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩

/-- There are `d_u` indices of the `d_u` smallest eigenvalues. -/
theorem card_lowIndices (h : du ≤ d) : (lowIndices du d).card = du := by
  rw [lowIndices_eq_map h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A sum over the first `d_u` indices, written over `Fin d_u`. -/
theorem sum_lowIndices (h : du ≤ d) (f : Fin d → ℝ) :
    ∑ i ∈ lowIndices du d, f i = ∑ j : Fin du, f (Fin.castLE h j) := by
  rw [lowIndices_eq_map h, Finset.sum_map]
  rfl

variable {C : Matrix (Fin d) (Fin d) ℝ}

/-- **Eq. 30.** The sum `λ₁ + ⋯ + λ_{d_u}` of the `d_u` smallest eigenvalues. -/
def smallestSum (E : SortedEigenbasis C) (du : ℕ) : ℝ := ∑ i ∈ lowIndices du d, E.val i

/-- **The optimal projection `P*` of Eq. 8 (Eqs. 31 to 33).** Its rows are the eigenvectors
`φ₁, …, φ_{d_u}` of the `d_u` smallest eigenvalues. -/
def optimalProjection (E : SortedEigenbasis C) (h : du ≤ d) : Matrix (Fin du) (Fin d) ℝ :=
  fun j ↦ E.vec (Fin.castLE h j)

/-- **Eqs. 34 to 36.** `P*` has orthonormal rows. -/
theorem orthonormalRows_optimalProjection (E : SortedEigenbasis C) (h : du ≤ d) :
    OrthonormalRows (optimalProjection E h) := by
  ext j k
  have := E.orthonormal (Fin.castLE h j) (Fin.castLE h k)
  simp only [dotProduct] at this
  simp only [optimalProjection, Matrix.mul_apply, transpose_apply, this, Matrix.one_apply,
    Fin.castLE_inj]

/-- **Eq. 30.** The objective `Tr(P* C P*ᵀ)` equals the sum of the `d_u` smallest
eigenvalues. -/
theorem trace_optimalProjection (E : SortedEigenbasis C) (h : du ≤ d) :
    trace (optimalProjection E h * C * (optimalProjection E h)ᵀ) = smallestSum E du := by
  rw [trace_mul_mul_transpose, smallestSum, sum_lowIndices h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [optimalProjection, E.eigen, dotProduct_smul, E.orthonormal, ↓reduceIte,
    smul_eq_mul, mul_one]

/-- The weights `wᵢ = ∑ⱼ (pⱼ · φᵢ)²` of Eq. 25 lie in `[0, 1]` and sum to `d_u`. -/
theorem weights_spec (E : SortedEigenbasis C) {P : Matrix (Fin du) (Fin d) ℝ}
    (hP : OrthonormalRows P) :
    (∀ i, 0 ≤ sqNorm (P *ᵥ E.vec i)) ∧ (∀ i, sqNorm (P *ᵥ E.vec i) ≤ 1) ∧
      ∑ i, sqNorm (P *ᵥ E.vec i) = du := by
  refine ⟨fun i ↦ sqNorm_nonneg _, fun i ↦ E.sqNorm_vec i ▸ sqNorm_mulVec_le hP _, ?_⟩
  have hrow : ∀ j, ∑ i, (E.vec i ⬝ᵥ P j) ^ 2 = 1 := fun j ↦ by
    rw [← E.sqNorm_eq_sum, sqNorm_row hP]
  simp only [sqNorm_mulVec_eq_sum]
  rw [Finset.sum_comm]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Ky Fan's minimum (Eqs. 24 to 30, with the missing step).** Every matrix `P` with
orthonormal rows has `Tr(P C Pᵀ) ≥ λ₁ + ⋯ + λ_{d_u}`. -/
theorem smallestSum_le_trace (E : SortedEigenbasis C) (h : du ≤ d)
    {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P) :
    smallestSum E du ≤ trace (P * C * Pᵀ) := by
  obtain ⟨hw0, hw1, hsum⟩ := weights_spec E hP
  have htrace : trace (P * C * Pᵀ) = ∑ i, E.val i * sqNorm (P *ᵥ E.vec i) := by
    rw [trace_mul_mul_transpose]
    simp only [E.quadForm_eq_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sqNorm_mulVec_eq_sum, Finset.mul_sum]
  rw [htrace, smallestSum]
  by_cases hlt : du < d
  · refine sum_mul_le_of_weights _ _ _ (E.val ⟨du, hlt⟩) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      hw0 hw1 (by rw [hsum, card_lowIndices h])
    · simp only [lowIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact E.sorted (Fin.mk_le_mk.mpr hi.le)
    · simp only [lowIndices, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact E.sorted (Fin.mk_le_mk.mpr hi)
  · refine sum_mul_le_of_weights _ _ _ (∑ i, |E.val i|) (fun i _ ↦ ?_) (fun i hi ↦ ?_)
      hw0 hw1 (by rw [hsum, card_lowIndices h])
    · exact (le_abs_self _).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (E.val j)) (Finset.mem_univ i))
    · simp only [lowIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact absurd (i.isLt.trans_le (not_lt.mp hlt)) hi

/-- **Eq. 8 solves Eq. 4.** If `E` sorts the eigenvectors of `C = S_D + λ S_O`, then `P*` is an
optimal projection, and the optimal value of Eq. 4 is the sum of the `d_u` smallest
eigenvalues. -/
theorem optimalProjection_isOptimal {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] {lam : ℝ}
    {vD : ιD → Fin d → ℝ} {vO : ιO → Fin d → ℝ} (E : SortedEigenbasis (combinedScatter lam vD vO))
    (h : du ≤ d) : IsOptimalProjection lam vD vO (optimalProjection E h) := by
  refine ⟨orthonormalRows_optimalProjection E h, fun Q hQ ↦ ?_⟩
  rw [← trace_combinedScatter_eq_objective, ← trace_combinedScatter_eq_objective,
    trace_optimalProjection]
  exact smallestSum_le_trace E h hQ

/-- The optimal value of Eq. 4 is `λ₁ + ⋯ + λ_{d_u}`, whatever optimal projection is used. -/
theorem objective_of_isOptimal {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] {lam : ℝ}
    {vD : ιD → Fin d → ℝ} {vO : ιO → Fin d → ℝ} (E : SortedEigenbasis (combinedScatter lam vD vO))
    (h : du ≤ d) {P : Matrix (Fin du) (Fin d) ℝ} (hP : IsOptimalProjection lam vD vO P) :
    objective lam vD vO P = smallestSum E du := by
  refine le_antisymm ?_ ?_
  · have := hP.2 _ (orthonormalRows_optimalProjection E h)
    rwa [← trace_combinedScatter_eq_objective (P := optimalProjection E h),
      trace_optimalProjection] at this
  · rw [← trace_combinedScatter_eq_objective]
    exact smallestSum_le_trace E h hP.1

/-! ## Existence of a sorted eigenbasis -/

/-- **Eq. 18 exists.** Every real symmetric matrix has an orthonormal eigenbasis with ascending
eigenvalues. We take Mathlib's eigenbasis and sort it by its eigenvalues. -/
theorem exists_sortedEigenbasis (C : Matrix (Fin d) (Fin d) ℝ) (hC : Cᵀ = C) :
    Nonempty (SortedEigenbasis C) := by
  have hH : C.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hC]
  let σ := Tuple.sort hH.eigenvalues
  refine ⟨{ vec := fun i ↦ ⇑(hH.eigenvectorBasis (σ i))
            val := fun i ↦ hH.eigenvalues (σ i)
            orthonormal := fun i j ↦ ?_
            eigen := fun i ↦ hH.mulVec_eigenvectorBasis (σ i)
            sorted := Tuple.monotone_sort hH.eigenvalues }⟩
  have h := hH.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  have := h (σ i) (σ j)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simp only [star_trivial, σ.injective.eq_iff] at this
  rw [dotProduct_comm]
  exact this

/-- The combined matrix of Eq. 7 has a sorted eigenbasis, so `P*` of Eq. 8 exists. -/
theorem exists_sortedEigenbasis_combined {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] (lam : ℝ)
    (vD : ιD → Fin d → ℝ) (vO : ιO → Fin d → ℝ) :
    Nonempty (SortedEigenbasis (combinedScatter lam vD vO)) :=
  exists_sortedEigenbasis _ (combinedScatter_transpose lam vD vO)

/-- For `λ ≥ 0` every eigenvalue of `C = S_D + λ S_O` is nonnegative. -/
theorem SortedEigenbasis.val_nonneg_of_combined {ιD ιO : Type*} [Fintype ιD] [Fintype ιO]
    {lam : ℝ} (hlam : 0 ≤ lam) {vD : ιD → Fin d → ℝ} {vO : ιO → Fin d → ℝ}
    (E : SortedEigenbasis (combinedScatter lam vD vO)) (i : Fin d) : 0 ≤ E.val i := by
  have h := quadForm_combinedScatter_nonneg hlam vD vO (E.vec i)
  rwa [E.eigen, dotProduct_smul, E.orthonormal, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    smul_eq_mul, mul_one] at h

end LeanInterp.FunctorDebiasing
