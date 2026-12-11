import LeanInterp.SpectralIdentifiability.Basic

/-!
# Existence, uniqueness and basis-independence of the Koopman realisation

Paper: Dhor and Chen, arXiv 2608.10172, Section 5 (Lemmas 5.2 and 5.3, Theorem 5.1 (a) to (c),
Corollary 5.5 (i)).

**The idea.** Fix a control `u`. If the span of the dictionary is closed under the dynamics, each
moved observable `ψᵢ ∘ F(·, u)` is a combination of the `ψⱼ`. The coefficients form a matrix
`A_u` with `Ψ (F (x, u)) = A_u Ψ(x)` (Lemma 5.2). When the dictionary is linearly independent,
the coefficients, and so `A_u`, are unique.

A **change of basis** `Ψ' = T Ψ` with `T` invertible spans the same space. It turns `A_u` into
`T A_u T⁻¹` (Lemma 5.3). Similar matrices share their characteristic polynomial and spectrum, so
the eigenvalues do not depend on the basis (Theorem 5.1 (c), Corollary 5.5 (i)). We prove the
coordinate-free statement in full: any two linearly independent dictionaries with the same span
are related by an invertible `T`, so their realisations have the same characteristic polynomial
(`charpoly_eq_of_dictionarySpan_eq`). The spectrum is a property of the pair (dynamics, span).

## Main declarations

* `mem_dictionarySpan_iff`: the span is the set of observables `x ↦ c ⬝ᵥ Ψ(x)`.
* `RealisesAt`, `exists_unique_realisesAt`: Lemma 5.2 (pointwise Koopman matrix).
* `realisesAt_basisChange`, `isKoopmanRealisation_basisChange`: Lemma 5.3 and the
  transformation `(A, B) ↦ (T A T⁻¹, T B)` of Section 4.2.
* `dictionaryRich_basisChange`: a change of basis keeps (DR1) and (DR2).
* `charpoly_basisChange`, `spectrum_basisChange`: similarity invariance.
* `exists_basisChange_of_dictionarySpan_eq`, `charpoly_eq_of_dictionarySpan_eq`: the spectrum is
  a coordinate-free invariant of the span (Theorem 5.1 (c)).
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix

variable {X U 𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι]

/-! ## The span of a dictionary -/

/-- The combination `∑ cᵢ ψᵢ` of the coordinate observables is the observable `x ↦ c ⬝ᵥ Ψ(x)`. -/
theorem sum_smul_coordinate (Ψ : X → ι → 𝕜) (c : ι → 𝕜) :
    ∑ i, c i • coordinate Ψ i = fun x => c ⬝ᵥ Ψ x := by
  ext x
  simp [coordinate, dotProduct, Finset.sum_apply]

/-- **The span of a dictionary.** An observable lies in `H_N` exactly when it has the form
`x ↦ c ⬝ᵥ Ψ(x)` for a coefficient vector `c`. -/
theorem mem_dictionarySpan_iff {Ψ : X → ι → 𝕜} {f : X → 𝕜} :
    f ∈ dictionarySpan Ψ ↔ ∃ c : ι → 𝕜, f = fun x => c ⬝ᵥ Ψ x := by
  rw [dictionarySpan, Submodule.mem_span_range_iff_exists_fun]
  simp only [sum_smul_coordinate]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

omit [Fintype ι] in
/-- Each coordinate observable lies in the span. -/
theorem coordinate_mem_dictionarySpan (Ψ : X → ι → 𝕜) (i : ι) :
    coordinate Ψ i ∈ dictionarySpan Ψ :=
  Submodule.subset_span ⟨i, rfl⟩

/-- **Coefficients are unique under (DR1).** If two coefficient vectors give the same observable,
they are equal. -/
theorem coeff_eq_of_dotProduct_eq {Ψ : X → ι → 𝕜} (hli : LinearIndependent 𝕜 (coordinate Ψ))
    {c c' : ι → 𝕜} (h : ∀ x, c ⬝ᵥ Ψ x = c' ⬝ᵥ Ψ x) : c = c' := by
  have hzero : ∑ i, (c - c') i • coordinate Ψ i = 0 := by
    rw [sum_smul_coordinate]
    ext x
    simp [sub_dotProduct, h x]
  ext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ hzero i)

/-- **Matrices are determined by their action on the dictionary under (DR1).** -/
theorem matrix_eq_of_mulVec_eq {κ : Type*} {Ψ : X → ι → 𝕜}
    (hli : LinearIndependent 𝕜 (coordinate Ψ)) {A A' : Matrix κ ι 𝕜}
    (h : ∀ x, A *ᵥ Ψ x = A' *ᵥ Ψ x) : A = A' := by
  ext i j
  have hrow : A i = A' i := coeff_eq_of_dotProduct_eq hli fun x => congrFun (h x) i
  exact congrFun hrow j

/-! ## Lemma 5.2: the pointwise Koopman matrix -/

/-- **A pointwise Koopman matrix** (Lemma 5.2, equation (25)). At the fixed control `u`, the
matrix `A_u` moves the lifted state forward: `Ψ (F (x, u)) = A_u Ψ(x)` for every state `x`. -/
def RealisesAt (F : X → U → X) (Ψ : X → ι → 𝕜) (u : U) (A : Matrix ι ι 𝕜) : Prop :=
  ∀ x, Ψ (F x u) = A *ᵥ Ψ x

/-- **Lemma 5.2 (existence).** Under Koopman invariance every control has a pointwise Koopman
matrix. Its `i`-th row holds the coefficients of `ψᵢ ∘ F(·, u)` in the dictionary. -/
theorem exists_realisesAt {F : X → U → X} {Ψ : X → ι → 𝕜} (hinv : KoopmanInvariant F Ψ)
    (u : U) : ∃ A, RealisesAt F Ψ u A := by
  have hrow : ∀ i, ∃ c : ι → 𝕜, (fun x => Ψ (F x u) i) = fun x => c ⬝ᵥ Ψ x := fun i =>
    mem_dictionarySpan_iff.1 (hinv u _ (coordinate_mem_dictionarySpan Ψ i))
  choose c hc using hrow
  refine ⟨Matrix.of c, fun x => ?_⟩
  ext i
  exact congrFun (hc i) x

/-- **Lemma 5.2 (existence and uniqueness).** Under dictionary richness each control has exactly
one pointwise Koopman matrix. -/
theorem exists_unique_realisesAt {F : X → U → X} {Ψ : X → ι → 𝕜} (hR : DictionaryRich F Ψ)
    (u : U) : ∃! A, RealisesAt F Ψ u A := by
  obtain ⟨A, hA⟩ := exists_realisesAt hR.invariant u
  exact ⟨A, hA, fun A' hA' => matrix_eq_of_mulVec_eq hR.linearIndependent fun x =>
    ((hA' x).symm.trans (hA x))⟩

/-! ## Lemma 5.3: change of basis -/

variable [DecidableEq ι]

/-- **The dictionary in a new basis.** `Ψ' = T Ψ` for a matrix `T`. -/
def basisChange (T : Matrix ι ι 𝕜) (Ψ : X → ι → 𝕜) : X → ι → 𝕜 := fun x => T *ᵥ Ψ x

/-- **Lemma 5.3.** In the basis `Ψ' = T Ψ`, the pointwise Koopman matrix becomes `T A_u T⁻¹`. -/
theorem realisesAt_basisChange {F : X → U → X} {Ψ : X → ι → 𝕜} {u : U} {A : Matrix ι ι 𝕜}
    (h : RealisesAt F Ψ u A) {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) :
    RealisesAt F (basisChange T Ψ) u (T * A * T⁻¹) := by
  intro x
  simp only [basisChange, h x, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul T hT,
    Matrix.mul_one]

/-- **The realisation in a new basis** (Section 4.2, after Definition 4.6). If `(A, B)` realises
the dynamics on `Ψ`, then `(T A T⁻¹, T B)` realises them on `T Ψ`. -/
theorem isKoopmanRealisation_basisChange {κ : Type*} [Fintype κ] {F : X → U → X}
    {Ψ : X → ι → 𝕜} {control : U → κ → 𝕜} {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜}
    (h : IsKoopmanRealisation F Ψ control A B) {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) :
    IsKoopmanRealisation F (basisChange T Ψ) control (T * A * T⁻¹) (T * B) := by
  intro x u
  simp only [basisChange, h x u, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul T hT, Matrix.mul_one]

/-- Undoing a change of basis. -/
theorem basisChange_inv {Ψ : X → ι → 𝕜} {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) :
    basisChange T⁻¹ (basisChange T Ψ) = Ψ := by
  ext x : 1
  simp [basisChange, mulVec_mulVec, nonsing_inv_mul T hT]

omit [DecidableEq ι] in
/-- The coordinates of `T Ψ` lie in the span of `Ψ`. -/
theorem dictionarySpan_basisChange_le (Ψ : X → ι → 𝕜) (T : Matrix ι ι 𝕜) :
    dictionarySpan (basisChange T Ψ) ≤ dictionarySpan Ψ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  exact mem_dictionarySpan_iff.2 ⟨T i, by ext x; rfl⟩

/-- **A change of basis keeps the span.** -/
theorem dictionarySpan_basisChange {Ψ : X → ι → 𝕜} {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) :
    dictionarySpan (basisChange T Ψ) = dictionarySpan Ψ := by
  refine le_antisymm (dictionarySpan_basisChange_le Ψ T) ?_
  have h := dictionarySpan_basisChange_le (basisChange T Ψ) T⁻¹
  rwa [basisChange_inv hT] at h

/-- **A change of basis keeps (DR1).** If `∑ gᵢ (T Ψ)ᵢ = 0`, then `(g T) ⬝ᵥ Ψ = 0`, so `g T = 0`
by the independence of `Ψ`, and `g = 0` because `T` is invertible. -/
theorem linearIndependent_basisChange {Ψ : X → ι → 𝕜} (hli : LinearIndependent 𝕜 (coordinate Ψ))
    {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) :
    LinearIndependent 𝕜 (coordinate (basisChange T Ψ)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  rw [sum_smul_coordinate] at hg
  have hvec : g ᵥ* T = 0 := by
    refine coeff_eq_of_dotProduct_eq hli fun x => ?_
    have hx := congrFun hg x
    simp only [basisChange, dotProduct_mulVec, Pi.zero_apply] at hx
    rw [hx, zero_dotProduct]
  have hg0 : g = 0 := by
    have := congrArg (· ᵥ* T⁻¹) hvec
    simpa [vecMul_vecMul, mul_nonsing_inv T hT] using this
  rw [hg0, Pi.zero_apply]

/-- **A change of basis keeps dictionary richness** (Definition 3.2). (DR2) only depends on the
span. (DR1) survives because `T` is invertible. -/
theorem dictionaryRich_basisChange {F : X → U → X} {Ψ : X → ι → 𝕜} (hR : DictionaryRich F Ψ)
    {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) : DictionaryRich F (basisChange T Ψ) := by
  refine ⟨linearIndependent_basisChange hR.linearIndependent hT, fun u ψ hψ => ?_⟩
  rw [dictionarySpan_basisChange hT] at hψ ⊢
  exact hR.invariant u ψ hψ

/-! ## Theorem 5.1 (c) and Corollary 5.5 (i): the spectrum is coordinate-free -/

/-- **Similar matrices share their characteristic polynomial** (Corollary 5.5 (i)): the
eigenvalues with their algebraic multiplicities do not depend on the basis. -/
theorem charpoly_basisChange (A : Matrix ι ι 𝕜) {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) :
    (T * A * T⁻¹).charpoly = A.charpoly :=
  charpoly_units_conj (nonsingInvUnit T hT) A

/-- **Similar matrices share their spectrum** (Theorem 5.1 (c)). -/
theorem spectrum_basisChange (A : Matrix ι ι 𝕜) {T : Matrix ι ι 𝕜} (hT : IsUnit T.det) :
    spectrum 𝕜 (T * A * T⁻¹) = spectrum 𝕜 A :=
  spectrum.units_conjugate (u := nonsingInvUnit T hT)

/-- **Same span, related bases.** Two linearly independent dictionaries with the same span differ
by an invertible change of basis. -/
theorem exists_basisChange_of_dictionarySpan_eq {Ψ Ψ' : X → ι → 𝕜}
    (hli : LinearIndependent 𝕜 (coordinate Ψ)) (hspan : dictionarySpan Ψ = dictionarySpan Ψ') :
    ∃ T : Matrix ι ι 𝕜, IsUnit T.det ∧ Ψ' = basisChange T Ψ := by
  have hrow : ∀ i, ∃ c : ι → 𝕜, coordinate Ψ' i = fun x => c ⬝ᵥ Ψ x := fun i =>
    mem_dictionarySpan_iff.1 (hspan ▸ coordinate_mem_dictionarySpan Ψ' i)
  have hrow' : ∀ i, ∃ c : ι → 𝕜, coordinate Ψ i = fun x => c ⬝ᵥ Ψ' x := fun i =>
    mem_dictionarySpan_iff.1 (hspan.symm ▸ coordinate_mem_dictionarySpan Ψ i)
  choose c hc using hrow
  choose c' hc' using hrow'
  have hT : Ψ' = basisChange (Matrix.of c) Ψ := by
    ext x i
    exact congrFun (hc i) x
  have hS : Ψ = basisChange (Matrix.of c') Ψ' := by
    ext x i
    exact congrFun (hc' i) x
  have hST : Matrix.of c' * Matrix.of c = 1 := by
    refine matrix_eq_of_mulVec_eq hli fun x => ?_
    rw [← mulVec_mulVec, one_mulVec]
    have h1 := congrFun hS x
    have h2 := congrFun hT x
    simp only [basisChange] at h1 h2
    rw [← h2, ← h1]
  exact ⟨Matrix.of c, isUnit_det_of_left_inverse hST, hT⟩

/-- **The spectrum is a coordinate-free invariant of the span** (Theorem 5.1 (c)). Two linearly
independent dictionaries with the same span give pointwise Koopman matrices with the same
characteristic polynomial, hence the same eigenvalues with multiplicity. -/
theorem charpoly_eq_of_dictionarySpan_eq {F : X → U → X} {Ψ Ψ' : X → ι → 𝕜} {u : U}
    {A A' : Matrix ι ι 𝕜} (hli : LinearIndependent 𝕜 (coordinate Ψ))
    (hspan : dictionarySpan Ψ = dictionarySpan Ψ') (hA : RealisesAt F Ψ u A)
    (hA' : RealisesAt F Ψ' u A') : A'.charpoly = A.charpoly := by
  obtain ⟨T, hT, rfl⟩ := exists_basisChange_of_dictionarySpan_eq hli hspan
  have hli' := linearIndependent_basisChange hli hT
  have hEq : A' = T * A * T⁻¹ := matrix_eq_of_mulVec_eq hli' fun x =>
    ((hA' x).symm.trans (realisesAt_basisChange hA hT x))
  rw [hEq, charpoly_basisChange A hT]

end LeanInterp.SpectralIdentifiability
