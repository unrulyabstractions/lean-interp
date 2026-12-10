import LeanInterp.CompositionalAbstraction.Quantum.QC

/-!
# `QC` is a symmetric monoidal category (Lorenz and Tull, Example 57)

Example 57 puts systems side by side: `(H, X) ⊗ (K, Y) = (H ⊗ K, X × Y)`, and processes side by
side: `(f ⊗ g)(y, z | x, w) = f(y | x) ⊗ g(z | w)`. The unit is `I = (ℂ, {⋆})`.

**Plain intuition.** Running `f` next to `g` means running both independently. On the quantum
side this is the Kronecker product of matrices. On the classical side the two outcomes are
independent, so their probabilities multiply.

## The encoding

* `tensorObj A B` pairs the basis labels and pairs the classical values. The Hilbert space
  `ℂ^(A.quantum × B.quantum)` is the tensor product `ℂ^A.quantum ⊗ ℂ^B.quantum`.
* `tensorMat M N` is the Kronecker product of the two matrices, with the indices reshuffled
  (`tensorIndexEquiv`). Its blocks are the tensor products of the blocks (`block_tensorMat`).
* The associator, unitors and braiding only rename basis labels and classical values. We build
  all of them from one construction, `relabel`: apply a function to the classical value and a
  bijection to the basis labels. Every coherence law then reduces to an equation between such
  renamings, which holds by computation.

## Main declarations

* `QC.tensorHom`, `QC.relabel`, `QC.relabelIso`.
* `instance : MonoidalCategory QC` and `instance : SymmetricCategory QC`.
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker

namespace QC

/-! ## Systems and processes side by side -/

/-- Two systems side by side: pair the basis labels and pair the classical values. -/
abbrev tensorObj (A B : QC) : QC := ⟨A.quantum × B.quantum, A.classical × B.classical⟩

/-- The coefficient index of `A ⊗ B` is a pair of coefficient indices of `A` and of `B`, after
regrouping the components. -/
def tensorIndexEquiv (A B : QC) : (tensorObj A B).Index ≃ A.Index × B.Index where
  toFun p := ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2.1, q.2.2.1), (q.1.2.2, q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {A B A' B' : QC}

/-- The matrix of two processes side by side: the Kronecker product, reindexed. -/
def tensorMat (M : Matrix B.Index A.Index ℂ) (N : Matrix B'.Index A'.Index ℂ) :
    Matrix (tensorObj B B').Index (tensorObj A A').Index ℂ :=
  (M ⊗ₖ N).submatrix (tensorIndexEquiv B B') (tensorIndexEquiv A A')

/-- The entries of `tensorMat M N` are products of entries of `M` and of `N`. -/
@[simp] theorem tensorMat_apply (M : Matrix B.Index A.Index ℂ) (N : Matrix B'.Index A'.Index ℂ)
    (y : B.classical) (y' : B'.classical) (k l : B.quantum) (k' l' : B'.quantum)
    (x : A.classical) (x' : A'.classical) (i j : A.quantum) (i' j' : A'.quantum) :
    tensorMat M N ((y, y'), (k, k'), (l, l')) ((x, x'), (i, i'), (j, j')) =
      M (y, k, l) (x, i, j) * N (y', k', l') (x', i', j') := rfl

/-- **The tensor formula of Example 57.** The block of `f ⊗ g` at inputs `(x, x')` and outputs
`(y, y')` is `f(y | x) ⊗ g(y' | x')`. -/
theorem block_tensorMat (M : Matrix B.Index A.Index ℂ) (N : Matrix B'.Index A'.Index ℂ)
    (x : A.classical) (x' : A'.classical) (y : B.classical) (y' : B'.classical) :
    block (tensorMat M N) (x, x') (y, y') = (block M x y).tensor (block N x' y') := rfl

/-- Trace preservation in coordinates: summing the diagonal output coefficients over every
output gives `1` on diagonal inputs and `0` elsewhere. -/
theorem tracePreserving_iff_sum {A B : QC} (M : Matrix B.Index A.Index ℂ) :
    traceRow B * M = traceRow A ↔
      ∀ x i j, ∑ y, ∑ k, M (y, k, k) (x, i, j) = if i = j then 1 else 0 := by
  constructor
  · intro h x i j
    rw [← traceRow_mul_apply M ((), (), ()), h]
    rfl
  · intro h
    ext u ⟨x, i, j⟩
    rw [traceRow_mul_apply, h]
    rfl

/-- Side by side, two trace-preserving matrices give a trace-preserving matrix. -/
theorem tracePreserving_tensorMat {M : Matrix B.Index A.Index ℂ} {N : Matrix B'.Index A'.Index ℂ}
    (hM : traceRow B * M = traceRow A) (hN : traceRow B' * N = traceRow A') :
    traceRow (tensorObj B B') * tensorMat M N = traceRow (tensorObj A A') := by
  rw [tracePreserving_iff_sum] at hM hN ⊢
  rintro ⟨x, x'⟩ ⟨i, i'⟩ ⟨j, j'⟩
  have hsplit : ∑ y : B.classical × B'.classical, ∑ k : B.quantum × B'.quantum,
      tensorMat M N (y, k, k) ((x, x'), (i, i'), (j, j')) =
      (∑ y, ∑ k, M (y, k, k) (x, i, j)) * ∑ y', ∑ k', N (y', k', k') (x', i', j') := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
    rfl
  refine hsplit.trans ?_
  rw [hM, hN, ite_zero_mul_ite_zero, one_mul]
  exact if_congr Prod.mk_inj.symm rfl rfl

/-- **Processes side by side** (Example 57): `(f ⊗ g)(y, y' | x, x') = f(y | x) ⊗ g(y' | x')`. -/
def tensorHom (f : A ⟶ B) (g : A' ⟶ B') : tensorObj A A' ⟶ tensorObj B B' where
  mat := tensorMat f.mat g.mat
  isKraus := by
    rintro ⟨x, x'⟩ ⟨y, y'⟩
    rw [block_tensorMat]
    exact (f.isKraus x y).tensor (g.isKraus x' y')
  tracePreserving := tracePreserving_tensorMat f.tracePreserving g.tracePreserving

/-- The matrix of `f ⊗ g` is the reindexed Kronecker product. -/
@[simp] theorem tensorHom_mat (f : A ⟶ B) (g : A' ⟶ B') :
    (tensorHom f g).mat = tensorMat f.mat g.mat := rfl

/-- Identities side by side give the identity. -/
theorem tensorHom_id_id (A A' : QC) : tensorHom (𝟙 A) (𝟙 A') = 𝟙 (tensorObj A A') := by
  ext1
  simp only [tensorHom_mat, id_mat, tensorMat, one_kronecker_one, submatrix_one_equiv]

/-- Side by side composition: `(f ⊗ g) ≫ (f' ⊗ g') = (f ≫ f') ⊗ (g ≫ g')`. This is the
mixed-product property of the Kronecker product. -/
theorem tensorHom_comp_tensorHom {A'' B'' : QC} (f : A ⟶ B) (g : A' ⟶ B') (f' : B ⟶ A'')
    (g' : B' ⟶ B'') : tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') := by
  ext1
  simp only [comp_mat, tensorHom_mat, tensorMat, submatrix_mul_equiv, mul_kronecker_mul]

/-! ## Renaming processes -/

/-- The matrix of a renaming: input coefficient `(x, i, j)` goes to output coefficient
`(g x, e i, e j)` with weight `1`. -/
def relabelMat (g : A.classical → B.classical) (e : A.quantum ≃ B.quantum) :
    Matrix B.Index A.Index ℂ :=
  fun b a ↦ if b = (g a.1, e a.2.1, e a.2.2) then 1 else 0

/-- The basis renaming `|i⟩ ↦ |e i⟩` as a matrix. -/
def permMatrix (e : A.quantum ≃ B.quantum) : Matrix B.quantum A.quantum ℂ :=
  fun k i ↦ if k = e i then 1 else 0

/-- The blocks of a renaming: the basis renaming when `g x = y`, and zero otherwise. -/
theorem block_relabelMat (g : A.classical → B.classical) (e : A.quantum ≃ B.quantum)
    (x : A.classical) (y : B.classical) :
    block (relabelMat g e) x y = if y = g x then Superop.kraus (permMatrix e) else 0 := by
  ext ⟨k, l⟩ ⟨i, j⟩
  by_cases hy : y = g x
  · simp only [block, relabelMat, hy, Superop.kraus_apply_entry, permMatrix, Prod.mk.injEq,
      true_and, ite_true, ite_and]
    split_ifs <;> simp
  · simp [block, relabelMat, hy]

/-- A **renaming process**: apply the function `g` to the classical value and the bijection `e`
to the basis labels. Associators, unitors, braidings and classical copying are renamings. -/
def relabel (g : A.classical → B.classical) (e : A.quantum ≃ B.quantum) : A ⟶ B where
  mat := relabelMat g e
  isKraus x y := by
    rw [block_relabelMat]
    split_ifs
    · exact Superop.isKraus_kraus _
    · exact Superop.isKraus_zero
  tracePreserving := by
    rw [tracePreserving_iff_sum]
    intro x i j
    simp [relabelMat, Prod.ext_iff, ite_and, Finset.sum_ite_eq', e.injective.eq_iff]

/-- The matrix of a renaming. -/
@[simp] theorem relabel_mat (g : A.classical → B.classical) (e : A.quantum ≃ B.quantum) :
    (relabel g e).mat = relabelMat g e := rfl

/-- Renaming by the identity is the identity process. -/
theorem relabel_id (A : QC) : relabel (id : A.classical → A.classical) (Equiv.refl _) = 𝟙 A := by
  ext1
  ext b a
  simp [relabelMat, Matrix.one_apply]

/-- Two renamings in a row are one renaming by the composites. -/
theorem relabel_comp {C : QC} (g : A.classical → B.classical) (e : A.quantum ≃ B.quantum)
    (g' : B.classical → C.classical) (e' : B.quantum ≃ C.quantum) :
    relabel g e ≫ relabel g' e' = relabel (g' ∘ g) (e.trans e') := by
  ext1
  ext c a
  simp only [relabel_mat, comp_mat, relabelMat, Matrix.mul_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (g a.1, e a.2.1, e a.2.2)]
  · simp only [ite_true]
    exact if_congr Iff.rfl rfl rfl
  · intro b _ hb
    simp [hb]
  · simp

/-- Renamings side by side are one renaming of the pairs. -/
theorem tensorHom_relabel (g : A.classical → B.classical) (e : A.quantum ≃ B.quantum)
    (g' : A'.classical → B'.classical) (e' : A'.quantum ≃ B'.quantum) :
    tensorHom (relabel g e) (relabel g' e') =
      relabel (B := tensorObj B B') (Prod.map g g') (e.prodCongr e') := by
  ext1
  ext ⟨⟨y, y'⟩, ⟨k, k'⟩, ⟨l, l'⟩⟩ ⟨⟨x, x'⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩
  change relabelMat g e (y, k, l) (x, i, j) * relabelMat g' e' (y', k', l') (x', i', j') =
    relabelMat (A := tensorObj A A') (B := tensorObj B B') (Prod.map g g') (e.prodCongr e') _ _
  simp only [relabelMat, ite_zero_mul_ite_zero, one_mul]
  have hcond : ((y, k, l) = (g x, e i, e j) ∧ (y', k', l') = (g' x', e' i', e' j')) ↔
      ((y, y'), (k, k'), (l, l')) = ((g x, g' x'), (e i, e' i'), (e j, e' j')) := by
    simp only [Prod.mk.injEq]
    tauto
  exact if_congr hcond rfl rfl

/-- The identity is a renaming, so identities next to renamings are renamings. -/
theorem id_eq_relabel (A : QC) : 𝟙 A = relabel (id : A.classical → A.classical) (Equiv.refl _) :=
  (relabel_id A).symm

/-- A renaming by bijections, as an isomorphism. -/
def relabelIso (g : A.classical ≃ B.classical) (e : A.quantum ≃ B.quantum) : A ≅ B where
  hom := relabel g e
  inv := relabel g.symm e.symm
  hom_inv_id := by
    rw [relabel_comp, ← relabel_id]
    congr 1
    · exact funext g.symm_apply_apply
    · exact e.self_trans_symm
  inv_hom_id := by
    rw [relabel_comp, ← relabel_id]
    congr 1
    · exact funext g.apply_symm_apply
    · exact e.symm_trans_self

/-- The forward map of a renaming isomorphism is the renaming. -/
@[simp] theorem relabelIso_hom (g : A.classical ≃ B.classical) (e : A.quantum ≃ B.quantum) :
    (relabelIso g e).hom = relabel g e := rfl

/-- The backward map of a renaming isomorphism is the inverse renaming. -/
@[simp] theorem relabelIso_inv (g : A.classical ≃ B.classical) (e : A.quantum ≃ B.quantum) :
    (relabelIso g e).inv = relabel g.symm e.symm := rfl

/-- Multiplying by a renaming by bijections on the left reindexes the rows. -/
theorem relabelMat_mul {Z : Type} (g : A.classical ≃ B.classical) (e : A.quantum ≃ B.quantum)
    (M : Matrix A.Index Z ℂ) :
    relabelMat g e * M = M.submatrix (g.prodCongr (e.prodCongr e)).symm id := by
  ext ⟨y, k, l⟩ z
  simp only [Matrix.mul_apply, relabelMat, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and]
  simp [← g.symm_apply_eq, ← e.symm_apply_eq, eq_comm]

/-- Multiplying by a renaming by bijections on the right reindexes the columns. -/
theorem mul_relabelMat {Z : Type} (g : A.classical ≃ B.classical)
    (e : A.quantum ≃ B.quantum) (M : Matrix Z B.Index ℂ) :
    M * relabelMat g e = M.submatrix id (g.prodCongr (e.prodCongr e)) := by
  ext z ⟨x, i, j⟩
  simp only [Matrix.mul_apply, relabelMat, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and]
  simp [Finset.sum_ite_eq']

/-! ## The monoidal structure -/

/-- The associator `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)`: regroup the pairs. -/
def associator (A B C : QC) : tensorObj (tensorObj A B) C ≅ tensorObj A (tensorObj B C) :=
  relabelIso (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- The left unitor `I ⊗ A ≅ A`: drop the trivial component. -/
def leftUnitor (A : QC) : tensorObj unit A ≅ A :=
  relabelIso (Equiv.punitProd _) (Equiv.punitProd _)

/-- The right unitor `A ⊗ I ≅ A`: drop the trivial component. -/
def rightUnitor (A : QC) : tensorObj A unit ≅ A :=
  relabelIso (Equiv.prodPUnit _) (Equiv.prodPUnit _)

/-- The data of the monoidal structure of Example 57. Whiskering is tensoring with an identity. -/
instance : MonoidalCategoryStruct QC where
  tensorObj := tensorObj
  whiskerLeft A _ _ f := tensorHom (𝟙 A) f
  whiskerRight f B := tensorHom f (𝟙 B)
  tensorHom := tensorHom
  tensorUnit := unit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The tensor product of morphisms is `QC.tensorHom`. -/
@[simp] theorem tensorHom_def' {A B A' B' : QC} (f : A ⟶ B) (g : A' ⟶ B') :
    f ⊗ₘ g = tensorHom f g := rfl

/-- Naturality of the associator: regrouping commutes with running three processes side by
side. Both sides multiply the same three entries. -/
theorem associator_naturality {A₁ A₂ A₃ B₁ B₂ B₃ : QC} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (f₃ : A₃ ⟶ B₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator B₁ B₂ B₃).hom =
      (associator A₁ A₂ A₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  ext1
  simp only [comp_mat, associator, relabelIso_hom, relabel_mat, tensorHom_mat]
  rw [relabelMat_mul (A := tensorObj (tensorObj B₁ B₂) B₃) (B := tensorObj B₁ (tensorObj B₂ B₃)),
    mul_relabelMat (A := tensorObj (tensorObj A₁ A₂) A₃) (B := tensorObj A₁ (tensorObj A₂ A₃))]
  ext ⟨⟨y₁, y₂, y₃⟩, ⟨k₁, k₂, k₃⟩, ⟨l₁, l₂, l₃⟩⟩
    ⟨⟨⟨x₁, x₂⟩, x₃⟩, ⟨⟨i₁, i₂⟩, i₃⟩, ⟨⟨j₁, j₂⟩, j₃⟩⟩
  exact mul_assoc _ _ _

/-- Naturality of the left unitor. -/
theorem leftUnitor_naturality {A B : QC} (f : A ⟶ B) :
    tensorHom (𝟙 unit) f ≫ (leftUnitor B).hom = (leftUnitor A).hom ≫ f := by
  ext1
  simp only [comp_mat, leftUnitor, relabelIso_hom, relabel_mat, tensorHom_mat, id_mat]
  rw [relabelMat_mul (A := tensorObj unit B) (B := B),
    mul_relabelMat (A := tensorObj unit A) (B := A)]
  ext ⟨y, k, l⟩ ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, i⟩, ⟨⟨⟩, j⟩⟩
  change (1 : Matrix unit.Index unit.Index ℂ) ((), (), ()) ((), (), ()) * f.mat _ _ = f.mat _ _
  rw [one_apply_eq, one_mul]
  rfl

/-- Naturality of the right unitor. -/
theorem rightUnitor_naturality {A B : QC} (f : A ⟶ B) :
    tensorHom f (𝟙 unit) ≫ (rightUnitor B).hom = (rightUnitor A).hom ≫ f := by
  ext1
  simp only [comp_mat, rightUnitor, relabelIso_hom, relabel_mat, tensorHom_mat, id_mat]
  rw [relabelMat_mul (A := tensorObj B unit) (B := B),
    mul_relabelMat (A := tensorObj A unit) (B := A)]
  ext ⟨y, k, l⟩ ⟨⟨x, ⟨⟩⟩, ⟨i, ⟨⟩⟩, ⟨j, ⟨⟩⟩⟩
  change f.mat _ _ * (1 : Matrix unit.Index unit.Index ℂ) ((), (), ()) ((), (), ()) = f.mat _ _
  rw [one_apply_eq, mul_one]
  rfl

/-- **Example 57, the monoidal structure.** `QC` is a monoidal category: systems and processes
side by side, with unit `I = (ℂ, {⋆})`. The coherence laws hold because every structural map
is a renaming. -/
instance : MonoidalCategory QC :=
  .ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := fun _ _ _ _ ↦ by
      change tensorHom (relabel _ _) (𝟙 _) ≫ relabel _ _ ≫ tensorHom (𝟙 _) (relabel _ _) =
        relabel _ _ ≫ relabel _ _
      simp only [id_eq_relabel, tensorHom_relabel, relabel_comp]
      rfl)
    (triangle := fun _ _ ↦ by
      change relabel _ _ ≫ tensorHom (𝟙 _) (relabel _ _) = tensorHom (relabel _ _) (𝟙 _)
      simp only [id_eq_relabel, tensorHom_relabel, relabel_comp]
      rfl)

/-- The monoidal unit of `QC` is the unit object `(ℂ, {⋆})`. -/
@[simp] theorem tensorUnit_eq : 𝟙_ QC = unit := rfl

/-- The tensor product of objects of `QC` is `QC.tensorObj`. -/
@[simp] theorem tensorObj_eq (A B : QC) : A ⊗ B = tensorObj A B := rfl

/-- Whiskering on the left is tensoring with an identity. -/
theorem whiskerLeft_eq (A : QC) {B B' : QC} (f : B ⟶ B') : A ◁ f = tensorHom (𝟙 A) f := rfl

/-- Whiskering on the right is tensoring with an identity. -/
theorem whiskerRight_eq {A A' : QC} (f : A ⟶ A') (B : QC) : f ▷ B = tensorHom f (𝟙 B) := rfl

/-! ## The symmetric structure -/

/-- The braiding `A ⊗ B ≅ B ⊗ A`: swap the two systems. -/
def braiding (A B : QC) : tensorObj A B ≅ tensorObj B A :=
  relabelIso (Equiv.prodComm _ _) (Equiv.prodComm _ _)

/-- Naturality of the swap: swapping commutes with running two processes side by side. -/
theorem braiding_naturality {A B A' B' : QC} (f : A ⟶ B) (g : A' ⟶ B') :
    tensorHom f g ≫ (braiding B B').hom = (braiding A A').hom ≫ tensorHom g f := by
  ext1
  simp only [comp_mat, braiding, relabelIso_hom, relabel_mat, tensorHom_mat]
  rw [relabelMat_mul (A := tensorObj B B') (B := tensorObj B' B),
    mul_relabelMat (A := tensorObj A A') (B := tensorObj A' A)]
  ext ⟨⟨y, y'⟩, ⟨k, k'⟩, ⟨l, l'⟩⟩ ⟨⟨x, x'⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩
  exact mul_comm _ _

/-- **Example 57, the symmetry.** `QC` is a symmetric monoidal category: the swap of two systems
is natural, satisfies the hexagon laws, and is its own inverse. -/
instance : SymmetricCategory QC where
  braiding := braiding
  braiding_naturality_right _ _ _ f := braiding_naturality (𝟙 _) f
  braiding_naturality_left f _ := braiding_naturality f (𝟙 _)
  hexagon_forward _ _ _ := by
    change relabel _ _ ≫ relabel _ _ ≫ relabel _ _ =
      tensorHom (relabel _ _) (𝟙 _) ≫ relabel _ _ ≫ tensorHom (𝟙 _) (relabel _ _)
    simp only [id_eq_relabel, tensorHom_relabel, relabel_comp]
    rfl
  hexagon_reverse _ _ _ := by
    change relabel _ _ ≫ relabel _ _ ≫ relabel _ _ =
      tensorHom (𝟙 _) (relabel _ _) ≫ relabel _ _ ≫ tensorHom (relabel _ _) (𝟙 _)
    simp only [id_eq_relabel, tensorHom_relabel, relabel_comp]
    rfl
  symmetry _ _ := by
    change relabel _ _ ≫ relabel _ _ = _
    rw [relabel_comp, ← relabel_id]
    rfl

end QC

end CompositionalAbstraction.Quantum
