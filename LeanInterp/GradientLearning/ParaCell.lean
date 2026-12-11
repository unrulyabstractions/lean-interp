import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The `Para` construction
(Cruttwell, Gavranović, Ghani, Wilson and Zanasi, Section 2.1, Definitions 2.1 and 2.3)

For a monoidal category `M`, a **parametrised map** from `A` to `B` is a pair `(P, f)` of a
parameter object `P` and a map `f : P ⊗ A → B`. Two parametrised maps are composed by pairing
their parameters. In a strict monoidal category the laws hold on the nose and `Para(M)` is a
category (Definition 2.1). Mathlib's monoidal categories are not strict, so the laws hold only up
to the canonical isomorphism of parameter objects (footnote 3 of the paper: the result is a
bicategory). We prove them in this form.

* `ParaCell M A B`: the parametrised maps (the 1-cells).
* `ParaCell.comp`, `ParaCell.id`: composition `(P', f') ∘ (P, f) = (P' ⊗ P, (1 ⊗ f) ; f')` and
  the identity `(I, 1_A)`.
* `ParaCell.reparam`: reparametrisation (Definition 2.3), the 2-cells of the paper.
* `ParaCell.Equiv`: equality up to an isomorphism of parameters.
* `ParaCell.comp_assoc`, `ParaCell.id_comp`, `ParaCell.comp_id`: the category laws up to `Equiv`.
* `ParaCell.comp_congr`: composition respects `Equiv`.
* `ParaCell.reparam_comp`: reparametrising the parts, then composing, equals composing, then
  reparametrising jointly (equation 3 of the paper).
-/

open CategoryTheory MonoidalCategory

namespace LeanInterp.GradientLearning

universe v u

/-- **Parametrised map** `A → B` in a monoidal category `M` (Definition 2.1): a parameter object
`P` and a map `P ⊗ A → B`. -/
structure ParaCell (M : Type u) [Category.{v} M] [MonoidalCategory M] (A B : M) where
  /-- The parameter object `P`. -/
  param : M
  /-- The map `f : P ⊗ A → B`. -/
  map : param ⊗ A ⟶ B

namespace ParaCell

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- **Identity** parametrised map `(I, 1_A)` (Definition 2.1), with the left unitor. -/
def id (A : M) : ParaCell M A A := ⟨𝟙_ M, (λ_ A).hom⟩

/-- **Composition** of `(P, f) : A → B` and `(P', g) : B → C` is `(P' ⊗ P, (1 ⊗ f) ; g)`
(Definition 2.1), with the associator to rebracket `(P' ⊗ P) ⊗ A`. -/
def comp {A B C : M} (f : ParaCell M A B) (g : ParaCell M B C) : ParaCell M A C :=
  ⟨g.param ⊗ f.param, (α_ g.param f.param A).hom ≫ g.param ◁ f.map ≫ g.map⟩

/-- **Reparametrisation** of `(P, f)` along a map `α : Q → P` is `(Q, (α ⊗ 1) ; f)`
(Definition 2.3). -/
def reparam {A B : M} (f : ParaCell M A B) {Q : M} (α : Q ⟶ f.param) : ParaCell M A B :=
  ⟨Q, α ▷ A ≫ f.map⟩

/-- **Equality of parametrised maps up to an isomorphism of parameters.** `(P, f) ≈ (P', f')`
when `e : P ≅ P'` satisfies `(e ⊗ 1) ; f' = f`. -/
def Equiv {A B : M} (f g : ParaCell M A B) : Prop :=
  ∃ e : f.param ≅ g.param, e.hom ▷ A ≫ g.map = f.map

/-- Every cell of `Para` is equivalent to itself. -/
theorem Equiv.refl {A B : M} (f : ParaCell M A B) : f.Equiv f :=
  ⟨Iso.refl _, by simp⟩

/-- Equivalence of cells of `Para` is symmetric. -/
theorem Equiv.symm {A B : M} {f g : ParaCell M A B} (h : f.Equiv g) : g.Equiv f := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← he]
  simp only [Iso.symm_hom, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

/-- Equivalence of cells of `Para` is transitive. -/
theorem Equiv.trans {A B : M} {f g h : ParaCell M A B} (h₁ : f.Equiv g) (h₂ : g.Equiv h) :
    f.Equiv h := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨e', he'⟩ := h₂
  refine ⟨e ≪≫ e', ?_⟩
  rw [← he, ← he', Iso.trans_hom, comp_whiskerRight, Category.assoc]

/-- **Associativity** of composition, up to reparametrisation by the associator. -/
theorem comp_assoc {A B C D : M} (f : ParaCell M A B) (g : ParaCell M B C) (h : ParaCell M C D) :
    ((f.comp g).comp h).Equiv (f.comp (g.comp h)) := by
  refine ⟨(α_ h.param g.param f.param).symm, ?_⟩
  dsimp only [comp]
  simp only [Iso.symm_hom, MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- **Left unit law**: `id ; f ≈ f`. -/
theorem id_comp {A B : M} (f : ParaCell M A B) : ((id A).comp f).Equiv f := by
  refine ⟨ρ_ f.param, ?_⟩
  dsimp only [comp, id]
  monoidal

/-- **Right unit law**: `f ; id ≈ f`. -/
theorem comp_id {A B : M} (f : ParaCell M A B) : (f.comp (id B)).Equiv f := by
  refine ⟨λ_ f.param, ?_⟩
  dsimp only [comp, id]
  monoidal

/-- Composition respects equality up to reparametrisation. -/
theorem comp_congr {A B C : M} {f f' : ParaCell M A B} {g g' : ParaCell M B C}
    (hf : f.Equiv f') (hg : g.Equiv g') : (f.comp g).Equiv (f'.comp g') := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', he'⟩ := hg
  refine ⟨e' ⊗ᵢ e, ?_⟩
  dsimp only [comp]
  rw [← he, ← he']
  simp only [tensorIso_hom, tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, whisker_exchange_assoc, associator_naturality_middle_assoc]

/-- **Equation (3)**: reparametrising `f` and `g` and then composing equals composing and then
reparametrising by the product of the two reparametrisations. -/
theorem reparam_comp {A B C : M} (f : ParaCell M A B) (g : ParaCell M B C) {Q R : M}
    (α : Q ⟶ f.param) (β : R ⟶ g.param) :
    (f.reparam α).comp (g.reparam β) = (f.comp g).reparam (β ⊗ₘ α) := by
  dsimp only [comp, reparam]
  congr 1
  simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    whisker_exchange_assoc]
  rw [← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight_assoc,
    associator_naturality_left_assoc]
  rw [associator_naturality_middle_assoc, whisker_exchange_assoc]

end ParaCell

end LeanInterp.GradientLearning
