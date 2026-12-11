import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The `Para` construction on an actegory
(Capucci, Gavranović, Hedges and Rischel, Section 2, Definitions 1 and 2, Remark 3)

A category of parameters `M` is a monoidal category. It **acts** on a category `C` when every
parameter `m` and object `X` give a new object `m • X`, compatibly with the tensor of `M`. The
paper calls this an `M`-**actegory** (Definition 1). We use Mathlib's `MonoidalLeftAction M C`
for it. Mathlib does not ask for a strict monoidal category, so the associator and unitor of the
action are isomorphisms, as in the paper's reference.

A **parametrised morphism** `X → Y` is a parameter `m : M` and a map `m • X → Y` of `C`.
Composition collects the parameters in a tensor product. The paper obtains a bicategory
(Definition 2). The 2-cells are maps of parameters, called **reparametrisations**.

* `ParaHom M X Y`: the 1-cells (Definition 2, item 2).
* `ParaHom.id`, `ParaHom.comp`: identities and 1-composition (Definition 2, items 1 and 3).
* `ParaHom.Cell`: the 2-cells (item 4), with vertical composition `Cell.vcomp` and identity
  `Cell.refl`, and horizontal composition `Cell.hcomp`.
* `ParaHom.reparam`: the reparametrisation `r_* φ` of Remark 3. Its compatibility with
  composition, `ParaHom.reparam_comp`, is in `ParaLaws.lean`, with the associativity and unit laws.
  This file does not prove the bicategory axioms.

Notation: `m ⊙ₗ X` is the action (written `m • X` in prose), `⊵ₗ` and `⊴ₗ` apply a map to the
parameter and to the object, `αₗ` is the associator of the action and `λₗ` its unitor.
Composition is diagrammatic: `φ.comp ψ` runs `φ` first.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace LeanInterp.CategoricalCybernetics

universe v₁ v₂ u₁ u₂

section Definitions

variable (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M]
  {C : Type u₂} [Category.{v₂} C] [MonoidalLeftAction M C]

/-- **A parametrised morphism** `X → Y` (Definition 2, item 2): a parameter object `param` of
`M` and a morphism `param • X → Y` of `C`. -/
structure ParaHom (X Y : C) where
  /-- The parameter object. -/
  param : M
  /-- The morphism `param • X → Y`. -/
  map : param ⊙ₗ X ⟶ Y

namespace ParaHom

variable {M} {X Y Z W : C}

/-- **The identity** on `X` (Definition 2, item 1): the unit parameter and the unitor. -/
def id (X : C) : ParaHom M X X := ⟨𝟙_ M, (λₗ X).hom⟩

/-- **1-composition** of `φ : X → Y` with parameter `m` and `ψ : Y → Z` with parameter `n`
(Definition 2, item 3): the parameter is `n ⊗ m` and the map is
`(n ⊗ m) • X → n • (m • X) → n • Y → Z`. -/
def comp (φ : ParaHom M X Y) (ψ : ParaHom M Y Z) : ParaHom M X Z :=
  ⟨ψ.param ⊗ φ.param, (αₗ ψ.param φ.param X).hom ≫ ψ.param ⊴ₗ φ.map ≫ ψ.map⟩

/-- **A 2-cell** `φ ⇒ φ'` (Definition 2, item 4): a map `r : M' → M` of parameters such that
`(r • X) ; φ = φ'`. Note the direction: the 2-cell goes from the cell with parameter `M` to the
cell with parameter `M'`, and its map of parameters goes backwards. -/
@[ext]
structure Cell (φ φ' : ParaHom M X Y) where
  /-- The map of parameters `M' → M`. -/
  reparam : φ'.param ⟶ φ.param
  /-- The triangle commutes: `(r • X) ; φ = φ'`. -/
  comm : reparam ⊵ₗ X ≫ φ.map = φ'.map

attribute [reassoc] Cell.comm

/-- **The identity 2-cell** (Definition 2, item 5). -/
def Cell.refl (φ : ParaHom M X Y) : Cell φ φ := ⟨𝟙 _, by simp⟩

/-- **Vertical composition of 2-cells** (Definition 2, item 5). The maps of parameters compose
in the opposite order. -/
def Cell.vcomp {φ φ' φ'' : ParaHom M X Y} (r : Cell φ φ') (s : Cell φ' φ'') : Cell φ φ'' :=
  ⟨s.reparam ≫ r.reparam, by rw [comp_actionHomLeft, Category.assoc, r.comm, s.comm]⟩

/-- **Reparametrisation** `r_* φ` (Remark 3): precompose the map of `φ : M • X → Y` with
`r • X` along a map of parameters `r : M' → M`. -/
def reparam (φ : ParaHom M X Y) {Q : M} (r : Q ⟶ φ.param) : ParaHom M X Y :=
  ⟨Q, r ⊵ₗ X ≫ φ.map⟩

/-- **Reparametrisation is a 2-cell** (Remark 3): `r : φ ⇒ r_* φ` lifts `r : M' → M`. -/
def reparamCell (φ : ParaHom M X Y) {Q : M} (r : Q ⟶ φ.param) : Cell φ (φ.reparam r) :=
  ⟨r, rfl⟩

/-- Pushing a pair of parameter maps through the associator of the action: the associator is
natural in both parameters. -/
@[reassoc]
theorem assoc_naturality {m m' n n' : M} (r : m' ⟶ m) (s : n' ⟶ n) (X : C) :
    (s ⊗ₘ r) ⊵ₗ X ≫ (αₗ n m X).hom =
      (αₗ n' m' X).hom ≫ n' ⊴ₗ (r ⊵ₗ X) ≫ s ⊵ₗ (m ⊙ₗ X) := by
  have h := actionAssocIso_hom_naturality s r (𝟙 X)
  rw [actionHom_id, actionHom_id, actionHom_def'] at h
  exact h

/-- **Horizontal composition of 2-cells** (the 2-functoriality of 1-composition). For
`r : φ ⇒ φ'` and `s : ψ ⇒ ψ'`, the 2-cell `φ # ψ ⇒ φ' # ψ'` has map of parameters
`s ⊗ r`. -/
def Cell.hcomp {φ φ' : ParaHom M X Y} {ψ ψ' : ParaHom M Y Z} (r : Cell φ φ')
    (s : Cell ψ ψ') : Cell (φ.comp ψ) (φ'.comp ψ') where
  reparam := s.reparam ⊗ₘ r.reparam
  comm := by
    simp only [comp]
    rw [assoc_naturality_assoc, ← action_exchange_assoc, ← actionHomRight_comp_assoc, r.comm,
      s.comm]

end ParaHom

end Definitions

end LeanInterp.CategoricalCybernetics
