import LeanInterp.CategoricalCybernetics.ParaLaws
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The hom-categories of `Para`, and the bicategory statement
(Capucci, Gavranović, Hedges and Rischel, Section 2, Definition 2)

Definition 2 calls `Para(C)` a bicategory. Its hom-category from `X` to `Y` has the parametrised
morphisms as objects and the 2-cells as morphisms. We build these hom-categories and prove the
interchange law between vertical and horizontal composition. The associator and unitor
2-cells, and the pentagon and triangle laws, are not formalised: they are the open statement
`ParaIsBicategory`.

* `ParaHom.instCategory`: the category of cells from `X` to `Y` (Definition 2, item 5).
* `ParaHom.Cell.hcomp_vcomp`: the interchange law.
* `ParaObj`, `ParaIsBicategory`: the open statement that `Para(C)` is a bicategory.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace LeanInterp.CategoricalCybernetics

universe v₁ v₂ u₁ u₂

namespace ParaHom

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {C : Type u₂} [Category.{v₂} C] [MonoidalLeftAction M C] {X Y Z : C}

/-- **The hom-category of `Para(C)`** (Definition 2, item 5): objects are parametrised morphisms
`X → Y`, morphisms are 2-cells. Identities and composition are those of `M`, reversed. -/
instance instCategory : Category (ParaHom M X Y) where
  Hom φ φ' := Cell φ φ'
  id φ := Cell.refl φ
  comp r s := Cell.vcomp r s
  id_comp r := Cell.ext (by simp [Cell.refl, Cell.vcomp])
  comp_id r := Cell.ext (by simp [Cell.refl, Cell.vcomp])
  assoc r s t := Cell.ext (by simp [Cell.vcomp])

/-- **Interchange law**: composing horizontally and then vertically equals composing vertically
and then horizontally. -/
theorem Cell.hcomp_vcomp {φ φ' φ'' : ParaHom M X Y} {ψ ψ' ψ'' : ParaHom M Y Z}
    (r : Cell φ φ') (r' : Cell φ' φ'') (s : Cell ψ ψ') (s' : Cell ψ' ψ'') :
    (r.hcomp s).vcomp (r'.hcomp s') = (r.vcomp r').hcomp (s.vcomp s') := by
  refine Cell.ext ?_
  simp only [Cell.vcomp, Cell.hcomp]
  exact tensorHom_comp_tensorHom _ _ _ _

end ParaHom

/-- **The objects of the bicategory `Para(C)`**: the objects of `C`, with the 1-cells and
composition of Definition 2. -/
structure ParaObj (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M] (C : Type u₂)
    [Category.{v₂} C] [MonoidalLeftAction M C] where
  /-- The underlying object of `C`. -/
  obj : C

/-- **`ParaObj` has the 1-cells and 1-composition of `Para(C)`.** -/
instance (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M] (C : Type u₂)
    [Category.{v₂} C] [MonoidalLeftAction M C] : CategoryStruct (ParaObj M C) where
  Hom X Y := ParaHom M X.obj Y.obj
  id X := ParaHom.id X.obj
  comp φ ψ := φ.comp ψ

/-- **Open (Definition 2): `Para(C)` is a bicategory.** The statement asks for a bicategory
structure on `ParaObj M C` whose hom-categories are the categories of cells `ParaHom.instCategory`
(the 1-cells and 1-composition are fixed by the `CategoryStruct`). The associator and the unitors
would be the invertible 2-cells that `ParaHom.comp_assoc`, `ParaHom.id_comp` and
`ParaHom.comp_id` provide. We do not build the instance, which needs the whiskering operations,
their naturality, the pentagon and the triangle. -/
def ParaIsBicategory (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M] (C : Type u₂)
    [Category.{v₂} C] [MonoidalLeftAction M C] : Prop :=
  ∃ b : Bicategory.{v₁, max u₁ v₂, u₂} (ParaObj M C),
    ∀ X Y : ParaObj M C,
      HEq (b.homCategory X Y) (ParaHom.instCategory : Category.{v₁} (ParaHom M X.obj Y.obj))

end LeanInterp.CategoricalCybernetics
