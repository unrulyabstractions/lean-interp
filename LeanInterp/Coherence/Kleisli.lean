import Mathlib.CategoryTheory.Category.KleisliCat
import Mathlib.CategoryTheory.Equivalence
import LeanInterp.Common.DStoch

/-!
# The category of channels is Mathlib's Kleisli category of `PMF`

`LeanInterp.DStoch` (in `Common/DStoch.lean`) is the category whose morphisms `X ⟶ Y` are
channels `X → PMF Y`, composed by `PMF.bind`. Mathlib has the Kleisli category `KleisliCat m` of
any lawful monad `m`, and `PMF` is a lawful monad. This file proves that the two categories are
the same.

* `toKleisli`, `ofKleisli`: the identity-on-data functors between `DStoch` and `KleisliCat PMF`.
* `dstochEquivKleisli`: the two functors form an equivalence of categories. Both composites are
  the identity on objects and on morphisms, so it is an isomorphism of categories.

The copy-discard and Markov structure of `DStoch` is already stated with Mathlib's own classes
`CopyDiscardCategory` and `MarkovCategory`, so it needs no bridge.
-/

namespace LeanInterp.Coherence

open CategoryTheory

universe u

/-- **From channels to Kleisli arrows.** An object of `DStoch` goes to its type of values. A
channel `X → PMF Y` is already a Kleisli arrow of `PMF`. -/
noncomputable def toKleisli : DStoch.{u} ⥤ KleisliCat PMF.{u} where
  obj X := X.carrier
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **From Kleisli arrows to channels.** The inverse of `toKleisli`, again the identity on data. -/
noncomputable def ofKleisli : KleisliCat PMF.{u} ⥤ DStoch.{u} where
  obj α := DStoch.of α
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **`DStoch` is Mathlib's Kleisli category of `PMF`.** The two functors are mutually inverse on
the nose, so the unit and counit are identities. -/
noncomputable def dstochEquivKleisli : DStoch.{u} ≌ KleisliCat PMF.{u} where
  functor := toKleisli
  inverse := ofKleisli
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    (Category.comp_id _).trans (Category.id_comp f).symm
  counitIso := NatIso.ofComponents (fun α => Iso.refl α) fun f =>
    (Category.comp_id _).trans (Category.id_comp f).symm
  functor_unitIso_comp X := Category.id_comp (𝟙 (toKleisli.obj X))

/-- **An isomorphism on the nose.** Going to Kleisli arrows and back is the identity functor of
`DStoch`. -/
theorem toKleisli_comp_ofKleisli : toKleisli.{u} ⋙ ofKleisli.{u} = 𝟭 DStoch.{u} := rfl

/-- Going from Kleisli arrows to channels and back is the identity functor of `KleisliCat PMF`. -/
theorem ofKleisli_comp_toKleisli : ofKleisli.{u} ⋙ toKleisli.{u} = 𝟭 (KleisliCat PMF.{u}) := rfl

/-- Composition agrees: the `DStoch` composite of two channels is their Kleisli composite. -/
theorem toKleisli_map_comp {X Y Z : DStoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toKleisli.map (f ≫ g) = toKleisli.map f ≫ toKleisli.map g := rfl

end LeanInterp.Coherence
