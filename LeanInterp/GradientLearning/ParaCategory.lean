import LeanInterp.GradientLearning.Para
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category `Para` of parametrised functions (Fong, Spivak and Tuyéras, Definition III.1)

The objects are Euclidean spaces. A morphism `A → B` is a parametrised function up to
reparametrisation by a linear isometry (`ParaMap.Equiv`). Composition is `ParaMap.comp`. The
identity, unit and associativity laws hold up to the linear isometries
`withLpUniqueProd`, `withLpProdUnique` and `withLpProdAssoc`.

* `EuclidPara`: the objects, a wrapper around `Euclid`.
* `EuclidPara.instCategory`: the category structure.
-/

open CategoryTheory

namespace LeanInterp.GradientLearning

/-- **Objects of `Para`**: Euclidean spaces. We wrap `Euclid` so that the two categories built
on Euclidean spaces (this one and the category of smooth maps) do not share an instance. -/
structure EuclidPara : Type 1 where
  /-- Build an object from a Euclidean space. -/
  mk ::
  /-- The underlying Euclidean space. -/
  space : Euclid

namespace EuclidPara

/-- **Morphisms of `Para`**: parametrised functions up to reparametrisation. -/
abbrev Hom (A B : EuclidPara) : Type 1 := Quotient (ParaMap.setoid A.space B.space)

/-- The morphism represented by a parametrised function. -/
def ofParaMap {A B : EuclidPara} (I : ParaMap A.space B.space) : Hom A B := Quotient.mk _ I

theorem ofParaMap_eq {A B : EuclidPara} {I J : ParaMap A.space B.space} (h : I.Equiv J) :
    ofParaMap I = ofParaMap J := Quotient.sound h

/-- Composition of morphisms, well defined by `ParaMap.comp_congr`. -/
noncomputable def comp {A B C : EuclidPara} (f : Hom A B) (g : Hom B C) : Hom A C :=
  Quotient.map₂ ParaMap.comp (fun _ _ hI _ _ hJ ↦ ParaMap.comp_congr hI hJ) f g

/-- **`Para` is a category** (Definition III.1). -/
noncomputable instance instCategory : Category.{1, 1} EuclidPara where
  Hom := Hom
  id A := ofParaMap (ParaMap.id A.space)
  comp f g := comp f g
  id_comp f := by
    induction f using Quotient.ind with | _ I =>
    exact ofParaMap_eq ⟨LinearIsometryEquiv.withLpUniqueProd 2 ℝ _ _, fun _ _ ↦ rfl⟩
  comp_id f := by
    induction f using Quotient.ind with | _ I =>
    exact ofParaMap_eq ⟨LinearIsometryEquiv.withLpProdUnique 2 ℝ _ _, fun _ _ ↦ rfl⟩
  assoc f g h := by
    induction f using Quotient.ind with | _ I =>
    induction g using Quotient.ind with | _ J =>
    induction h using Quotient.ind with | _ K =>
    exact ofParaMap_eq ⟨LinearIsometryEquiv.withLpProdAssoc 2 ℝ _ _ _, fun _ _ ↦ rfl⟩

end EuclidPara

end LeanInterp.GradientLearning
