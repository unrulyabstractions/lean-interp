import LeanInterp.CompositionalAbstraction.Free.TermGraphComp
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# The free cd-category on a box signature, as a category (Sections 2 and 7)

The paper builds, from a signature, the free cd-category of all string diagrams on its boxes
(Section 2, and the signatures `S_D` of Section 7). Here it is as a Mathlib `Category`.

* An object is a list of wire labels: the wires of a diagram's boundary, in order.
* A morphism `X ⟶ Y` is a term graph from the boundary `X` to the boundary `Y`, up to
  isomorphism. Isomorphic term graphs are the same string diagram (Fritz and Liang).
* Composition glues term graphs end to end, and the identity has no nodes
  (`Free/TermGraphComp.lean`).

A model of the box signature in `Type` gives a functor out of this category
(`FreeCD.interp`), which sends a box to its function (`TermGraph.interp_single`).

## What is not proved

We do not prove that this category is the free cd-category in the sense of its universal
property. In particular the monoidal structure, the copy and discard maps, and the uniqueness of
the functor `FreeCD.interp` among structure-preserving functors are not built here. The tensor
of term graphs and the copy and discard term graphs are built, with their meanings, in
`Free/TermGraphTensor.lean`, but not assembled into a Mathlib `MonoidalCategory` instance. As in
`Free/Diagram.lean`, the term model serves as the definition.

## Main declarations

* `FreeCD`, `FreeCD.category`: the category.
* `TermGraph.single`, `TermGraph.interp_single`: a box as a one-node term graph, and its meaning.
* `FreeCD.interp`, `FreeCD.interp_map_mk`: the interpretation functor into `Type`.
-/

namespace CompositionalAbstraction.Free

open CategoryTheory BoxSignature

universe u v

/-! ## A single box -/

namespace TermGraph

variable {Γ : BoxSignature.{u}}

/-- **A single box as a term graph.** The boundary is the ports of the box `f`: one node, a copy of
`f`, whose input ports read the diagram inputs and whose output ports feed the diagram outputs. -/
def single (f : Γ.Box) : TermGraph Γ (Γ.inLabel f) (Γ.outLabel f) where
  Node g := {_n : PUnit.{u + 1} // g = f}
  finite := by
    refine Finite.of_injective (β := PUnit.{1}) (fun _ ↦ PUnit.unit) ?_
    rintro ⟨g, _, hg⟩ ⟨g', _, hg'⟩ -
    subst hg hg'
    rfl
  arg g n j := .inl (cast (congrArg Γ.In n.property) j)
  arg_label g n j := by
    obtain ⟨_, rfl⟩ := n
    rfl
  out p := .inr ⟨f, ⟨PUnit.unit, rfl⟩, p⟩
  out_label _ := rfl
  acyclic := by
    refine ⟨fun n ↦ ⟨n, fun m ⟨j, p, h⟩ ↦ ?_⟩⟩
    cases h

/-- **A single box means its function.** -/
theorem interp_single (M : Γ.TypeModel.{u, v}) (f : Γ.Box) :
    (single f).interp M = M.fn f := by
  funext x p
  change (single f).nodeVal M x ⟨f, ⟨PUnit.unit, rfl⟩⟩ p = _
  rw [nodeVal_eq]
  congr 1

end TermGraph

/-! ## The category -/

/-- An object of the free cd-category on the box signature `Γ`: a list of wire labels. -/
structure FreeCD (Γ : BoxSignature.{u}) where
  /-- Make an object from a list of wire labels. -/
  of ::
  /-- The wire labels of the object, in order. -/
  wires : List Γ.Wire

namespace FreeCD

variable {Γ : BoxSignature.{u}}

/-- The boundary of a term graph with the object `X` as one side: the `i`-th wire carries the
`i`-th label of `X`. -/
def boundary (X : FreeCD Γ) (i : Fin X.wires.length) : Γ.Wire := X.wires[i]

/-- **The free cd-category on a box signature** (Section 2, Section 7). A morphism `X ⟶ Y` is a
term graph from `X` to `Y` up to isomorphism. Composition glues term graphs end to end; the
identity is the term graph with no nodes. The laws hold because the unit and associativity laws
of gluing hold up to isomorphism. -/
instance category : Category.{u + 1} (FreeCD Γ) where
  Hom X Y := Quotient (TermGraph.setoid (Γ := Γ) (inp := X.boundary) (outp := Y.boundary))
  id X := ⟦TermGraph.id X.boundary⟧
  comp f g := Quotient.map₂ TermGraph.comp (by rintro _ _ ⟨i⟩ _ _ ⟨i'⟩; exact ⟨i.comp i'⟩) f g
  id_comp f := Quotient.inductionOn f fun D ↦ Quotient.sound ⟨(TermGraph.idCompIso D).symm⟩
  comp_id f := Quotient.inductionOn f fun D ↦ Quotient.sound ⟨(TermGraph.compIdIso D).symm⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun D E F ↦ Quotient.sound ⟨TermGraph.assocIso D E F⟩

/-- A term graph as a morphism of the free cd-category. -/
def mk {X Y : FreeCD Γ} (D : TermGraph Γ X.boundary Y.boundary) : X ⟶ Y := ⟦D⟧

/-- Two term graphs are the same morphism exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {X Y : FreeCD Γ} (D D' : TermGraph Γ X.boundary Y.boundary) :
    mk D = mk D' ↔ Nonempty (TermGraph.Iso D D') :=
  Quotient.eq

/-- Composition of morphisms glues the term graphs. -/
theorem mk_comp_mk {X Y Z : FreeCD Γ} (D : TermGraph Γ X.boundary Y.boundary)
    (E : TermGraph Γ Y.boundary Z.boundary) : mk D ≫ mk E = mk (D.comp E) := rfl

/-- The identity morphism is the term graph with no nodes. -/
theorem id_eq_mk (X : FreeCD Γ) : 𝟙 X = mk (TermGraph.id X.boundary) := rfl

/-! ## The interpretation functor -/

variable (M : Γ.TypeModel.{u, v})

/-- **The interpretation functor** `[-] : FreeCD Γ → Type` of a model of the boxes (Definition 59
with `C = Type`). A list of labels goes to the type of values on those wires, and a morphism to
the meaning of any term graph that represents it. It is well defined because isomorphic term
graphs have the same meaning, and it is a functor because the meaning of a composite is the
composite of the meanings. -/
def interp : FreeCD Γ ⥤ Type v where
  obj X := ∀ i, M.Val (X.boundary i)
  map f := TypeCat.ofHom
    (Quotient.lift (fun D ↦ D.interp M) (by rintro _ _ ⟨i⟩; exact (i.interp_eq M).symm) f)
  map_id _ := rfl
  map_comp f g := by
    induction f using Quotient.ind
    induction g using Quotient.ind
    ext x k
    exact congrFun (congrFun (TermGraph.interp_comp _ _ M) x) k

/-- The interpretation functor sends a term graph to its meaning. -/
theorem interp_map_mk {X Y : FreeCD Γ} (D : TermGraph Γ X.boundary Y.boundary)
    (x : (interp M).obj X) : (interp M).map (mk D) x = D.interp M x := rfl

end FreeCD

end CompositionalAbstraction.Free
