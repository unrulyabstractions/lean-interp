import LeanInterp.CompositionalAbstraction.Free.CartesianUniversal
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The interpretation in `Type` is the one given by the universal property (Section 6.2)

`Free/Cartesian.lean` interprets `Cart(S)` in `Type` by hand: a model of the signature gives the
functor `FreeCart.interp`, which evaluates terms. `Free/CartesianUniversal.lean` gives another
functor into any Cartesian monoidal category, by the universal property of `Cart(S)`. This file
shows that, for `Type` with its Cartesian product, the two agree.

They do not agree on the nose, because the two functors build the product of a list differently.
`interp` uses one function type, `∀ i, Val X[i]`. The universal property uses the right fold
`Val X_1 × (... × (Val X_n × PUnit))`. These are isomorphic (`TypeModel.listProdIso`), and under
this isomorphism the two functors agree on every morphism (`TypeModel.functor_map_eq`). So the
two functors are naturally isomorphic (`TypeModel.functorIsoInterp`), and any functor that meets
the hypotheses of the uniqueness theorem is isomorphic to `interp` (`TypeModel.isoInterp`).

The last section is a sanity check on a two-variable signature where the box is negation.
-/

namespace CompositionalAbstraction.Free

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace FreeCart.TypeModel

variable {S : CausalSignature.{u}} (M : TypeModel S)

/-- Read off the values of a nested product as a function on positions. -/
def toObj (L : List S.Var) : listProd M.Val L ⟶ M.obj L :=
  TypeCat.ofHom fun p i ↦ listProj M.Val L i p

/-- Pack a function on positions into a nested product. -/
def ofObj (L : List S.Var) : M.obj L ⟶ listProd M.Val L :=
  listLift M.Val L fun i ↦ TypeCat.ofHom fun x ↦ x i

/-- Packing a function on positions, then projecting, reads off the value at that position. -/
theorem listProj_ofObj (L : List S.Var) (x : M.obj L) (i : Fin L.length) :
    listProj M.Val L i (ofObj M L x) = x i :=
  congrArg (fun g ↦ g x) (listLift_listProj M.Val L (fun i ↦ TypeCat.ofHom fun x ↦ x i) i)

/-- **The two products of a list agree.** The nested product used by the universal property is
isomorphic to the function type `∀ i, Val L[i]` used by `interp`. -/
def listProdIso (L : List S.Var) : listProd M.Val L ≅ M.obj L where
  hom := toObj M L
  inv := ofObj M L
  hom_inv_id := listProd_hom_ext M.Val L fun i ↦ by
    ext p
    exact listProj_ofObj M L _ i
  inv_hom_id := by
    ext x
    exact funext (listProj_ofObj M L x)

/-- A model of the signature in `Type`, seen as an interpretation in the Cartesian monoidal
category `Type`: the same value sets, and each mechanism read through `listProdIso`. -/
abbrev toCartInterp : CartInterp S (Type u) where
  obj := M.Val
  mech V h := toObj M (S.parents V) ≫ TypeCat.ofHom (M.mech V h)

/-- The meaning of a term given by the universal property is evaluation of the term, after
reading the nested product as a function on positions. -/
theorem termMap_eq {X : List S.Var} {V : S.Var} (t : Term S X V) :
    (toCartInterp M).termMap t = toObj M X ≫ TypeCat.ofHom fun x ↦ Term.eval M x t := by
  induction t with
  | var i => rfl
  | box V h args ih =>
    ext p
    change M.mech V h (fun j ↦ listProj M.Val _ j (listLift M.Val _ _ p)) = _
    refine congrArg (M.mech V h) (funext fun j ↦ ?_)
    rw [← types_comp_apply (listLift M.Val _ _) (listProj M.Val _ j), listLift_listProj, ih j]
    rfl

/-- **The universal property recovers `interp`** (Section 6.2). Under the isomorphisms
`listProdIso`, the canonical functor of the universal property sends each morphism of `Cart(S)`
to the function `interp` gives it. -/
theorem functor_map_eq {X Y : FreeCart S} (f : X ⟶ Y) :
    (toCartInterp M).functor.map f =
      (listProdIso M X.vars).hom ≫ (interp M).map f ≫ (listProdIso M Y.vars).inv :=
  listProd_hom_ext M.Val _ fun j ↦ by
    rw [CartInterp.functor_map_comp_listProj, termMap_eq]
    ext p
    exact (listProj_ofObj M Y.vars ((interp M).map f (toObj M X.vars p)) j).symm

/-- **The canonical functor into `Type` is naturally isomorphic to `interp`.** Its components are
the isomorphisms `listProdIso` between the two ways of building a product of a list. -/
def functorIsoInterp : (toCartInterp M).functor ≅ interp M :=
  NatIso.ofComponents (fun X ↦ listProdIso M X.vars) fun {X Y} f ↦ by
    rw [functor_map_eq]
    ext p
    exact funext (listProj_ofObj M Y.vars ((interp M).map f (toObj M X.vars p)))

/-- **Uniqueness in `Type`.** A functor `G : Cart(S) → Type` that sends each list to the nested
product of its value sets, each projection to a projection, and each box to its mechanism, is
naturally isomorphic to `interp`. It equals the canonical functor by `functor_unique`, which is
isomorphic to `interp` by `functorIsoInterp`. -/
def isoInterp (G : FreeCart S ⥤ Type u) (hobj : ∀ X, G.obj X = listProd M.Val X.vars)
    (hvar : ∀ X i, CartInterp.conj (I := toCartInterp M) G hobj (FreeCart.varHom X i) ≫
      singleProj M.Val X.vars[i] = listProj M.Val X.vars i)
    (hbox : ∀ V h, CartInterp.conj (I := toCartInterp M) G hobj (FreeCart.boxHom V h) ≫
      singleProj M.Val V = (toCartInterp M).mech V h) :
    G ≅ interp M :=
  eqToIso (CartInterp.functor_unique G hobj hvar hbox) ≪≫ functorIsoInterp M

end FreeCart.TypeModel

/-! ## Sanity check: a two-variable signature -/

namespace CartesianTypesExample

/-- Two variables: the input `false` and the variable `true`, whose only parent is `false`. -/
def twoVar : CausalSignature.{0} where
  Var := Bool
  parents V := if V then [false] else []
  IsInput V := V = false

/-- `true` is not an input, so it has a box. -/
theorem true_not_input : ¬ twoVar.IsInput true := fun h ↦ Bool.false_ne_true h.symm

/-- The model where both variables are Booleans and the box of `true` is negation. -/
def notModel : FreeCart.TypeModel twoVar where
  Val _ := Bool
  mech V _ x := match V with
    | true => !(x ⟨0, Nat.zero_lt_one⟩)
    | false => false

/-- **Sanity check for `functor_unique` and `isoInterp`.** In the two-variable model with
negation, the canonical functor meets the hypotheses of the uniqueness theorem, and it sends the
box of `true` to negation: it is not a constant map. -/
theorem sanity :
    (∀ X i, CartInterp.conj (I := notModel.toCartInterp) notModel.toCartInterp.functor
        (fun _ ↦ rfl) (FreeCart.varHom X i) ≫ singleProj notModel.Val _ =
          listProj notModel.Val X.vars i) ∧
      (∀ V h, CartInterp.conj (I := notModel.toCartInterp) notModel.toCartInterp.functor
        (fun _ ↦ rfl) (FreeCart.boxHom V h) ≫ singleProj notModel.Val V =
          notModel.toCartInterp.mech V h) ∧
      notModel.toCartInterp.functor.map (FreeCart.boxHom true true_not_input) ≫
        singleProj notModel.Val true = TypeCat.ofHom fun p : Bool × PUnit ↦ !p.1 :=
  ⟨(CartInterp.functor_unique_hypotheses _).1, (CartInterp.functor_unique_hypotheses _).2,
    (CartInterp.functor_map_boxHom_fst _ _ _).trans rfl⟩

end CartesianTypesExample

end CompositionalAbstraction.Free
