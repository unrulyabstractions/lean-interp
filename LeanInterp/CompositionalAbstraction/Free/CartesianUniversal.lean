import LeanInterp.CompositionalAbstraction.Free.CartesianMonoidal

/-!
# The universal property of `Cart(S)` (Definition 50, Cartesian case)

`Cart(S)` is the *free* Cartesian category on the signature `S`. This file proves what "free"
means. Take any Cartesian monoidal category `C`. Give an object of `C` for each variable, and a
morphism of `C` for each box `c_V : Pa(V) → V`. Then:

* **existence**: there is a functor `Cart(S) → C` that sends each list of variables to the
  product of their objects, each projection to a projection, and each box to its morphism
  (`CartInterp.functor`, `functor_map_varHom_fst`, `functor_map_boxHom_fst`,
  `functor_map_comp_listProj`). `Free/CartesianProducts.lean` shows that this functor also
  preserves the binary products `X ⊗ Y` of `Cart(S)` and its terminal object;
* **uniqueness**: any functor that sends each list to the same product, each projection to the
  projection, and each box to its morphism, is that functor (`CartInterp.functor_unique`).

A list `[V_1, ..., V_n]` goes to the right fold `A V_1 ⊗ (... ⊗ (A V_n ⊗ 𝟙))` (`listProd`).
A one-variable list `[V]` therefore goes to `A V ⊗ 𝟙`, not to `A V` itself. So a functor
"sends the box `c_V` to `m`" when the box, followed by the first projection out of `A V ⊗ 𝟙`,
is `m`.

How uniqueness is stated. A functor `G` agrees with the canonical one on objects *strictly*:
`G.obj X = listProd X`, as an equality of objects of `C`. Its morphisms are compared after
moving across these equalities with `eqToHom`. Preserving pairing is not a separate hypothesis:
a morphism into a list is determined by its projections, so functoriality and the projection
hypothesis already force it (`functor_map_comp_listProj`).
-/

namespace CompositionalAbstraction.Free

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe u v w

/-! ## Products of lists of objects -/

section ListProduct

variable {C : Type w} [Category.{v} C] [CartesianMonoidalCategory C] {α : Type u} (A : α → C)

/-- The **product of a list of objects**: the right fold `A a_1 ⊗ (... ⊗ (A a_n ⊗ 𝟙))`. The
empty list goes to the terminal object `𝟙`. -/
def listProd : List α → C
  | [] => 𝟙_ C
  | a :: L => A a ⊗ listProd L

/-- The **projection** from the product of a list onto its `i`-th factor. -/
def listProj : (L : List α) → (i : Fin L.length) → listProd A L ⟶ A L[i]
  | _ :: _, ⟨0, _⟩ => fst _ _
  | _ :: L, ⟨i + 1, h⟩ => snd _ _ ≫ listProj L ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The **tuple** of morphisms `T → A L[i]`, one for each position `i`, as a morphism into the
product of the list. -/
def listLift {T : C} : (L : List α) → (∀ i : Fin L.length, T ⟶ A L[i]) → (T ⟶ listProd A L)
  | [], _ => toUnit T
  | _ :: L, fs => lift (fs ⟨0, Nat.zero_lt_succ _⟩) (listLift L fun i ↦ fs i.succ)

/-- A tuple, followed by the `i`-th projection, is its `i`-th component. -/
@[reassoc (attr := simp)]
theorem listLift_listProj {T : C} :
    ∀ (L : List α) (fs : ∀ i : Fin L.length, T ⟶ A L[i]) (i : Fin L.length),
      listLift A L fs ≫ listProj A L i = fs i
  | [], _, i => i.elim0
  | _ :: _, _, ⟨0, _⟩ => lift_fst _ _
  | _ :: L, fs, ⟨i + 1, h⟩ => by
    exact (lift_snd_assoc _ _ _).trans
      (listLift_listProj L (fun i ↦ fs i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- Two morphisms into the product of a list are equal when all their projections are. -/
theorem listProd_hom_ext {T : C} :
    ∀ (L : List α) {f g : T ⟶ listProd A L},
      (∀ i, f ≫ listProj A L i = g ≫ listProj A L i) → f = g
  | [], _, _, _ => toUnit_unique _ _
  | _ :: L, _, _, h =>
    CartesianMonoidalCategory.hom_ext _ _ (h ⟨0, Nat.zero_lt_succ _⟩)
      (listProd_hom_ext L fun i ↦
        (Category.assoc _ _ _).trans ((h i.succ).trans (Category.assoc _ _ _).symm))

/-- The projection out of the product of a one-element list: `A a ⊗ 𝟙 → A a`. -/
def singleProj (a : α) : listProd A [a] ⟶ A a := fst _ _

/-- Precomposing a tuple precomposes each component. -/
theorem comp_listLift {T T' : C} (g : T' ⟶ T) (L : List α)
    (fs : ∀ i : Fin L.length, T ⟶ A L[i]) :
    g ≫ listLift A L fs = listLift A L fun i ↦ g ≫ fs i :=
  listProd_hom_ext A L fun i ↦ by simp only [Category.assoc, listLift_listProj]

/-- The tuple of all projections is the identity. -/
theorem listLift_listProj_self (L : List α) : listLift A L (listProj A L) = 𝟙 _ :=
  listProd_hom_ext A L fun i ↦ by simp only [listLift_listProj, Category.id_comp]

end ListProduct

/-! ## Single-variable morphisms of `Cart(S)` -/

namespace FreeCart

variable {S : CausalSignature.{u}} {X Y : FreeCart S}

/-- A **single term** `t : X → V`, as a morphism `X → [V]` of `Cart(S)`. -/
def termHom {V : S.Var} (t : Term S X.vars V) : X ⟶ of [V] :=
  fun j ↦ match j with
    | ⟨0, _⟩ => t

/-- The **projection onto one variable**: the morphism `X → [X_i]` that keeps the `i`-th
wire. -/
def varHom (X : FreeCart S) (i : Fin X.vars.length) : X ⟶ of [X.vars[i]] :=
  termHom (Term.var i)

/-- Two morphisms into a one-variable list are equal when their only terms are. -/
theorem hom_ext_single {V : S.Var} {f g : X ⟶ of [V]}
    (h : f ⟨0, Nat.zero_lt_one⟩ = g ⟨0, Nat.zero_lt_one⟩) : f = g :=
  hom_ext fun j ↦ match j with
    | ⟨0, _⟩ => h

/-- The `j`-th term of a morphism, as a morphism, is the morphism followed by the projection
onto the `j`-th variable. -/
theorem comp_varHom (f : X ⟶ Y) (j : Fin Y.vars.length) : f ≫ varHom Y j = termHom (f j) :=
  hom_ext_single rfl

/-- A box applied to a tuple of argument terms is the tuple followed by the box. -/
theorem termHom_box (V : S.Var) (h : ¬ S.IsInput V)
    (args : ∀ j : Fin (S.parents V).length, Term S X.vars (S.parents V)[j]) :
    termHom (Term.box V h args) = (args : X ⟶ of (S.parents V)) ≫ boxHom V h :=
  hom_ext_single rfl

end FreeCart

/-! ## Interpretations and the canonical functor -/

variable (S : CausalSignature.{u}) (C : Type w) [Category.{v} C] [CartesianMonoidalCategory C]

/-- An **interpretation of the signature** in a Cartesian monoidal category `C` (Definition 50,
Cartesian case): an object for each variable, and for each non-input variable `V` a morphism from
the product of the objects of its parents to the object of `V`. This is the data that the free
Cartesian category turns into a functor. -/
structure CartInterp where
  /-- The object of each variable. -/
  obj : S.Var → C
  /-- The morphism interpreting the box `c_V` of each non-input variable. -/
  mech : ∀ V, ¬ S.IsInput V → (listProd obj (S.parents V) ⟶ obj V)

variable {S C}

namespace CartInterp

variable (I : CartInterp S C)

/-- The **meaning of a term** in `C`: a leaf is a projection, and a box is the tuple of the
meanings of its arguments followed by the box's morphism. -/
def termMap {X : List S.Var} : {V : S.Var} → Term S X V → (listProd I.obj X ⟶ I.obj V)
  | _, .var i => listProj I.obj X i
  | _, .box V h args => listLift I.obj _ (fun j ↦ termMap (args j)) ≫ I.mech V h

/-- The meaning of a substituted term: first build the tuple of the substituted terms, then
apply the original term. -/
theorem termMap_subst {X Y : List S.Var} (σ : ∀ i : Fin X.length, Term S Y X[i])
    {V : S.Var} (t : Term S X V) :
    I.termMap (t.subst σ) = listLift I.obj X (fun i ↦ I.termMap (σ i)) ≫ I.termMap t := by
  induction t with
  | var i => exact (listLift_listProj I.obj X (fun i ↦ I.termMap (σ i)) i).symm
  | box V h args ih =>
    simp only [Term.subst_box, termMap, ih, ← Category.assoc, comp_listLift]

/-- **The canonical functor** `Cart(S) → C` of an interpretation. A list of variables goes to
the product of their objects. A tuple of terms goes to the tuple of their meanings. -/
abbrev functor : FreeCart S ⥤ C where
  obj X := listProd I.obj X.vars
  map f := listLift I.obj _ fun j ↦ I.termMap (f j)
  map_id X := listLift_listProj_self I.obj X.vars
  map_comp f g := by
    simp only [FreeCart.comp_apply, termMap_subst, comp_listLift]

/-- The canonical functor sends a list to the product of the objects of its variables. -/
@[simp] theorem functor_obj (X : FreeCart S) : I.functor.obj X = listProd I.obj X.vars := rfl

/-- **The canonical functor preserves tuples.** The image of `f : X → Y`, followed by the `j`-th
projection, is the meaning of the `j`-th term of `f`. So the image of a tuple is the tuple of
the images. -/
@[reassoc (attr := simp)]
theorem functor_map_comp_listProj {X Y : FreeCart S} (f : X ⟶ Y) (j : Fin Y.vars.length) :
    I.functor.map f ≫ listProj I.obj Y.vars j = I.termMap (f j) :=
  listLift_listProj _ _ _ _

/-- The image of a single term, followed by the projection out of `A V ⊗ 𝟙`, is the meaning of
the term. -/
theorem functor_map_termHom_fst {X : FreeCart S} {V : S.Var} (t : Term S X.vars V) :
    I.functor.map (FreeCart.termHom t) ≫ singleProj I.obj V = I.termMap t :=
  lift_fst _ _

/-- **The canonical functor preserves projections**: the projection onto the `i`-th variable
goes to the `i`-th projection of the product. -/
theorem functor_map_varHom_fst (X : FreeCart S) (i : Fin X.vars.length) :
    I.functor.map (FreeCart.varHom X i) ≫ singleProj I.obj X.vars[i] =
      listProj I.obj X.vars i :=
  I.functor_map_termHom_fst _

/-- **The canonical functor sends each box to its morphism.** -/
theorem functor_map_boxHom_fst (V : S.Var) (h : ¬ S.IsInput V) :
    I.functor.map (FreeCart.boxHom V h) ≫ singleProj I.obj V = I.mech V h := by
  refine (lift_fst _ _).trans ?_
  change listLift I.obj _ (listProj I.obj (S.parents V)) ≫ I.mech V h = I.mech V h
  rw [listLift_listProj_self, Category.id_comp]

/-! ## Uniqueness -/

section Unique

variable {I} (G : FreeCart S ⥤ C) (hobj : ∀ X, G.obj X = listProd I.obj X.vars)

/-- The morphisms of `G`, moved along the equalities `G.obj X = listProd X` so that they have
the same source and target as those of the canonical functor. -/
def conj {X Y : FreeCart S} (f : X ⟶ Y) : listProd I.obj X.vars ⟶ listProd I.obj Y.vars :=
  eqToHom (hobj X).symm ≫ G.map f ≫ eqToHom (hobj Y)

/-- Moving the morphisms of a functor along equalities of objects keeps composition. -/
theorem conj_comp {X Y Z : FreeCart S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conj G hobj (f ≫ g) = conj G hobj f ≫ conj G hobj g := by
  simp only [conj, G.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

variable
  (hvar : ∀ X i,
    conj G hobj (FreeCart.varHom X i) ≫ singleProj I.obj X.vars[i] = listProj I.obj X.vars i)
  (hbox : ∀ V h, conj G hobj (FreeCart.boxHom V h) ≫ singleProj I.obj V = I.mech V h)
include hvar hbox

/-- Under the uniqueness hypotheses, `G` agrees with the canonical functor on every single term.
The proof is by induction on the term: leaves by `hvar`, boxes by `hbox`. -/
theorem conj_termHom_fst {X : FreeCart S} {V : S.Var} (t : Term S X.vars V) :
    conj G hobj (FreeCart.termHom t) ≫ singleProj I.obj V = I.termMap t := by
  induction t with
  | var i => exact hvar X i
  | box V h args ih =>
    have hargs : conj G hobj (args : X ⟶ FreeCart.of (S.parents V)) =
        listLift I.obj _ fun j ↦ I.termMap (args j) :=
      listProd_hom_ext I.obj _ fun j ↦ by
        rw [listLift_listProj, ← ih j,
          ← FreeCart.comp_varHom (args : X ⟶ FreeCart.of (S.parents V)) j, conj_comp,
          Category.assoc]
        exact congrArg _ (hvar _ j).symm
    rw [FreeCart.termHom_box, conj_comp, Category.assoc, hbox, hargs]
    rfl

/-- Under the uniqueness hypotheses, `G` agrees with the canonical functor on every morphism,
after moving along the equalities of objects. -/
theorem conj_eq {X Y : FreeCart S} (f : X ⟶ Y) : conj G hobj f = I.functor.map f :=
  listProd_hom_ext I.obj _ fun j ↦ by
    refine Eq.trans ?_ (I.functor_map_comp_listProj f j).symm
    rw [← conj_termHom_fst G hobj hvar hbox,
      ← FreeCart.comp_varHom f j, conj_comp, Category.assoc, hvar]

/-- **The universal property of `Cart(S)`: uniqueness** (Definition 50, Cartesian case). Let
`G : Cart(S) → C` be a functor that

* sends each list of variables to the product of their objects (`hobj`, strictly);
* sends the projection onto the `i`-th variable of `X` to the `i`-th projection (`hvar`);
* sends each box `c_V` to the given morphism (`hbox`).

Then `G` is the canonical functor. Each hypothesis compares morphisms after moving across the
equalities `hobj` with `eqToHom` (the definition `conj`). Preserving tuples need not be assumed:
it follows from functoriality and `hvar`. -/
theorem functor_unique : G = I.functor :=
  CategoryTheory.Functor.ext hobj fun X Y f ↦ by
    rw [← conj_eq G hobj hvar hbox f, conj]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc,
      eqToHom_trans, Category.comp_id]

end Unique

/-- **Sanity check for `functor_unique`**: the canonical functor meets all its hypotheses, with
the equalities of objects holding by definition. So the hypotheses are consistent for every
interpretation. -/
theorem functor_unique_hypotheses :
    (∀ X i, conj (I := I) I.functor (fun _ ↦ rfl) (FreeCart.varHom X i) ≫ singleProj I.obj _ =
        listProj I.obj X.vars i) ∧
      ∀ V h, conj (I := I) I.functor (fun _ ↦ rfl) (FreeCart.boxHom V h) ≫ singleProj I.obj V =
        I.mech V h := by
  refine ⟨fun X i ↦ ?_, fun V h ↦ ?_⟩
  · simpa only [conj, eqToHom_refl, Category.id_comp, Category.comp_id] using
      I.functor_map_varHom_fst X i
  · simpa only [conj, eqToHom_refl, Category.id_comp, Category.comp_id] using
      I.functor_map_boxHom_fst V h

end CartInterp

end CompositionalAbstraction.Free
