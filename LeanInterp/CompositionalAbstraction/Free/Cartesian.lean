import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.List.Nodup

/-!
# The free Cartesian category on a causal signature (Section 6.2, Lemma 66 (4))

A causal model has one box per non-input variable: the mechanism `c_V : Pa(V) → V`. The
**signature** of the model lists these boxes. The paper builds three structure categories from a
signature: the free cd-category `CD(S)`, the free Markov category `Markov(S)` and the free
Cartesian category `Cart(S)` (Definition 50).

This file gives `Cart(S)` by its standard concrete presentation. In a Cartesian category every
morphism into a list `Y_1, ..., Y_n` is a tuple of morphisms into each `Y_j`. A morphism into one
variable, built only from the boxes, copying, discarding and swapping, is a **term**: a tree
whose leaves are input wires and whose nodes are boxes. So a morphism `X → Y` is a tuple of terms
over the variables of `X`, one for each `Y_j`, and composition substitutes terms for variables.
This is the clone of terms of the signature, the textbook presentation of the free Cartesian
category on a signature whose boxes each have one output.

What is proved here, on the nose for this presentation:

* the term model is a category (`FreeCart`), with substitution as composition;
* a morphism into a list is a tuple of terms, one per variable (`homEquivTerms`, true by
  definition), and the empty list is terminal (`homNilUnique`);
* the interpretation of the model's mechanisms in `Type` is a functor (`FreeCart.interp`) that
  sends each box `c_V` to the mechanism of `V` (`interp_box`);
* **Lemma 66 (4)**: from a list of input variables without repeats there is at most one
  morphism to any list (`FreeCart.hom_subsingleton`).

The Cartesian monoidal structure (the product `X ++ Y` with its projections and pairing, as a
Mathlib `CartesianMonoidalCategory`) is in `Free/CartesianMonoidal.lean`. The universal property
of `Cart(S)` among all Cartesian monoidal categories is in `Free/CartesianUniversal.lean` and
`Free/CartesianProducts.lean`. `Free/CartesianTypes.lean` shows that `interp` is, up to
isomorphism, the functor that this universal property gives. We use the term model as the
definition of `Cart(S)`.

The free cd- and Markov categories are given in `Free/Diagram.lean` by their morphisms, as term
graphs, with the same caveat: the term model serves as the definition.
-/

namespace CompositionalAbstraction.Free

open CategoryTheory

universe u

/-- The **signature of a causal model** (Section 6.2). Each variable `V` lists its parents
`Pa(V)`. A non-input variable has one box `c_V : Pa(V) → V`; an input variable has none. -/
structure CausalSignature where
  /-- The variables, which are the objects that generate the types. -/
  Var : Type u
  /-- The parents `Pa(V)` of each variable, as a list: the input wires of the box `c_V`. -/
  parents : Var → List Var
  /-- The input variables, which have no box. -/
  IsInput : Var → Prop

variable {S : CausalSignature.{u}}

/-- A **term** over the variables of a list `X`, with output type `V`: a tree built from the
boxes of the signature. A leaf `var i` is the `i`-th wire of `X`. A node `box V h args` is the box
`c_V` with each input wire `Pa(V)_j` fed by the term `args j`. Terms are the morphisms `X → V` of
the free Cartesian category into a single variable. -/
inductive Term (S : CausalSignature.{u}) (X : List S.Var) : S.Var → Type u
  /-- The `i`-th wire of `X`, unchanged. -/
  | var (i : Fin X.length) : Term S X X[i]
  /-- The box `c_V` of a non-input variable, applied to one term for each parent of `V`. -/
  | box (V : S.Var) (h : ¬ S.IsInput V)
      (args : ∀ j : Fin (S.parents V).length, Term S X (S.parents V)[j]) : Term S X V

namespace Term

variable {X Y Z : List S.Var}

/-- **Substitution**: replace each wire `X_i` of a term by a term `σ i` over `Y`. This is
composition in the free Cartesian category. -/
def subst (σ : ∀ i : Fin X.length, Term S Y X[i]) : {V : S.Var} → Term S X V → Term S Y V
  | _, var i => σ i
  | _, box V h args => box V h fun j ↦ subst σ (args j)

@[simp] theorem subst_var (σ : ∀ i : Fin X.length, Term S Y X[i]) (i : Fin X.length) :
    (var i).subst σ = σ i := rfl

@[simp] theorem subst_box (σ : ∀ i : Fin X.length, Term S Y X[i]) (V : S.Var)
    (h : ¬ S.IsInput V) (args : ∀ j : Fin (S.parents V).length, Term S X (S.parents V)[j]) :
    (box V h args).subst σ = box V h fun j ↦ (args j).subst σ := rfl

/-- Substituting each wire by itself changes nothing. -/
@[simp] theorem subst_var_self {V : S.Var} (t : Term S X V) : t.subst (fun i ↦ var i) = t := by
  induction t with
  | var i => rfl
  | box V h args ih => exact congrArg (box V h) (funext ih)

/-- Substituting twice is substituting once with the composed substitution. -/
theorem subst_subst (σ : ∀ i : Fin X.length, Term S Y X[i])
    (ρ : ∀ i : Fin Y.length, Term S Z Y[i]) {V : S.Var} (t : Term S X V) :
    (t.subst σ).subst ρ = t.subst fun i ↦ (σ i).subst ρ := by
  induction t with
  | var i => rfl
  | box V h args ih => exact congrArg (box V h) (funext ih)

end Term

/-- An object of the free Cartesian category `Cart(S)`: a list of variables, standing for the
product of their wires. -/
structure FreeCart (S : CausalSignature.{u}) where
  /-- Build an object from a list of variables. -/
  of ::
  /-- The variables of the object, in order. -/
  vars : List S.Var

namespace FreeCart

/-- **The free Cartesian category `Cart(S)`** (Definition 50, Cartesian case). A morphism
`X → Y` is a tuple of terms over `X`, one for each variable of `Y`. The identity keeps each wire;
composition substitutes. Intuition: a morphism is a circuit built from the boxes, where wires
may be copied and dropped freely, read off output by output. -/
instance category : Category (FreeCart S) where
  Hom X Y := ∀ j : Fin Y.vars.length, Term S X.vars Y.vars[j]
  id X := fun j ↦ Term.var j
  comp f g := fun j ↦ (g j).subst f
  id_comp f := funext fun j ↦ Term.subst_var_self (f j)
  comp_id _ := rfl
  assoc f g h := funext fun j ↦ (Term.subst_subst g f (h j)).symm

variable {X Y : FreeCart S}

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ j, f j = g j) : f = g := funext h

/-- **Morphisms into a list are tuples.** A morphism `X → Y_1 ... Y_n` is exactly one term
`X → Y_j` for each `j`. This is the step "it suffices to consider `n = 1`" in the proof of
Lemma 66 (4). It holds by definition of the morphisms; the product structure of `Cart(S)`
is not built here. -/
def homEquivTerms : (X ⟶ Y) ≃ ∀ j : Fin Y.vars.length, Term S X.vars Y.vars[j] :=
  Equiv.refl _

/-- **The empty list is terminal.** There is exactly one morphism into it: discard everything,
which is the empty tuple of terms. -/
instance homNilUnique : Unique (X ⟶ of []) where
  default := fun j ↦ j.elim0
  uniq _ := funext fun j ↦ j.elim0

/-- The box `c_V : Pa(V) → V` as a morphism of `Cart(S)`. -/
def boxHom (V : S.Var) (h : ¬ S.IsInput V) : of (S.parents V) ⟶ of [V] :=
  fun j ↦ match j with
    | ⟨0, _⟩ => (Term.box V h fun i ↦ Term.var i : Term S (S.parents V) V)

/-! ## Interpretation in `Type` -/

/-- **A model of the signature in `Type`**: a set of values for each variable, and for each
non-input variable a mechanism from the values of its parents. A deterministic causal model
gives one. -/
structure TypeModel (S : CausalSignature.{u}) where
  /-- The values of each variable. -/
  Val : S.Var → Type u
  /-- The mechanism of each non-input variable. -/
  mech : ∀ V, ¬ S.IsInput V → (∀ j : Fin (S.parents V).length, Val (S.parents V)[j]) → Val V

variable (M : TypeModel S)

/-- The values of a list of variables: one value for each position. -/
def TypeModel.obj (X : List S.Var) : Type u := ∀ i : Fin X.length, M.Val X[i]

/-- Evaluate a term at values of its input wires, running each box's mechanism. -/
def Term.eval {X : List S.Var} (x : M.obj X) : {V : S.Var} → Term S X V → M.Val V
  | _, .var i => x i
  | _, .box V h args => M.mech V h fun j ↦ Term.eval x (args j)

/-- Evaluation turns substitution into composition of functions. -/
theorem Term.eval_subst {X Y : List S.Var} (σ : ∀ i : Fin X.length, Term S Y X[i]) (y : M.obj Y)
    {V : S.Var} (t : Term S X V) :
    Term.eval M y (t.subst σ) = Term.eval M (fun i ↦ Term.eval M y (σ i)) t := by
  induction t with
  | var i => rfl
  | box V h args ih => exact congrArg (M.mech V h) (funext ih)

/-- **The interpretation functor** `⟦-⟧ : Cart(S) → Type` of a model: a list goes to the
product of its value sets, and a tuple of terms to the function that evaluates each term. -/
def interp : FreeCart S ⥤ Type u where
  obj X := M.obj X.vars
  map f := TypeCat.ofHom fun x j ↦ Term.eval M x (f j)
  map_id _ := rfl
  map_comp f g := by
    ext x
    exact funext fun j ↦ Term.eval_subst M f x (g j)

/-- The interpretation of a morphism evaluates each of its terms. -/
theorem interp_map_apply {X Y : FreeCart S} (f : X ⟶ Y) (x : M.obj X.vars) (j : Fin Y.vars.length) :
    (interp M).map f x j = Term.eval M x (f j) := rfl

/-- The interpretation sends the box `c_V` to the mechanism of `V`. -/
theorem interp_box (V : S.Var) (h : ¬ S.IsInput V) (x : M.obj (S.parents V)) :
    (interp M).map (boxHom V h) x ⟨0, by simp⟩ = M.mech V h x := rfl

/-! ## Lemma 66 (4) -/

/-- Two terms over a list of input variables without repeats are equal, even when their output
types are only known to be equal. A leaf names the unique position of its variable in `X`. A
node is a box, so its output is not an input, and so not a leaf of the other term. -/
theorem Term.heq_of_inputs {X : List S.Var} (hnd : X.Nodup) (hin : ∀ V ∈ X, S.IsInput V)
    {V : S.Var} (t : Term S X V) : ∀ {W : S.Var} (t' : Term S X W), V = W → HEq t t' := by
  induction t with
  | var i =>
    intro W t' hVW
    cases t' with
    | var i' =>
      have : i = i' := Fin.ext (hnd.getElem_inj_iff.1 hVW)
      subst this
      rfl
    | box W h' _ => exact absurd (hVW ▸ hin _ (List.getElem_mem _)) h'
  | box V h args ih =>
    intro W t' hVW
    cases t' with
    | var i' => exact absurd (hVW ▸ hin _ (List.getElem_mem _)) h
    | box W h' args' =>
      subst hVW
      exact heq_of_eq (congrArg (Term.box V h) (funext fun j ↦ eq_of_heq (ih j (args' j) rfl)))

/-- **Lemma 66 (4).** If `X` is a list of input variables with no repeats, there is at most one
morphism `X → Y` in `Cart(S)`. Intuition: an input has no box, so every wire of a morphism out of
inputs is forced: a box must produce each non-input variable, and a leaf each input. -/
theorem hom_subsingleton (X Y : FreeCart S) (hnd : X.vars.Nodup)
    (hin : ∀ V ∈ X.vars, S.IsInput V) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g ↦ funext fun j ↦ eq_of_heq (Term.heq_of_inputs hnd hin (f j) (g j) rfl)⟩

end FreeCart

end CompositionalAbstraction.Free
