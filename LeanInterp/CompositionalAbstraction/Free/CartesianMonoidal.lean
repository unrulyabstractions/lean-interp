import LeanInterp.CompositionalAbstraction.Free.Cartesian
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# `Cart(S)` is a Cartesian monoidal category (Definition 50, Cartesian case)

The free Cartesian category `Cart(S)` of `Free/Cartesian.lean` is the clone of terms of a causal
signature. This file shows that it is Cartesian, as a Mathlib `CartesianMonoidalCategory`.

* The product of two lists of variables `X` and `Y` is their concatenation `X ++ Y`.
* The unit is the empty list, which is terminal.
* The first projection `X ++ Y → X` keeps the wires of `X`: its `i`-th term is the leaf at
  position `i` of `X ++ Y`. The second projection keeps the wires of `Y`, at positions shifted
  by the length of `X`.
* The pairing of `f : T → X` and `g : T → Y` lists the terms of `f`, then the terms of `g`.

The only friction is in the types: the variable at position `i` of `X ++ Y` equals `X[i]`, but
only by a proof. A small helper `Term.cast` moves a term along such an equality.

Main declarations: `Term.cast`, `FreeCart.appendFst`, `FreeCart.appendSnd`,
`FreeCart.appendLift`, the instance `FreeCart.cartesianMonoidal`, and the lemmas `tensorObj_vars`,
`fst_eq`, `snd_eq`, `lift_eq` that say what the Mathlib structure is on the nose.
-/

namespace CompositionalAbstraction.Free

open CategoryTheory Limits MonoidalCategory

universe u

variable {S : CausalSignature.{u}}

namespace Term

variable {X Y : List S.Var}

/-- Retype a term along an equality of its output variables. A term `X → V` is also a term
`X → W` when `V = W`. We need this because the variable at a position of `X ++ Y` equals the
variable at the matching position of `X` or `Y` only by a proof. -/
def cast {V W : S.Var} (h : V = W) (t : Term S X V) : Term S X W := h ▸ t

/-- Casting along an equality `V = V` does nothing. -/
@[simp] theorem cast_self {V : S.Var} (h : V = V) (t : Term S X V) : t.cast h = t := rfl

/-- Two casts in a row are one cast. -/
@[simp] theorem cast_cast {V W Z : S.Var} (h₁ : V = W) (h₂ : W = Z) (t : Term S X V) :
    (t.cast h₁).cast h₂ = t.cast (h₁.trans h₂) := by
  subst h₁ h₂
  rfl

/-- Substitution commutes with casting: the cast only changes the type of the output. -/
@[simp] theorem subst_cast (σ : ∀ i : Fin X.length, Term S Y X[i]) {V W : S.Var} (h : V = W)
    (t : Term S X V) : (t.cast h).subst σ = (t.subst σ).cast h := by
  subst h
  rfl

/-- A cast can be moved to the other side of an equation, reversing its direction. -/
theorem cast_eq_iff {V W : S.Var} (h : V = W) (t : Term S X V) (t' : Term S X W) :
    t.cast h = t' ↔ t = t'.cast h.symm := by
  subst h
  rfl

/-- Picking the term at two equal positions of a family gives the same term, after casting both
to a common output variable. -/
theorem cast_congr_index {n : ℕ} {V : Fin n → S.Var} {W : S.Var} (g : ∀ j, Term S X (V j))
    {j j' : Fin n} (e : j = j') (h : V j = W) (h' : V j' = W) :
    (g j).cast h = (g j').cast h' := by
  subst e
  rfl

end Term

namespace FreeCart

variable {T X Y Z : FreeCart S}

/-- Composition in `Cart(S)` substitutes: the `j`-th term of `f ≫ g` is the `j`-th term of `g`
with the terms of `f` put in for its wires. -/
@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (j : Fin Z.vars.length) :
    (f ≫ g) j = (g j).subst f := rfl

/-- The identity of `Cart(S)` has the leaf `j` as its `j`-th term. -/
@[simp] theorem id_apply (j : Fin X.vars.length) : (𝟙 X : X ⟶ X) j = Term.var j := rfl

/-! ## Positions in a concatenation -/

/-- The position in `X ++ Y` of the `i`-th variable of `X`. -/
def leftPos (X Y : List S.Var) (i : Fin X.length) : Fin (X ++ Y).length :=
  ⟨i, by rw [List.length_append]; omega⟩

/-- The position in `X ++ Y` of the `j`-th variable of `Y`: shifted by the length of `X`. -/
def rightPos (X Y : List S.Var) (j : Fin Y.length) : Fin (X ++ Y).length :=
  ⟨X.length + j, by rw [List.length_append]; omega⟩

/-- The variable at a left position of `X ++ Y` is the matching variable of `X`. -/
theorem getElem_leftPos (X Y : List S.Var) (i : Fin X.length) :
    (X ++ Y)[leftPos X Y i] = X[i] :=
  List.getElem_append_left i.isLt

/-- The variable at a right position of `X ++ Y` is the matching variable of `Y`. -/
theorem getElem_rightPos (X Y : List S.Var) (j : Fin Y.length) :
    (X ++ Y)[rightPos X Y j] = Y[j] := by
  simp [rightPos]

/-! ## Projections and pairing -/

/-- **The first projection** `X ++ Y → X`: the `i`-th output is the wire at position `i`. -/
def appendFst (X Y : FreeCart S) : of (X.vars ++ Y.vars) ⟶ X :=
  fun i ↦ (Term.var (leftPos X.vars Y.vars i)).cast (getElem_leftPos _ _ i)

/-- **The second projection** `X ++ Y → Y`: the `j`-th output is the wire at position
`length X + j`. -/
def appendSnd (X Y : FreeCart S) : of (X.vars ++ Y.vars) ⟶ Y :=
  fun j ↦ (Term.var (rightPos X.vars Y.vars j)).cast (getElem_rightPos _ _ j)

/-- **The pairing** of `f : T → X` and `g : T → Y`: the terms of `f`, then the terms of `g`. -/
def appendLift (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ of (X.vars ++ Y.vars) :=
  fun k ↦
    if h : k.val < X.vars.length then
      (f ⟨k, h⟩).cast (List.getElem_append_left h).symm
    else
      (g ⟨k - X.vars.length, by have := k.isLt; simp at this; omega⟩).cast
        (List.getElem_append_right (by omega)).symm

/-- The pairing at a left position is the matching term of `f`. -/
theorem appendLift_leftPos (f : T ⟶ X) (g : T ⟶ Y) (i : Fin X.vars.length) :
    appendLift f g (leftPos X.vars Y.vars i) = (f i).cast (getElem_leftPos _ _ i).symm :=
  dite_eq_left i.isLt

/-- The pairing at a right position is the matching term of `g`. -/
theorem appendLift_rightPos (f : T ⟶ X) (g : T ⟶ Y) (j : Fin Y.vars.length) :
    appendLift f g (rightPos X.vars Y.vars j) = (g j).cast (getElem_rightPos _ _ j).symm := by
  have hj : ¬ (rightPos X.vars Y.vars j).val < X.vars.length := by simp [rightPos]
  rw [appendLift, dite_eq_right hj]
  exact Term.cast_congr_index g (Fin.ext (by simp [rightPos])) _ _

/-- Pairing, then the first projection, gives back `f`. -/
theorem appendLift_fst (f : T ⟶ X) (g : T ⟶ Y) : appendLift f g ≫ appendFst X Y = f := by
  ext i
  simp only [comp_apply, appendFst, Term.subst_cast, Term.subst_var, appendLift_leftPos,
    Term.cast_cast, Term.cast_self]

/-- Pairing, then the second projection, gives back `g`. -/
theorem appendLift_snd (f : T ⟶ X) (g : T ⟶ Y) : appendLift f g ≫ appendSnd X Y = g := by
  ext j
  simp only [comp_apply, appendSnd, Term.subst_cast, Term.subst_var, appendLift_rightPos,
    Term.cast_cast, Term.cast_self]

/-- A morphism into `X ++ Y` is the pairing of its two projections. Every position of `X ++ Y`
is a left position or a right position, and the two projections read off the terms there. -/
theorem appendLift_unique (m : T ⟶ of (X.vars ++ Y.vars)) :
    m = appendLift (m ≫ appendFst X Y) (m ≫ appendSnd X Y) := by
  ext k
  simp only [appendLift, comp_apply, appendFst, appendSnd, Term.subst_cast, Term.subst_var,
    Term.cast_cast]
  split_ifs with h
  · rfl
  · have hk : k = rightPos X.vars Y.vars ⟨k - X.vars.length, by
        have := k.isLt; simp at this; omega⟩ :=
      Fin.ext (by simp [rightPos]; omega)
    exact Term.cast_congr_index m hk rfl _

/-! ## The Cartesian monoidal structure -/

/-- The empty list with its empty cone is a limit of the empty diagram: it is terminal. -/
def terminalCone : LimitCone (Functor.empty.{0} (FreeCart S)) where
  cone := asEmptyCone (of [])
  isLimit := IsTerminal.ofUniqueHom (fun _ ↦ default) fun _ _ ↦ Subsingleton.elim _ _

/-- The concatenation `X ++ Y` with its two projections is a product of `X` and `Y`. -/
def productCone (X Y : FreeCart S) : LimitCone (pair X Y) where
  cone := BinaryFan.mk (appendFst X Y) (appendSnd X Y)
  isLimit := BinaryFan.IsLimit.mk _ (fun f g ↦ appendLift f g) appendLift_fst appendLift_snd
    fun _ _ m hf hg ↦ by rw [appendLift_unique m]; exact congrArg₂ appendLift hf hg

/-- **`Cart(S)` is a Cartesian monoidal category** (Definition 50, Cartesian case). The product
is concatenation of lists, the unit is the empty list, and the projections and pairing are those
above. -/
instance cartesianMonoidal : CartesianMonoidalCategory (FreeCart S) :=
  .ofChosenFiniteProducts terminalCone productCone

/-- The tensor product of `Cart(S)` concatenates the lists of variables. -/
@[simp] theorem tensorObj_vars (X Y : FreeCart S) : (X ⊗ Y).vars = X.vars ++ Y.vars := rfl

/-- The tensor unit of `Cart(S)` is the empty list. -/
@[simp] theorem tensorUnit_vars : (𝟙_ (FreeCart S)).vars = [] := rfl

/-- The first projection of the Cartesian structure is `appendFst`. -/
theorem fst_eq (X Y : FreeCart S) : CartesianMonoidalCategory.fst X Y = appendFst X Y := rfl

/-- The second projection of the Cartesian structure is `appendSnd`. -/
theorem snd_eq (X Y : FreeCart S) : CartesianMonoidalCategory.snd X Y = appendSnd X Y := rfl

/-- The pairing of the Cartesian structure is `appendLift`. -/
theorem lift_eq (f : T ⟶ X) (g : T ⟶ Y) : CartesianMonoidalCategory.lift f g = appendLift f g :=
  rfl

end FreeCart

end CompositionalAbstraction.Free
