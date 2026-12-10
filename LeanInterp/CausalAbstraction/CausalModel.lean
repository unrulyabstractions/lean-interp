import Mathlib

/-!
# Deterministic causal models (Geiger et al., Section 2.1)

This file sets up the basic objects of the paper.

A **signature** (Definition 2) is a set of variables together with a set of values for each
variable. In Lean we take the variables to be a type `V` and the values to be a family of types
`Val : V → Type`. Every later definition is generic in `V` and `Val`, so the same code covers
finite toy models, neural networks with real-valued neurons, and models with infinitely many
variables.

A **total setting** (Definition 3) gives every variable a value. A **partial setting** gives some
variables a value and leaves the others blank. We encode a partial setting as a function that
returns `some value` on the variables it sets and `none` elsewhere. Partial settings are the
syntax of hard interventions in `Intervention.lean`.

A **causal model** (Definition 5) gives each variable a mechanism: a function from total
settings to a value of that variable. A **solution** (Definition 8) is a total setting that
satisfies every equation `v X = F_X v`.

The paper does not draw a causal graph. It reads the graph off the mechanisms (Remark 6): `Y` is
a parent of `X` when changing `Y` alone can change the output of the mechanism of `X`. A model is
**acyclic** when the transitive closure of the parent relation is irreflexive.

## Main declarations

* `TotalSetting`, `PartialSetting`: Definition 3.
* `PartialSetting.restrict`, `TotalSetting.proj`: projection, Definition 4.
* `PartialSetting.overwrite`: fill a total setting with the values of a partial setting.
* `Mechanisms`, `CausalModel`: Definition 5.
* `CausalModel.solutions`: Definition 8.
* `CausalModel.IsParent`, `CausalModel.IsAcyclic`: Remark 6.
* `CausalModel.IsInput`, `CausalModel.IsOutput`: Remark 7.
-/

namespace CausalAbstraction

universe u v

variable {V : Type u} (Val : V → Type v)

/-! ## Settings (Definitions 3 and 4) -/

/-- A **total setting** assigns a value to every variable (Definition 3).
In the paper this is an element `v ∈ Val_V`. -/
abbrev TotalSetting := ∀ X, Val X

/-- A **partial setting** assigns a value to some of the variables (Definition 3).
The value `some x` at `X` means the setting fixes `X` to `x`. The value `none` means the
setting says nothing about `X`. The set of variables it fixes is its `support`. -/
def PartialSetting := ∀ X, Option (Val X)

variable {Val}

namespace PartialSetting

/-- A partial setting can be applied to a variable like a function. -/
instance : CoeFun (PartialSetting Val) (fun _ ↦ ∀ X, Option (Val X)) := ⟨id⟩

/-- Two partial settings are equal when they agree on every variable. -/
@[ext]
theorem ext {i j : PartialSetting Val} (h : ∀ X, i X = j X) : i = j := funext h

/-- The variables that a partial setting fixes. -/
def support (i : PartialSetting Val) : Set V := {X | (i X).isSome}

/-- A variable is in the support of a partial setting exactly when the setting fixes it. -/
theorem mem_support {i : PartialSetting Val} {X : V} : X ∈ i.support ↔ i X ≠ none := by
  simp [support, Option.isSome_iff_ne_none]

/-- The empty partial setting fixes nothing. -/
def empty : PartialSetting Val := fun _ ↦ none

/-- The partial setting that fixes the single variable `X` to the value `x`. -/
def single [DecidableEq V] (X : V) (x : Val X) : PartialSetting Val :=
  fun Y ↦ if h : Y = X then some (h ▸ x) else none

/-- A single assignment `X := x` fixes `X` to `x`. -/
@[simp] theorem single_same [DecidableEq V] (X : V) (x : Val X) : single X x X = some x := by
  simp [single]

/-- A single assignment `X := x` leaves every other variable unfixed. -/
@[simp] theorem single_ne [DecidableEq V] {X Y : V} (x : Val X) (h : Y ≠ X) :
    single X x Y = none := by
  simp [single, h]

/-- **Projection** of a partial setting onto a set of variables `S` (Definition 4): keep the
values on `S` and forget the rest. -/
noncomputable def restrict (S : Set V) (i : PartialSetting Val) : PartialSetting Val :=
  open Classical in fun X ↦ if X ∈ S then i X else none

/-- Overwrite the total setting `v` with the values fixed by `i`. Variables outside the support
of `i` keep their value from `v`. -/
def overwrite (i : PartialSetting Val) (v : TotalSetting Val) : TotalSetting Val :=
  fun X ↦ (i X).getD (v X)

/-- Overwriting with the empty partial setting changes nothing. -/
@[simp] theorem overwrite_empty (v : TotalSetting Val) :
    (empty : PartialSetting Val).overwrite v = v :=
  rfl

/-- A partial setting `i` **agrees with** a total setting `v` when every value that `i` fixes is
the value that `v` already has. -/
def AgreesWith (i : PartialSetting Val) (v : TotalSetting Val) : Prop :=
  ∀ X x, i X = some x → v X = x

/-- Overwriting a total setting with values it already has changes nothing. -/
theorem overwrite_eq_self {i : PartialSetting Val} {v : TotalSetting Val} (h : i.AgreesWith v) :
    i.overwrite v = v := by
  funext X
  unfold overwrite
  cases hX : i X with
  | none => rfl
  | some x => simpa using (h X x hX).symm

end PartialSetting

namespace TotalSetting

/-- View a total setting as a partial setting that fixes every variable. -/
def toPartial (v : TotalSetting Val) : PartialSetting Val := fun X ↦ some (v X)

/-- **Projection** of a total setting onto a set of variables `S` (Definition 4): the partial
setting that fixes the variables in `S` to their values in `v`. -/
noncomputable def proj (S : Set V) (v : TotalSetting Val) : PartialSetting Val :=
  v.toPartial.restrict S

/-- The projection of a total setting agrees with that setting. -/
theorem proj_agreesWith (S : Set V) (v : TotalSetting Val) : (proj S v).AgreesWith v := by
  intro X x h
  classical
  simp only [proj, PartialSetting.restrict, toPartial] at h
  split_ifs at h
  exact Option.some_injective _ h

end TotalSetting

/-! ## Causal models (Definition 5) -/

variable (Val) in
/-- A family of **mechanisms** (Definition 5): for each variable `X`, a function `F_X` from
total settings to values of `X`. The mechanism may in principle read every variable, including
`X` itself. -/
abbrev Mechanisms := ∀ X, TotalSetting Val → Val X

variable (Val) in
/-- A **deterministic causal model** (Definition 5) over the signature `(V, Val)`.
It is nothing more than a family of mechanisms. There is no explicit graph; the graph is induced
by which variables each mechanism actually reads (see `IsParent`). -/
@[ext]
structure CausalModel where
  /-- The mechanism `F_X` of each variable `X`. -/
  mech : Mechanisms Val

namespace CausalModel

variable (M : CausalModel Val)

/-- One synchronous update: apply every mechanism to the total setting `v`.
The paper writes this as `F_V(v)`. -/
def step (v : TotalSetting Val) : TotalSetting Val := fun X ↦ M.mech X v

/-- The **solutions** of a model (Definition 8): the total settings `v` that satisfy every
structural equation `v X = F_X(v)`. Equivalently, the fixed points of `step`.
The set may be empty or contain several settings. -/
def solutions : Set (TotalSetting Val) := {v | ∀ X, v X = M.mech X v}

/-- Definition 8: a solution is a total setting that every mechanism leaves unchanged. -/
theorem mem_solutions {v : TotalSetting Val} : v ∈ M.solutions ↔ ∀ X, v X = M.mech X v :=
  Iff.rfl

/-- A solution is a fixed point of the update map `step`. -/
theorem mem_solutions_iff_step {v : TotalSetting Val} : v ∈ M.solutions ↔ M.step v = v := by
  constructor
  · intro h; funext X; exact (h X).symm
  · intro h X; exact (congrFun h X).symm

/-! ## The induced causal graph (Remarks 6 and 7) -/

/-- `Y` is a **parent** of `X` (written `Y ≺ X` in Remark 6) when changing the value of `Y` alone,
with every other variable held fixed, can change the output of the mechanism of `X`. -/
def IsParent [DecidableEq V] (Y X : V) : Prop :=
  ∃ (v : TotalSetting Val) (y : Val Y), M.mech X (Function.update v Y y) ≠ M.mech X v

/-- A model is **acyclic** (Remark 6) when no variable is its own ancestor, that is, the
transitive closure `≺*` of the parent relation is irreflexive. -/
def IsAcyclic [DecidableEq V] : Prop :=
  ∀ X, ¬ Relation.TransGen M.IsParent X X

/-- An **input variable** (Remark 7) has no parents: its mechanism reads no other variable. -/
def IsInput [DecidableEq V] (X : V) : Prop := ∀ Y, ¬ M.IsParent Y X

/-- An **output variable** (Remark 7) has no children: no mechanism reads it. -/
def IsOutput [DecidableEq V] (X : V) : Prop := ∀ Y, ¬ M.IsParent X Y

/-- If a mechanism reads no variable at all, it is constant: every variable is a non-parent. -/
theorem isInput_of_const [DecidableEq V] {X : V} (c : Val X)
    (h : ∀ v, M.mech X v = c) : M.IsInput X := by
  rintro Y ⟨v, y, hne⟩
  exact hne (by rw [h, h])

end CausalModel

end CausalAbstraction
