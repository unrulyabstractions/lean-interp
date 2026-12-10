import Mathlib

/-!
# Structural causal models and interventions (Zhu, Garrido Mejia and Janzing, Section 3)

This file sets up the objects of Section 3 of the paper.

A **structural causal model** (Definition 1) has a space `X` of endogenous states and a space `N`
of exogenous noise values. Its **causal mechanism** `f : X → N → X` says how the state is computed
from itself and the noise. A **solution** for the noise `n` is a state `x` with `x = f x n`.
Cyclic models are allowed, so a solution need not exist and need not be unique. Assumption 1 asks
that it exists and is unique. The **solution function** `s : N → X` picks it.

An **intervention** (Definition 2) is a map `i : X → X`. It acts on a model by post-composition:
the new mechanism is `i ∘ f`. Shift interventions `x ↦ x + c` and do-interventions `x ↦ c` are the
two standard examples.

The paper takes `X` and `N` to be measurable product spaces and asks `f` to be measurable. No
result of the paper uses a measure, so we drop measurability: every result here holds for
arbitrary types. The product structure of `X` matters only for Assumption 2 and for
interventions on a subset of variables; `Block.lean` treats them.

## Main declarations

* `SCM`: Definition 1.
* `SCM.IsSolution`, `SCM.UniquelySolvable`: the equation `x = f(x, n)` and Assumption 1.
* `SCM.solution`: the solution function `s`.
* `SCM.intervene`: Definition 2, intervention by post-composition.
* `shiftIntervention`, `doIntervention`: the two examples after Definition 2.
-/

namespace ConstructiveAbstraction

universe u v

/-- A **structural causal model** without a measure (Definition 1). The type `X` holds the
endogenous states and `N` the exogenous noise values. The causal mechanism computes a new state
from a state and a noise value. A model is meaningful through its solutions, the states that the
mechanism leaves unchanged. -/
@[ext]
structure SCM (X : Type u) (N : Type v) where
  /-- The causal mechanism `f : X × N → X`. -/
  mechanism : X → N → X

namespace SCM

variable {X : Type u} {N : Type v} (M : SCM X N)

/-- The state `x` **solves** the model for the noise `n` when it satisfies the structural
equation `x = f(x, n)`. -/
def IsSolution (n : N) (x : X) : Prop := x = M.mechanism x n

/-- **Assumption 1 (unique solutions).** For every noise value, the structural equation has
exactly one solution. The paper imposes this on the micro model and on every intervened model it
considers. We state it for one model; later definitions ask for it on each intervened model they
use. -/
def UniquelySolvable : Prop := ∀ n, ∃! x, M.IsSolution n x

/-- The **solution function** `s : N → X`, `s(n) = f(s(n), n)`. We pick a solution by choice; it is
the solution whenever Assumption 1 holds (`solution_isSolution`, `eq_solution`). Outside
Assumption 1 its value carries no meaning. -/
noncomputable def solution [Nonempty X] (n : N) : X := Classical.epsilon (M.IsSolution n)

variable {M}

/-- If the structural equation has a solution for the noise `n`, then `s(n)` is one. -/
theorem solution_isSolution_of_exists [Nonempty X] {n : N} (h : ∃ x, M.IsSolution n x) :
    M.IsSolution n (M.solution n) :=
  Classical.epsilon_spec h

/-- Under Assumption 1, `s(n)` solves the structural equation. -/
theorem solution_isSolution [Nonempty X] (h : M.UniquelySolvable) (n : N) :
    M.IsSolution n (M.solution n) :=
  solution_isSolution_of_exists (h n).exists

/-- Under Assumption 1, `s(n)` satisfies `s(n) = f(s(n), n)`. -/
theorem solution_eq_mechanism [Nonempty X] (h : M.UniquelySolvable) (n : N) :
    M.solution n = M.mechanism (M.solution n) n :=
  solution_isSolution h n

/-- If the structural equation for the noise `n` has at most one solution, then every solution
is `s(n)`. -/
theorem eq_solution_of_subsingleton [Nonempty X] {n : N}
    (h : ∀ x y, M.IsSolution n x → M.IsSolution n y → x = y) {x : X} (hx : M.IsSolution n x) :
    x = M.solution n :=
  h x _ hx (solution_isSolution_of_exists ⟨x, hx⟩)

/-- Under Assumption 1, every solution for the noise `n` is `s(n)`. -/
theorem eq_solution [Nonempty X] (h : M.UniquelySolvable) {n : N} {x : X}
    (hx : M.IsSolution n x) : x = M.solution n :=
  (h n).unique hx (solution_isSolution h n)

variable (M)

/-! ## Interventions (Definition 2) -/

/-- **Definition 2 (intervention).** The intervention `i : X → X` post-composes the mechanism:
the intervened structural equation is `x = i(f(x, n))`. The identity map is no intervention. -/
def intervene (i : X → X) : SCM X N := ⟨fun x n ↦ i (M.mechanism x n)⟩

/-- The intervened mechanism is `i ∘ f`. -/
@[simp] theorem intervene_mechanism (i : X → X) (x : X) (n : N) :
    (M.intervene i).mechanism x n = i (M.mechanism x n) := rfl

/-- The identity intervention leaves the model unchanged. -/
@[simp] theorem intervene_id : M.intervene id = M := rfl

/-- Intervening with `i` and then with `j` is intervening with `j ∘ i`. -/
theorem intervene_intervene (i j : X → X) : (M.intervene i).intervene j = M.intervene (j ∘ i) :=
  rfl

/-- A state solves the intervened model for `n` exactly when `x = i(f(x, n))`. -/
theorem isSolution_intervene {i : X → X} {n : N} {x : X} :
    (M.intervene i).IsSolution n x ↔ x = i (M.mechanism x n) :=
  Iff.rfl

end SCM

/-- A **shift intervention** `x ↦ x + c` (the example after Definition 2). -/
def shiftIntervention {X : Type u} [Add X] (c : X) : X → X := fun x ↦ x + c

/-- A **do-intervention** `x ↦ c` (the example after Definition 2). It sets the state to `c`
whatever the mechanism computes. -/
def doIntervention {X : Type u} (c : X) : X → X := fun _ ↦ c

/-- A shift intervention adds its constant. -/
@[simp] theorem shiftIntervention_apply {X : Type u} [Add X] (c x : X) :
    shiftIntervention c x = x + c := rfl

/-- The shift by zero is no intervention. -/
@[simp] theorem shiftIntervention_zero {X : Type u} [AddZeroClass X] :
    shiftIntervention (0 : X) = id :=
  funext add_zero

/-- A do-intervention returns its constant. -/
@[simp] theorem doIntervention_apply {X : Type u} (c x : X) : doIntervention c x = c := rfl

/-- The only solution of a model under the do-intervention `x ↦ c` is `c` itself: the structural
equation becomes `x = c`. -/
theorem SCM.isSolution_doIntervention {X : Type u} {N : Type v} (M : SCM X N) (c : X) (n : N)
    (x : X) : (M.intervene (doIntervention c)).IsSolution n x ↔ x = c :=
  Iff.rfl

end ConstructiveAbstraction
