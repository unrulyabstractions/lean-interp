import Mathlib

/-!
# Algorithms as acyclic causal models (Sutter et al., Section 2.1 and Appendix B)

Sutter, Minder, Hofmann and Pimentel, *The Non-Linear Representation Dilemma* (NeurIPS 2025),
represent a hypothesis about how a task `T : X → Y` is solved as an **algorithm**: a
deterministic causal model on a directed acyclic graph. Its nodes split into input nodes, inner
nodes and the output node. The input nodes hold the input `x`. Every other node computes its value
from the values of its parents (Equation 1).

We encode the inputs as one argument `x : X` that every mechanism may read. The inner nodes form a
type `Node` with a value type `Val η` for each node. The acyclic graph is a well-founded relation
`prec`: the mechanism of `η` reads only `x` and the nodes `η' ≺ η`. The output node reads `x` and
the inner nodes, and takes values in `Y`.

The paper's **intervened nodes** `η_int = η_inner ∪ η_y` are the inner nodes and the output node.
We index them by `Option Node`: `some η` is an inner node and `none` is the output node. An
**intervention** (Equation 2) fixes some of these nodes to constants. Running the algorithm on an
input under an intervention computes the nodes in the order of the graph and skips the mechanism
of every fixed node, exactly as the pseudo-code of Appendix B (Figure 5) does.

## Main declarations

* `Algorithm`: an algorithm, Section 2.1.
* `IntVal`, `AlgIntervention`: the value of an intervened node and an intervention on `η_int`.
* `Algorithm.runNodes`, `Algorithm.state`, `Algorithm.output`: `f_A^{:η}(x, I_A)` and
  `f_A(x, I_A)` of Equations (1) and (2), Appendix B.
* `Algorithm.runNodes_eq`: the structural equations hold (Equation 2).
* `Algorithm.runNodes_of_fix_self`: fixing nodes to the values they already take changes nothing.
-/

namespace NonLinearRepresentation

variable {X Y Node : Type} {Val : Node → Type}

/-- An **algorithm** (Section 2.1): a deterministic acyclic causal model that maps inputs `x : X`
to outputs `y : Y`. The inner nodes are the type `Node`, and node `η` holds values in `Val η`.
The order `prec` is the graph: `prec η' η` means that `η'` comes before `η`. -/
structure Algorithm (X Y Node : Type) (Val : Node → Type) where
  /-- The graph of the algorithm: `prec η' η` says that `η'` is computed before `η`. -/
  prec : Node → Node → Prop
  /-- The graph is acyclic: the order `prec` is well-founded. -/
  wf : WellFounded prec
  /-- The mechanism `f_A^η` of inner node `η`. It reads the input and the earlier nodes. -/
  mech : (η : Node) → X → ((η' : Node) → prec η' η → Val η') → Val η
  /-- The mechanism of the output node `η_y`. It reads the input and every inner node. -/
  out : X → ((η : Node) → Val η) → Y

/-- The values of the intervened nodes `η_int`: the output node `none` holds an output `y : Y`,
and the inner node `some η` holds a value in `Val η`. -/
abbrev IntVal (Y : Type) (Val : Node → Type) : Option Node → Type
  | none => Y
  | some η => Val η

/-- An **intervention** on the algorithm (Equation 2): it fixes some intervened nodes to constants.
`I o = some c` fixes node `o` to `c`, and `I o = none` leaves node `o` alone. The intervention that
fixes nothing is the run without interventions. -/
abbrev AlgIntervention (Y : Type) (Val : Node → Type) := (o : Option Node) → Option (IntVal Y Val o)

/-- A full assignment of values to the intervened nodes: the space `N` of algorithm states. -/
abbrev AlgState (Y : Type) (Val : Node → Type) := (o : Option Node) → IntVal Y Val o

/-- The intervention that fixes nothing. -/
def AlgIntervention.none : AlgIntervention Y Val := fun _ ↦ Option.none

namespace Algorithm

variable (A : Algorithm X Y Node Val)

/-- The value of every inner node when `A` runs on input `x` under intervention `I`. This is
`f_A^{:η}(x, I)` of Section 2.1. Each fixed node takes its fixed value. Each other node applies its
mechanism to the values of the earlier nodes, in the order of the graph (Appendix B). -/
noncomputable def runNodes (x : X) (I : AlgIntervention Y Val) : (η : Node) → Val η :=
  A.wf.fix (C := Val) fun η rec ↦ (I (some η)).getD (A.mech η x rec)

/-- The structural equations (Equation 2): a fixed node takes its fixed value, and every other node
equals its mechanism applied to the earlier nodes. -/
theorem runNodes_eq (x : X) (I : AlgIntervention Y Val) (η : Node) :
    A.runNodes x I η = (I (some η)).getD (A.mech η x fun η' _ ↦ A.runNodes x I η') := by
  exact WellFounded.fix_eq _ _ _

/-- The full state of the algorithm on input `x` under intervention `I`: the values of all inner
nodes and of the output node. This is `f_A^{:η_int}(x, I)` of Equation (6). -/
noncomputable def state (x : X) (I : AlgIntervention Y Val) : AlgState Y Val
  | none => (I none).getD (A.out x (A.runNodes x I))
  | some η => A.runNodes x I η

/-- The output `f_A(x, I)` of the algorithm under an intervention (Equation 2). -/
noncomputable def output (x : X) (I : AlgIntervention Y Val) : Y := A.state x I none

/-- The output of the algorithm without interventions, `f_A(x)` of Equation (1). -/
noncomputable def compute (x : X) : Y := A.output x AlgIntervention.none

/-- On an inner node, the full state is the value computed by `runNodes`. -/
@[simp] theorem state_some (x : X) (I : AlgIntervention Y Val) (η : Node) :
    A.state x I (some η) = A.runNodes x I η := rfl

/-- On the output node, the full state is the fixed output, or the output mechanism. -/
theorem state_none (x : X) (I : AlgIntervention Y Val) :
    A.state x I none = (I none).getD (A.out x (A.runNodes x I)) := rfl

/-- A node that the intervention leaves alone equals its mechanism applied to the earlier nodes. -/
theorem runNodes_of_none {x : X} {I : AlgIntervention Y Val} {η : Node} (h : I (some η) = none) :
    A.runNodes x I η = A.mech η x fun η' _ ↦ A.runNodes x I η' := by
  rw [runNodes_eq, h]
  rfl

/-- A node that the intervention fixes takes its fixed value. -/
theorem runNodes_of_some {x : X} {I : AlgIntervention Y Val} {η : Node} {c : Val η}
    (h : I (some η) = some c) : A.runNodes x I η = c := by
  rw [runNodes_eq, h]
  rfl

/-- **Fixing nodes to the values they already take changes nothing.** Suppose that on every inner
node the intervention `J` either agrees with `I` or fixes the node to the value it takes under `I`.
Then the two runs give every inner node the same value. -/
theorem runNodes_of_fix_self {x : X} {I J : AlgIntervention Y Val}
    (h : ∀ η, J (some η) = I (some η) ∨ J (some η) = some (A.runNodes x I η)) :
    A.runNodes x J = A.runNodes x I := by
  funext η
  induction η using A.wf.induction with
  | _ η ih =>
    rcases h η with hη | hη
    · have hmech : (fun η' (_ : A.prec η' η) ↦ A.runNodes x J η') =
          fun η' _ ↦ A.runNodes x I η' := by
        funext η' hη'
        exact ih η' hη'
      rw [runNodes_eq, hη, hmech, ← runNodes_eq]
    · exact A.runNodes_of_some hη

end Algorithm

end NonLinearRepresentation
