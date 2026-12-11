import Mathlib

/-!
# Circuits and circuit error (Méloux et al., Section 2.2 and Section 2.3)

Méloux, Maniu, Portet and Peyrard ask whether mechanistic interpretability finds a unique
explanation of a network's behavior. An explanation has a "where" and a "what". The "where" is a
**circuit**: a part of the network's computational graph that carries the behavior.

A **computational graph** (Definition 1) has nodes, which are neurons, and directed edges, which
are connections. Some nodes are inputs and some are outputs. A **circuit** is a subgraph that
contains at least one path from an input node to an output node.

The **circuit error** (Definition 4) measures how often the circuit, run on its own, disagrees
with the full model. It is one minus the fraction of inputs on which the two agree. A circuit with
error zero is a **perfect circuit**: it reproduces the model on every input.

## Main declarations

* `CompGraph`: the computational graph `G = (V, E)` of Definition 1.
* `Circuit`: Definition 1.
* `circuitError`: Definition 4.
* `circuitError_eq_zero_iff`: error zero means agreement on every input.
-/

namespace Identifiability

/-! ## Computational graphs and circuits (Definition 1) -/

/-- The **computational graph** `G = (V, E)` of a neural network (Definition 1). The nodes are the
elements of `V`. The edge relation says which node feeds which. Two predicates mark the input
nodes and the output nodes. -/
structure CompGraph (V : Type*) where
  /-- `edge u v` holds when the graph has an edge (a connection) from `u` to `v`. -/
  edge : V → V → Prop
  /-- The input nodes of the network. -/
  isInput : V → Prop
  /-- The output nodes of the network. -/
  isOutput : V → Prop

variable {V : Type*}

/-- A **circuit** `S = (V_S, E_S)` of the graph `G` (Definition 1): a subgraph of `G` that
contains at least one path from an input node to an output node. -/
@[ext]
structure Circuit (G : CompGraph V) where
  /-- The nodes `V_S` of the circuit. -/
  nodes : Set V
  /-- The edges `E_S` of the circuit, as pairs `(source, target)`. -/
  edges : Set (V × V)
  /-- Every edge of the circuit is an edge of the graph. -/
  edges_subset : ∀ e ∈ edges, G.edge e.1 e.2
  /-- Every edge of the circuit joins two nodes of the circuit. -/
  edges_nodes : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2 ∈ nodes
  /-- The circuit contains a path from some input node to some output node. -/
  has_path : ∃ i o, G.isInput i ∧ G.isOutput o ∧
    Relation.TransGen (fun u v ↦ (u, v) ∈ edges) i o

/-! ## Circuit error (Definition 4) -/

section CircuitError

variable {X Y : Type*}

open Classical in
/-- The **circuit error** of Definition 4. Here `S` is the function computed by the circuit, `g`
the function computed by the full model, and `xs` the finite set of inputs. The error is
`1 - (1/|xs|) ∑_{x ∈ xs} 1[S(x) = g(x)]`, the fraction of inputs on which they disagree. -/
noncomputable def circuitError (S g : X → Y) (xs : Finset X) : ℝ :=
  1 - (1 / (xs.card : ℝ)) * ∑ x ∈ xs, if S x = g x then (1 : ℝ) else 0

open Classical in
/-- The number of inputs on which `S` and `g` agree is at most the number of inputs, with
equality exactly when they agree everywhere on `xs`. -/
theorem sum_agree_eq_card_iff (S g : X → Y) (xs : Finset X) :
    (∑ x ∈ xs, if S x = g x then (1 : ℝ) else 0) = xs.card ↔ ∀ x ∈ xs, S x = g x := by
  rw [Finset.sum_boole, Nat.cast_inj, Finset.card_filter_eq_iff]

/-- **Perfect circuits.** On a nonempty set of inputs, the circuit error is zero exactly when the
circuit agrees with the model on every input. The paper calls such a circuit perfect. -/
theorem circuitError_eq_zero_iff (S g : X → Y) {xs : Finset X} (hxs : xs.Nonempty) :
    circuitError S g xs = 0 ↔ ∀ x ∈ xs, S x = g x := by
  classical
  have hcard : (xs.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hxs.card_pos.ne'
  rw [← sum_agree_eq_card_iff, circuitError, sub_eq_zero, eq_comm, one_div,
    inv_mul_eq_one₀ hcard, eq_comm]

end CircuitError

end Identifiability
