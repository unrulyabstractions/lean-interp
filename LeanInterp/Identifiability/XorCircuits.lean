import LeanInterp.Identifiability.XorNetwork

/-!
# Question (i): the circuit is not unique (Méloux et al., Sections 1, 3 and Figure 2)

The where-then-what strategy first looks for a **perfect circuit**: a subgraph that, run on its
own, predicts the same bit as the full network on every input (zero circuit error, Definition 4).
The paper finds 85 perfect circuits in its trained XOR network (Figure 2).

Our network `xorNet` already has two. The **full circuit** keeps every edge. The **cut circuit**
drops the edge `k → g'`, whose weight is `-1`. Without it, `g'` becomes `relu(g)`, which takes the
value `2` on the input `(1, 1)`. The output logit there is `2 - 2 = 0` instead of `1 - 2 = -1`.
Both are below `1/2`, so the prediction does not change. Both circuits are perfect and they are
different subgraphs, so circuit error does not identify the circuit.

## Main declarations

* `fullCircuit`, `cutCircuit`: the two circuits.
* `fullCircuit_isPerfect`, `cutCircuit_isPerfect`: both have zero circuit error.
* `circuit_not_identifiable`: question (i) has the answer "no".
-/

namespace Identifiability

/-- The data of the XOR task: all four pairs of bits. -/
def xorData : Finset (Bool × Bool) := Finset.univ

/-- The output neuron of the XOR network. -/
def xorOut : Neuron := (3, 0)

/-- The neurons of the XOR network: layers `0` to `3`, with the widths `2, 2, 2, 1`. -/
def xorNodes : Set Neuron := {n | n.1 ≤ 3 ∧ n.2 < xorNet.width n.1}

/-- Every edge of the network's graph joins two neurons of the network. -/
theorem xorNet_edge_nodes {u v : Neuron} (h : xorNet.graph.edge u v) :
    u ∈ xorNodes ∧ v ∈ xorNodes := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨⟨by change v.1 ≤ 3 at h2; omega, h3⟩, h2, h4⟩

/-- The path `(0, 0) → (1, 0) → (2, 0) → (3, 0)` from the first input to the output, in any set of
edges that contains its three edges. -/
theorem xorNet_path {E : Set (Neuron × Neuron)} (h1 : ((0, 0), (1, 0)) ∈ E)
    (h2 : ((1, 0), (2, 0)) ∈ E) (h3 : ((2, 0), (3, 0)) ∈ E) :
    ∃ i o, xorNet.graph.isInput i ∧ xorNet.graph.isOutput o ∧
      Relation.TransGen (fun u v ↦ (u, v) ∈ E) i o := by
  refine ⟨(0, 0), (3, 0), by simp [MLP.graph], by simp [MLP.graph], ?_⟩
  exact .tail (.tail (.single h1) h2) h3

/-- **The full circuit**: every node and every edge of the network. -/
def fullCircuit : Circuit xorNet.graph where
  nodes := xorNodes
  edges := {e | xorNet.graph.edge e.1 e.2}
  edges_subset _ he := he
  edges_nodes _ he := xorNet_edge_nodes he
  has_path := xorNet_path (by simp [MLP.graph]) (by simp [MLP.graph])
    (by simp [MLP.graph])

/-- **The cut circuit**: every node, and every edge except `k → g'`, the edge from `(1, 1)` to
`(2, 0)`. -/
def cutCircuit : Circuit xorNet.graph where
  nodes := xorNodes
  edges := {e | xorNet.graph.edge e.1 e.2 ∧ e ≠ ((1, 1), (2, 0))}
  edges_subset _ he := he.1
  edges_nodes _ he := xorNet_edge_nodes he.1
  has_path := xorNet_path (by simp [MLP.graph]) (by simp [MLP.graph])
    (by simp [MLP.graph])

/-- The two circuits are different subgraphs: the cut circuit lacks the edge `k → g'`. -/
theorem fullCircuit_ne_cutCircuit : fullCircuit ≠ cutCircuit := by
  intro h
  have hmem : ((1, 1), (2, 0)) ∈ fullCircuit.edges := by simp [fullCircuit, MLP.graph]
  rw [h] at hmem
  exact hmem.2 rfl

/-- The output logit of the full circuit on the bits `(a, b)`. -/
theorem fullCircuit_output (a b : Bool) :
    xorNet.circuitState fullCircuit (bitInput (a, b)) xorOut =
      relu (relu ((if a then 1 else 0) + (if b then 1 else 0)) +
        -relu (-1 + ((if a then 1 else 0) + (if b then 1 else 0)))) +
      -2 * relu (relu (-1 + ((if a then 1 else 0) + (if b then 1 else 0)))) := by
  simp only [MLP.circuitState, xorOut, xorNet_stateWith_y, xorNet_stateWith_g',
    xorNet_stateWith_k', xorNet_stateWith_g, xorNet_stateWith_k, xorNet_stateWith_input]
  simp [fullCircuit, MLP.graph, bitInput]

/-- The output logit of the cut circuit on the bits `(a, b)`: `g'` no longer subtracts `k`. -/
theorem cutCircuit_output (a b : Bool) :
    xorNet.circuitState cutCircuit (bitInput (a, b)) xorOut =
      relu (relu ((if a then 1 else 0) + (if b then 1 else 0))) +
      -2 * relu (relu (-1 + ((if a then 1 else 0) + (if b then 1 else 0)))) := by
  simp only [MLP.circuitState, xorOut, xorNet_stateWith_y, xorNet_stateWith_g',
    xorNet_stateWith_k', xorNet_stateWith_g, xorNet_stateWith_k, xorNet_stateWith_input]
  simp [cutCircuit, MLP.graph, bitInput]

/-- A circuit is perfect for XOR when its prediction is `a xor b` on every pair of bits. -/
theorem isPerfectCircuit_of_predict {C : Circuit xorNet.graph}
    (h : ∀ a b : Bool, predict (xorNet.circuitState C (bitInput (a, b)) xorOut) = xor a b) :
    xorNet.IsPerfectCircuit xorData xorOut C := by
  rw [MLP.IsPerfectCircuit, xorData, circuitError_eq_zero_iff _ _ Finset.univ_nonempty]
  rintro ⟨a, b⟩ -
  rw [h, xorOut, xorNet_predict]

/-- **The full circuit is perfect**: it is the network itself. -/
theorem fullCircuit_isPerfect : xorNet.IsPerfectCircuit xorData xorOut fullCircuit := by
  refine isPerfectCircuit_of_predict fun a b ↦ ?_
  rw [fullCircuit_output]
  cases a <;> cases b <;> norm_num [relu, predict]

/-- **The cut circuit is perfect**: on `(1, 1)` its logit is `0` instead of `-1`, still below
`1/2`. -/
theorem cutCircuit_isPerfect : xorNet.IsPerfectCircuit xorData xorOut cutCircuit := by
  refine isPerfectCircuit_of_predict fun a b ↦ ?_
  rw [cutCircuit_output]
  cases a <;> cases b <;> norm_num [relu, predict]

/-- **Question (i): the circuit is not unique.** Zero circuit error does not identify the circuit
of the XOR network: the full circuit and the cut circuit both meet it. -/
theorem circuit_not_identifiable :
    ¬ Identifiable (xorNet.IsPerfectCircuit xorData xorOut) :=
  not_identifiable_iff.2
    ⟨_, _, fullCircuit_isPerfect, cutCircuit_isPerfect, fullCircuit_ne_cutCircuit⟩

end Identifiability
