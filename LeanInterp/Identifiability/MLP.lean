import LeanInterp.Identifiability.Circuit

/-!
# Multi-layer perceptrons, their circuits and their interventions (Méloux et al., Sections 3, 4)

The paper's experiments use small **multi-layer perceptrons** (MLPs). An MLP has layers
`0, 1, …, depth`. Layer `0` holds the inputs. Each neuron of layer `l + 1` adds a bias to a
weighted sum of the neurons of layer `l` and applies an activation function, such as the ReLU.
We name a neuron by its layer and its position in the layer, as the paper does ("Neuron (1, 2)").

Two operations on an MLP matter for interpretability.

* **Running a circuit.** The paper runs a circuit "as if it were a standalone neural network,
  effectively removing from the computation each node and edge that is not part of the circuit"
  (Section 3). We read this as: a connection outside the circuit contributes nothing to the
  weighted sum. Biases stay. A node outside the circuit has no circuit edges, so nothing reads it.
* **Intervening.** An intervention forces some neurons to given values (Appendix A,
  "Notation (Intervention)"). Later layers read the forced values.

The function `MLP.layer` does both at once: it runs the network with a set of kept edges and a
partial assignment of forced values.

## Main declarations

* `MLP`, `Neuron`: the networks of the experiments.
* `MLP.graph`: the computational graph of Definition 1.
* `MLP.layer`, `MLP.state`: run the network with kept edges and forced values.
* `MLP.circuitState`: run a circuit as a standalone network.
* `relu`, `predict`: the ReLU and the read-out of a single logit as a bit.
-/

namespace Identifiability

/-- A **neuron** of a layered network, named by its layer and its position in the layer. The
paper writes "Neuron (1, 2)" for the neuron at position `2` of layer `1`. -/
abbrev Neuron := ℕ × ℕ

/-- A **multi-layer perceptron**. Layer `0` holds the inputs and layer `depth` the outputs. The
neuron at position `i` of layer `l + 1` computes `act l (bias l i + ∑_j weight l i j · h_j)`,
where `h_j` runs over the neurons of layer `l`. -/
structure MLP where
  /-- The number of weight layers. The neuron layers are `0, …, depth`. -/
  depth : ℕ
  /-- The number of neurons in each layer. -/
  width : ℕ → ℕ
  /-- `weight l i j` is the weight of the connection from neuron `(l, j)` to neuron `(l + 1, i)`. -/
  weight : ℕ → ℕ → ℕ → ℝ
  /-- `bias l i` is the bias of neuron `(l + 1, i)`. -/
  bias : ℕ → ℕ → ℝ
  /-- `act l` is the activation function of layer `l + 1`. -/
  act : ℕ → ℝ → ℝ

namespace MLP

variable (N : MLP)

/-- The **computational graph** of an MLP (Definition 1). There is an edge from every neuron of
layer `l` to every neuron of layer `l + 1`. The inputs are the neurons of layer `0` and the
outputs are the neurons of the last layer. -/
def graph : CompGraph Neuron where
  edge u v := v.1 = u.1 + 1 ∧ v.1 ≤ N.depth ∧ u.2 < N.width u.1 ∧ v.2 < N.width v.1
  isInput u := u.1 = 0 ∧ u.2 < N.width 0
  isOutput u := u.1 = N.depth ∧ u.2 < N.width N.depth

open Classical in
/-- **Running the network.** `N.layer keep forced x l i` is the value of neuron `(l, i)` on the
input `x`, when only the connections `u → v` with `keep u v` are used and every neuron `n` with
`forced n = some a` is forced to the value `a`. An input neuron that is not forced reads `x`. -/
noncomputable def layer (keep : Neuron → Neuron → Prop) (forced : Neuron → Option ℝ)
    (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => (forced (0, i)).getD (x i)
  | l + 1, i => (forced (l + 1, i)).getD (N.act l (N.bias l i +
      ∑ j ∈ Finset.range (N.width l),
        if keep (l, j) (l + 1, i) then N.weight l i j * layer keep forced x l j else 0))

/-- The activations of every neuron when the network runs with the kept connections `keep`, the
forced values `forced` and the input `x`. -/
noncomputable def stateWith (keep : Neuron → Neuron → Prop) (forced : Neuron → Option ℝ)
    (x : ℕ → ℝ) : Neuron → ℝ :=
  fun n ↦ N.layer keep forced x n.1 n.2

/-- The activations of the full network, with every connection kept, under the forced values
`forced` (Appendix A: `N_{V_j ← v_j}` run on `x`). -/
noncomputable def state (forced : Neuron → Option ℝ) (x : ℕ → ℝ) : Neuron → ℝ :=
  N.stateWith (fun _ _ ↦ True) forced x

/-- **Running a circuit as a standalone network** (Section 3): keep only the circuit's edges, force
nothing. -/
noncomputable def circuitState (C : Circuit N.graph) (x : ℕ → ℝ) : Neuron → ℝ :=
  N.stateWith (fun u v ↦ (u, v) ∈ C.edges) (fun _ ↦ none) x

end MLP

/-! ## Activations and read-outs -/

/-- The **ReLU** activation `z ↦ max z 0`. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

/-- The **prediction** of a single logit: the bit `1` when the logit exceeds `1/2`. The paper
trains a single logit towards the targets `0` and `1` and rounds it (Section 3). -/
noncomputable def predict (z : ℝ) : Bool := decide ((1 : ℝ) / 2 < z)

/-- The input vector of a pair of bits: input neuron `0` holds the first bit and input neuron `1`
the second, each as `0` or `1`. -/
noncomputable def bitInput (ab : Bool × Bool) : ℕ → ℝ :=
  fun i ↦ if i = 0 then (if ab.1 then 1 else 0) else if i = 1 then (if ab.2 then 1 else 0) else 0

end Identifiability
