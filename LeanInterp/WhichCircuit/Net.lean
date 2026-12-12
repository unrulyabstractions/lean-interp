import LeanInterp.WhichCircuit.OneHidden
import LeanInterp.WhichCircuit.Agreement

/-!
# One-hidden-layer networks, subcircuits and their scores (posts 2 to 4)

We fix a concrete network shape: real inputs indexed by `I`, one hidden layer of neurons
indexed by `N`, and one output logit. A **subcircuit** is a node mask (the in-circuit hidden
neurons) together with an edge mask. The study runs a subcircuit as the full network with every
masked weight set to `0` (`MLP.separate_subcircuit`); biases stay.

On such networks we define the three families of scores of the study.

* **Observational** (`observational.py`): the bit match rate between the full network and the
  subcircuit on a finite set of inputs.
* **Interventional** (`interventional.py`): add a value to one hidden neuron and compare output
  bits on the canonical inputs. An in-circuit neuron is intervened on in both networks. For an
  out-of-circuit neuron only the full network is intervened on, and the subcircuit runs unchanged.
* **Counterfactual** (`Scores.lean`): computed on the full network from the node mask alone.

## Main declarations

* `OneHiddenNet`, `EdgeMask`, `OneHiddenNet.mask`, `Subcircuit`, `EdgeMask.IsValidFor`.
* `OneHiddenNet.intervene`: the network with a value added to one hidden neuron.
* `observationalScore`, `inCircuitScore`, `outCircuitScore`, `Subcircuit.cfScores`.
* `OneHiddenNet.mask_intervene_of_not_mem`: a subcircuit ignores out-of-circuit neurons.
* `OneHiddenNet.toPatchModel_logit`: the patchable model of a network has its logit.
-/

namespace WhichCircuit

variable {I N : Type*} [Fintype I] [Fintype N]

/-- A network with real inputs indexed by `I`, one hidden layer of neurons indexed by `N`, and one
output logit. Hidden neuron `n` computes `act (inBias n + ∑ i, inWeight n i · x i)`, and the logit
is `outBias + ∑ n, outWeight n · h n`. -/
structure OneHiddenNet (I N : Type*) where
  /-- The weight of the edge from input `i` to hidden neuron `n`. -/
  inWeight : N → I → ℝ
  /-- The bias of hidden neuron `n`. -/
  inBias : N → ℝ
  /-- The weight of the edge from hidden neuron `n` to the output. -/
  outWeight : N → ℝ
  /-- The bias of the output. -/
  outBias : ℝ
  /-- The activation function of the hidden layer. -/
  act : ℝ → ℝ

namespace OneHiddenNet

variable (net : OneHiddenNet I N)

/-- The hidden activations on an input. -/
noncomputable def hidden (x : I → ℝ) : N → ℝ :=
  fun n => net.act (net.inBias n + ∑ i, net.inWeight n i * x i)

/-- The output logit computed from a hidden activation vector. -/
noncomputable def readout (h : N → ℝ) : ℝ := net.outBias + ∑ n, net.outWeight n * h n

/-- The output logit on an input. -/
noncomputable def logit (x : I → ℝ) : ℝ := net.readout (net.hidden x)

/-- The output logit on `x` after adding `a` to hidden neuron `n` (an "add" intervention of
`interventional.py`). `MLP.forward` applies a neuron patch twice in a row, once after computing
the layer and once before reading it, so a sampled value `v` is added as `a = 2v`. -/
noncomputable def intervene [DecidableEq N] (n : N) (a : ℝ) (x : I → ℝ) : ℝ :=
  net.readout (fun m => if m = n then net.hidden x m + a else net.hidden x m)

/-- The network as a one-hidden-layer model, for counterfactual patching. -/
noncomputable def toOneHidden : OneHiddenModel (I → ℝ) N := ⟨net.hidden, net.readout⟩

/-- The patchable model of a network has the network's logit. -/
theorem toPatchModel_logit [DecidableEq N] :
    net.toOneHidden.toPatchModel.logit = net.logit := rfl

end OneHiddenNet

/-- An **edge mask** of a one-hidden-layer network: which input-to-hidden edges and which
hidden-to-output edges the subcircuit keeps. -/
structure EdgeMask (I N : Type*) where
  /-- Whether the edge from input `i` to hidden neuron `n` is kept. -/
  inEdge : N → I → Bool
  /-- Whether the edge from hidden neuron `n` to the output is kept. -/
  outEdge : N → Bool

/-- A **valid** edge mask for a node mask `S`, as `enumerate_edge_configs` generates them.
Edges only join active nodes: inputs and the output are always active. Every in-circuit neuron
has an incoming and an outgoing edge, and every input has an outgoing edge. The node mask keeps at
least one hidden neuron. -/
def EdgeMask.IsValidFor (e : EdgeMask I N) (S : Finset N) : Prop :=
  S.Nonempty ∧ (∀ n i, e.inEdge n i = true → n ∈ S) ∧ (∀ n, e.outEdge n = true ↔ n ∈ S) ∧
    (∀ n ∈ S, ∃ i, e.inEdge n i = true) ∧ (∀ i, ∃ n, e.inEdge n i = true)

/-- The network with every masked weight set to `0`. Biases and the activation stay. This is
`MLP.separate_subcircuit`. -/
def OneHiddenNet.mask (net : OneHiddenNet I N) (e : EdgeMask I N) : OneHiddenNet I N where
  inWeight n i := if e.inEdge n i then net.inWeight n i else 0
  inBias := net.inBias
  outWeight n := if e.outEdge n then net.outWeight n else 0
  outBias := net.outBias
  act := net.act

/-- A **subcircuit** of a one-hidden-layer network: a node mask and an edge mask. Two subcircuits
with the same node mask and different edge masks are **edge variants** of each other. -/
structure Subcircuit (I N : Type*) where
  /-- The in-circuit hidden neurons. -/
  nodes : Finset N
  /-- The kept edges. -/
  edges : EdgeMask I N

/-! ### The three families of scores -/

/-- The **observational score** of a subcircuit on a finite set of inputs `D`: the fraction of
inputs on which its output bit matches the full network's. -/
noncomputable def observationalScore (net : OneHiddenNet I N) (sc : Subcircuit I N)
    (D : Finset (I → ℝ)) : ℝ :=
  agreement uniformWeight D (fun x => outBit (net.logit x))
    (fun x => outBit ((net.mask sc.edges).logit x))

/-- The **in-circuit interventional score** for adding `a` to neuron `n`: the fraction of inputs
in `D` on which the intervened full network and the intervened subcircuit give the same bit. -/
noncomputable def inCircuitScore [DecidableEq N] (net : OneHiddenNet I N) (sc : Subcircuit I N)
    (n : N) (a : ℝ) (D : Finset (I → ℝ)) : ℝ :=
  agreement uniformWeight D (fun x => outBit (net.intervene n a x))
    (fun x => outBit ((net.mask sc.edges).intervene n a x))

/-- The **out-of-circuit interventional score** for adding `a` to neuron `n`: the fraction of
inputs in `D` on which the intervened full network agrees with the unintervened subcircuit. The
code does not intervene on the subcircuit here (`out_circuit=True`). -/
noncomputable def outCircuitScore [DecidableEq N] (net : OneHiddenNet I N) (sc : Subcircuit I N)
    (n : N) (a : ℝ) (D : Finset (I → ℝ)) : ℝ :=
  agreement uniformWeight D (fun x => outBit (net.intervene n a x))
    (fun x => outBit ((net.mask sc.edges).logit x))

/-- The **counterfactual scores** of a subcircuit on a set of pairs: the `2 × 2` matrix of the
full network, patched on the subcircuit's node mask. -/
noncomputable def Subcircuit.cfScores [DecidableEq N] (net : OneHiddenNet I N)
    (sc : Subcircuit I N) (P : Finset ((I → ℝ) × (I → ℝ))) : CfMatrix :=
  cfMatrix net.toOneHidden.toPatchModel sc.nodes P

/-! ### Subcircuits ignore out-of-circuit neurons -/

/-- A masked network reads a hidden neuron only through a kept output edge. If the edge from `n`
to the output is cut, adding a value to `n` leaves the masked network's logit unchanged. -/
theorem OneHiddenNet.mask_intervene_of_outEdge_false [DecidableEq N] (net : OneHiddenNet I N)
    {e : EdgeMask I N} {n : N} (hn : e.outEdge n = false) (a : ℝ) (x : I → ℝ) :
    (net.mask e).intervene n a x = (net.mask e).logit x := by
  simp only [intervene, logit, readout]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = n
  · subst hm; simp [mask, hn]
  · simp [hm]

/-- **A subcircuit ignores its out-of-circuit neurons.** For a valid edge mask, intervening on a
neuron outside the node mask does not change the subcircuit's output. -/
theorem OneHiddenNet.mask_intervene_of_not_mem [DecidableEq N] (net : OneHiddenNet I N)
    {sc : Subcircuit I N} (hv : sc.edges.IsValidFor sc.nodes) {n : N} (hn : n ∉ sc.nodes)
    (a : ℝ) (x : I → ℝ) : (net.mask sc.edges).intervene n a x = (net.mask sc.edges).logit x := by
  have hout : sc.edges.outEdge n = false := by
    have := hv.2.2.1 n
    cases h : sc.edges.outEdge n <;> simp_all
  exact net.mask_intervene_of_outEdge_false hout a x

end WhichCircuit
