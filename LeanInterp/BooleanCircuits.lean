import LeanInterp.BooleanCircuits.Basic
import LeanInterp.BooleanCircuits.Threshold
import LeanInterp.BooleanCircuits.MinimalWidth
import LeanInterp.BooleanCircuits.Flip
import LeanInterp.BooleanCircuits.EdgeConstant
import LeanInterp.BooleanCircuits.WidthThree
import LeanInterp.BooleanCircuits.Coherence
import LeanInterp.BooleanCircuits.TwoLayer
import LeanInterp.BooleanCircuits.ToyStudy
import LeanInterp.BooleanCircuits.HeavisideXor
import LeanInterp.BooleanCircuits.UpwardClosed
import LeanInterp.BooleanCircuits.Gates
import LeanInterp.BooleanCircuits.IntNet
import LeanInterp.BooleanCircuits.DeepCriterion
import LeanInterp.BooleanCircuits.ToyWitnesses
import LeanInterp.BooleanCircuits.ToyIdentifiable
import LeanInterp.BooleanCircuits.ToyRealizable
import LeanInterp.BooleanCircuits.ParityBasic
import LeanInterp.BooleanCircuits.ParityWidth
import LeanInterp.BooleanCircuits.ParityChain
import LeanInterp.BooleanCircuits.ParityThree
import LeanInterp.BooleanCircuits.ParityEdge
import LeanInterp.BooleanCircuits.ParityReluThree
import LeanInterp.BooleanCircuits.ParityReluSquares
import LeanInterp.BooleanCircuits.ParityLower
import LeanInterp.BooleanCircuits.ParityReluSymmetric
import LeanInterp.BooleanCircuits.ToyTanhEnclosure
import LeanInterp.BooleanCircuits.ToyTanhCert
import LeanInterp.BooleanCircuits.ToyRelabel
import LeanInterp.BooleanCircuits.ToyTanh
import LeanInterp.BooleanCircuits.ToyLeaky
import LeanInterp.BooleanCircuits.ToyLeakyQuad
import LeanInterp.BooleanCircuits.ToyLeakyAll
import LeanInterp.BooleanCircuits.ToyStrict
import LeanInterp.BooleanCircuits.ToyStrictStep
import LeanInterp.BooleanCircuits.ToyNonDegenerate
import LeanInterp.BooleanCircuits.ToyLiveWitnesses
import LeanInterp.BooleanCircuits.ToyNonDegenerateClass

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Identifiability of subcircuits in the smallest Boolean MLPs

Exact conditions for when a tiny Boolean network has a unique perfect subcircuit. The setting
follows the toy study behind the LessWrong sequence "Which Circuit is it?". See
`LeanInterp/BooleanCircuits/STATUS.md`.

* `Basic`: inputs, gates, networks with one hidden layer, node masks, the orthant criterion.
* `Threshold`: threshold gates, and why monotone read-outs never compute XOR.
* `MinimalWidth`: the minimal widths of the sixteen gates, and identifiability at minimal width.
* `Flip`: the flip lemma, edge masks, and the two-neuron XOR network.
* `EdgeConstant`: a kept neuron with all input edges cut still adds a constant.
* `WidthThree`: XOR networks of width three, identifiable or not, and the exact condition.
* `Coherence`: sign coherence and the single-deletion test.
* `TwoLayer`: two hidden layers and the shapes of perfect XOR masks.
* `ToyStudy`: the toy study's 48 node patterns.
* `HeavisideXor`: every Heaviside XOR network of width two.
* `UpwardClosed`: identifiability from removable neurons when perfectness is upward closed.
* `Gates`: the sixteen gates, their least widths, identifiability, and the input and output
  symmetries.
* `IntNet`: integer-weight networks, evaluated by computation and transferred to the reals.
* `DeepCriterion`: the orthant criterion for two hidden layers, through readouts.
* `ToyWitnesses`: witness networks for the toy architecture `2 → 3 → 3 → 1`.
* `ToyIdentifiable`: exact node identifiability for `2 → 3 → 3 → 1`, and the single-deletion test.
* `ToyRealizable`: which of the 48 patterns can be the unique perfect pattern.
* `ParityBasic`: networks on `n` bits, the parity gate, and least width forcing identifiability.
* `ParityWidth`: parity networks of width `2` (floor), `n` (Heaviside, ReLU) and `n - 1` (ReLU).
* `ParityChain`: `n` sign-consistent Heaviside neurons are necessary.
* `ParityThree`: three Heaviside neurons are necessary for three bits, for all weights.
* `ParityEdge`: edge identifiability fails at least width; node identifiability one neuron above.
* `ParityReluThree`, `ParityReluSquares`: three ReLU neurons are necessary for three bits.
* `ParityLower`: lower bounds pass to more bits; least widths for small `n`.
* `ParityReluSymmetric`: symmetric ReLU networks need `n - 1` neurons for parity.
* `ToyTanhEnclosure`: certified rational bounds on `tanh`, and `tanh` is strictly increasing.
* `ToyTanhCert`: interval certificates for rational networks with a smooth activation.
* `ToyRelabel`: relabeling neurons moves the unique perfect pattern, for any activation.
* `ToyTanh`: `tanh` realizes the same 39 unique perfect patterns as the ReLU.
* `ToyLeaky`: the leaky ReLU realizes the same 39 patterns for slopes `0 ≤ α ≤ 3/20`, `α ≥ 20/3`.
* `ToyLeakyQuad`: exact certificates for the leaky ReLU, with the slope as a variable.
* `ToyLeakyAll`: the leaky ReLU realizes the same 39 patterns for every slope `α ≥ 0`, `α ≠ 1`.
* `ToyStrict`: strict perfection with a margin (`StrictPerfect`) and strict pattern classification.
* `ToyStrictStep`: half-shifted Heaviside witnesses with odd pre-activations and logits.
* `ToyNonDegenerate`: non-degenerate realizations, minimal perfect masks and logit equivalence.
* `ToyLiveWitnesses`: non-degenerate ReLU and Heaviside witnesses for every allowed shape.
* `ToyNonDegenerateClass`: non-degenerate pattern classifications for ReLU, Heaviside and `tanh`.
-/
