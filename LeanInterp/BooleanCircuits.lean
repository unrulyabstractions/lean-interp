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
-/
