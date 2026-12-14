import LeanInterp.BooleanCircuits.IntNet

/-!
# Non-degenerate witness networks for the toy architecture `2 → 3 → 3 → 1`

Each network below computes XOR with all six hidden neurons and has exactly one other perfect node
mask, which keeps the first `n₁` first-layer neurons and the first `n₂` second-layer neurons. Unlike
most witnesses of `ToyWitnesses.lean`, these are non-degenerate (`TwoLayerNet.NonDegenerate`): no
neuron is constant on the four inputs, no two neurons of a layer are copies, every neuron has a
nonzero outgoing weight, and the pattern's logits differ from the full network's on some input.
The witnesses cover the seven ReLU shapes and the five Heaviside shapes of `ToyWitnesses.lean`.

We found them by a random search over integer weights, starting from the witnesses of
`ToyWitnesses.lean`. The Heaviside witness of shape `(2, 1)` needs weights in `{-2, …, 2}`; all
others have weights in `{-1, 0, 1}`. The search is not part of any proof:
`ToyNonDegenerateClass.lean` checks every claim by computation. There the ReLU witnesses get the
logit `2 L - 1` (`IntTwoLayerNet.oddOut`), and the Heaviside witnesses get every bias lowered by
one half (`IntTwoLayerNet.halfShift`), so that no logit and no Heaviside pre-activation is `0`.

In the descriptions, `x₀, x₁` are the input bits, `p₀, p₁, p₂` the first-layer values,
`q₀, q₁, q₂` the second-layer values, and `H` the Heaviside step. The logits listed are those of
the integer network before the change to `2 L - 1`.

## Main declarations

* ReLU: `liveRelu12`, `liveRelu13`, `liveRelu21`, `liveRelu22`, `liveRelu23`, `liveRelu31`,
  `liveRelu32`.
* Heaviside: `liveStep21`, `liveStep22`, `liveStep23`, `liveStep31`, `liveStep32`.
-/

namespace BooleanCircuits

/-! ## ReLU witnesses -/

/-- A non-degenerate ReLU witness whose only perfect pattern has shape `(1, 2)`. The first layer
computes `p₀ = relu(x₀ + x₁)`, `p₁ = relu(x₀ + 1)`, `p₂ = relu(x₀ - x₁ + 1)`. The second layer
computes `q₀ = relu(-p₀ + 1)`, `q₁ = relu(p₀ + p₁ - p₂ - 1)`, `q₂ = relu(-p₂ + 1)`. The logit is
`-q₀ - q₁ + q₂ + 1`. On the inputs `00, 01, 10, 11` the full integer logits are `0, 1, 1, -1`, and
the pattern's are `0, 1, 1, 0`. -/
def liveRelu12 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![1, 0], ![1, -1]]
  inBias := ![0, 1, 1]
  midWeight := ![![-1, 0, 0], ![1, 1, -1], ![0, 0, -1]]
  midBias := ![1, -1, 1]
  outWeight := ![-1, -1, 1]
  outBias := 1

/-- A non-degenerate ReLU witness whose only perfect pattern has shape `(1, 3)`. The first layer
computes `p₀ = relu(-x₀ + x₁ + 1)`, `p₁ = relu(x₀ + 1)`, `p₂ = relu(x₁)`. The second layer computes
`q₀ = relu(-p₀ + p₂ + 1)`, `q₁ = relu(-p₀ + 1)`, `q₂ = relu(p₀ - p₁ + p₂)`. The logit is
`q₀ + q₁ + q₂ - 1`. On the inputs `00, 01, 10, 11` the full integer logits are `-1, 1, 1, 0`, and
the pattern's are `0, 1, 1, 0`. -/
def liveRelu13 : IntTwoLayerNet 3 3 where
  inWeight := ![![-1, 1], ![1, 0], ![0, 1]]
  inBias := ![1, 1, 0]
  midWeight := ![![-1, 0, 1], ![-1, 0, 0], ![1, -1, 1]]
  midBias := ![1, 1, 0]
  outWeight := ![1, 1, 1]
  outBias := -1

/-- A non-degenerate ReLU witness whose only perfect pattern has shape `(2, 1)`. The first layer
computes `p₀ = relu(x₀ + x₁ - 1)`, `p₁ = relu(-x₀ - x₁ + 1)`, `p₂ = relu(x₀ + 1)`. The second layer
computes `q₀ = relu(p₀ + p₁ + p₂)`, `q₁ = relu(-p₁ + 1)`, `q₂ = relu(-p₀ + 1)`. The logit is
`-q₀ + q₁ + q₂ + 1`. On the inputs `00, 01, 10, 11` the full integer logits are `0, 2, 1, -1`, and
the pattern's are `0, 1, 1, 0`. -/
def liveRelu21 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![-1, -1], ![1, 0]]
  inBias := ![-1, 1, 1]
  midWeight := ![![1, 1, 1], ![0, -1, 0], ![-1, 0, 0]]
  midBias := ![0, 1, 1]
  outWeight := ![-1, 1, 1]
  outBias := 1

/-- A non-degenerate ReLU witness whose only perfect pattern has shape `(2, 2)`. The first layer
computes `p₀ = relu(x₀ + x₁)`, `p₁ = relu(-x₀ - x₁ + 1)`, `p₂ = relu(x₀ + x₁ + 1)`. The second layer
computes `q₀ = relu(p₀ + p₁ - 1)`, `q₁ = relu(-p₁ + p₂ + 1)`, `q₂ = relu(p₀ + p₁ + 1)`. The logit is
`-q₀ + q₁ - q₂`. On the inputs `00, 01, 10, 11` the full integer logits are `-1, 1, 1, 0`, and the
pattern's are `0, 1, 1, 0`. -/
def liveRelu22 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![-1, -1], ![1, 1]]
  inBias := ![0, 1, 1]
  midWeight := ![![1, 1, 0], ![0, -1, 1], ![1, 1, 0]]
  midBias := ![-1, 1, 1]
  outWeight := ![-1, 1, -1]
  outBias := 0

/-- A non-degenerate ReLU witness whose only perfect pattern has shape `(2, 3)`. The first layer
computes `p₀ = relu(x₁)`, `p₁ = relu(x₀)`, `p₂ = relu(x₀ + x₁ - 1)`. The second layer computes
`q₀ = relu(p₂ + 1)`, `q₁ = relu(p₀ - p₁)`, `q₂ = relu(-p₀ + p₁)`. The logit is `-q₀ + q₁ + q₂ + 1`.
On the inputs `00, 01, 10, 11` the full integer logits are `0, 1, 1, -1`, and the pattern's are
`0, 1, 1, 0`. -/
def liveRelu23 : IntTwoLayerNet 3 3 where
  inWeight := ![![0, 1], ![1, 0], ![1, 1]]
  inBias := ![0, 0, -1]
  midWeight := ![![0, 0, 1], ![1, -1, 0], ![-1, 1, 0]]
  midBias := ![1, 0, 0]
  outWeight := ![-1, 1, 1]
  outBias := 1

/-- A non-degenerate ReLU witness whose only perfect pattern has shape `(3, 1)`. The first layer
computes `p₀ = relu(-x₀ + x₁)`, `p₁ = relu(x₀ + x₁ - 1)`, `p₂ = relu(-x₀ + 1)`. The second layer
computes `q₀ = relu(-p₀ + p₁ + p₂)`, `q₁ = relu(p₁ + p₂)`, `q₂ = relu(p₂)`. The logit is
`-q₀ - q₁ + q₂ + 1`. On the inputs `00, 01, 10, 11` the full integer logits are `0, 1, 1, -1`, and
the pattern's are `0, 1, 1, 0`. -/
def liveRelu31 : IntTwoLayerNet 3 3 where
  inWeight := ![![-1, 1], ![1, 1], ![-1, 0]]
  inBias := ![0, -1, 1]
  midWeight := ![![-1, 1, 1], ![0, 1, 1], ![0, 0, 1]]
  midBias := ![0, 0, 0]
  outWeight := ![-1, -1, 1]
  outBias := 1

/-- A non-degenerate ReLU witness whose only perfect pattern has shape `(3, 2)`. The first layer
computes `p₀ = relu(x₀ - x₁)`, `p₁ = relu(x₀ - x₁ + 1)`, `p₂ = relu(x₁)`. The second layer computes
`q₀ = relu(p₀ - p₁ + p₂)`, `q₁ = relu(p₀)`, `q₂ = relu(-p₀ + p₁ + p₂ - 1)`. The logit is
`q₀ + q₁ - q₂`. On the inputs `00, 01, 10, 11` the full integer logits are `0, 1, 1, -1`, and the
pattern's are `0, 1, 1, 0`. -/
def liveRelu32 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, -1], ![1, -1], ![0, 1]]
  inBias := ![0, 1, 0]
  midWeight := ![![1, -1, 1], ![1, 0, 0], ![-1, 1, 1]]
  midBias := ![0, 0, -1]
  outWeight := ![1, 1, -1]
  outBias := 0

/-! ## Heaviside witnesses -/

/-- A non-degenerate Heaviside witness whose only perfect pattern has shape `(2, 1)`. The first
layer computes `p₀ = H(-2 x₀ - 2 x₁ + 1)`, `p₁ = H(-x₀ - x₁ + 2)`, `p₂ = H(-2 x₀ - x₁ + 2)`. The
second layer computes `q₀ = H(-2 p₀ + p₁ - 2 p₂)`, `q₁ = H(-2 p₀ - p₁ - 2 p₂ + 2)`,
`q₂ = H(-2 p₀ + p₁ - 2 p₂ + 2)`. The logit is `q₀ - 2 q₁ + 2 q₂`. On the inputs `00, 01, 10, 11` the
full integer logits are `0, 2, 1, 0`, and the pattern's are `0, 1, 1, 0`. -/
def liveStep21 : IntTwoLayerNet 3 3 where
  inWeight := ![![-2, -2], ![-1, -1], ![-2, -1]]
  inBias := ![1, 2, 2]
  midWeight := ![![-2, 1, -2], ![-2, -1, -2], ![-2, 1, -2]]
  midBias := ![0, 2, 2]
  outWeight := ![1, -2, 2]
  outBias := 0

/-- A non-degenerate Heaviside witness whose only perfect pattern has shape `(2, 2)`. The first
layer computes `p₀ = H(x₀ + x₁ - 1)`, `p₁ = H(x₀ + x₁)`, `p₂ = H(x₁)`. The second layer computes
`q₀ = H(p₁ - p₂)`, `q₁ = H(-p₀ + p₁)`, `q₂ = H(p₀ - p₁ + p₂ + 1)`. The logit is `q₀ + q₁ + q₂ - 1`.
On the inputs `00, 01, 10, 11` the full integer logits are `0, 1, 1, 0`, and the pattern's are
`-1, 1, 1, 0`. -/
def liveStep22 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![1, 1], ![0, 1]]
  inBias := ![-1, 0, 0]
  midWeight := ![![0, 1, -1], ![-1, 1, 0], ![1, -1, 1]]
  midBias := ![0, 0, 1]
  outWeight := ![1, 1, 1]
  outBias := -1

/-- A non-degenerate Heaviside witness whose only perfect pattern has shape `(2, 3)`. The first
layer computes `p₀ = H(-x₀ - x₁ + 1)`, `p₁ = H(x₀ + x₁ - 1)`, `p₂ = H(-x₀ + x₁)`. The second layer
computes `q₀ = H(-p₀ + p₁ + p₂ + 1)`, `q₁ = H(p₀ - p₂ + 1)`, `q₂ = H(-p₀ + p₁)`. The logit is
`q₀ - q₁ - q₂ + 1`. On the inputs `00, 01, 10, 11` the full integer logits are `0, 2, 1, 0`, and the
pattern's are `0, 1, 1, 0`. -/
def liveStep23 : IntTwoLayerNet 3 3 where
  inWeight := ![![-1, -1], ![1, 1], ![-1, 1]]
  inBias := ![1, -1, 0]
  midWeight := ![![-1, 1, 1], ![1, 0, -1], ![-1, 1, 0]]
  midBias := ![1, 1, 0]
  outWeight := ![1, -1, -1]
  outBias := 1

/-- A non-degenerate Heaviside witness whose only perfect pattern has shape `(3, 1)`. The first
layer computes `p₀ = H(-x₀ - x₁ + 1)`, `p₁ = H(-x₀ + x₁)`, `p₂ = H(-x₁ + 1)`. The second layer
computes `q₀ = H(p₀ - p₁ - p₂ + 1)`, `q₁ = H(-p₀ + p₁ + 1)`, `q₂ = H(-p₂ + 1)`. The logit is
`-q₀ + q₁ - q₂ + 1`. On the inputs `00, 01, 10, 11` the full integer logits are `0, 1, 2, 0`, and
the pattern's are `0, 1, 1, 0`. -/
def liveStep31 : IntTwoLayerNet 3 3 where
  inWeight := ![![-1, -1], ![-1, 1], ![0, -1]]
  inBias := ![1, 0, 1]
  midWeight := ![![1, -1, -1], ![-1, 1, 0], ![0, 0, -1]]
  midBias := ![1, 1, 1]
  outWeight := ![-1, 1, -1]
  outBias := 1

/-- A non-degenerate Heaviside witness whose only perfect pattern has shape `(3, 2)`. The first
layer computes `p₀ = H(x₀ - x₁)`, `p₁ = H(-x₀ + 1)`, `p₂ = H(x₀ + x₁)`. The second layer computes
`q₀ = H(-p₀ - p₁ + p₂)`, `q₁ = H(-p₁ + p₂ + 1)`, `q₂ = H(p₀ - p₁ + p₂ - 1)`. The logit is
`-q₀ + q₁ + q₂`. On the inputs `00, 01, 10, 11` the full integer logits are `0, 1, 2, 0`, and the
pattern's are `0, 1, 1, 0`. -/
def liveStep32 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, -1], ![-1, 0], ![1, 1]]
  inBias := ![0, 1, 0]
  midWeight := ![![-1, -1, 1], ![0, -1, 1], ![1, -1, 1]]
  midBias := ![0, 1, -1]
  outWeight := ![-1, 1, 1]
  outBias := 0

/-! ## Strongly non-degenerate replacement witnesses

Three witnesses above (`liveRelu13`, `liveRelu23`, `liveStep23`) keep a constant or duplicated
second-layer neuron under their pattern mask `M₁`, and `liveRelu22` has constant-shifted affine
copies in the full network. The four witnesses below pass the strengthened test
`IntTwoLayerNet.strongNondegB`: every kept second-layer neuron is live and pairwise distinct under
`M₁`, and every neuron is individually causally active in the full network. -/

/-- A strongly non-degenerate ReLU witness whose unique perfect pattern has shape `(1, 3)`. -/
def strongRelu13 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![0, 1], ![1, -1]]
  inBias := ![0, 1, 1]
  midWeight := ![![1, -2, 0], ![-2, -2, 1], ![2, -1, 0]]
  midBias := ![2, 2, 0]
  outWeight := ![1, -2, -2]
  outBias := 2

/-- A strongly non-degenerate ReLU witness whose unique perfect pattern has shape `(2, 2)`, with
no affine-copy neuron pairs. -/
def strongRelu22 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![-1, -1], ![1, 0]]
  inBias := ![-1, 1, 0]
  midWeight := ![![1, 2, 2], ![0, 1, 0], ![0, -1, 1]]
  midBias := ![0, 1, 1]
  outWeight := ![-1, -1, 1]
  outBias := 2

/-- A strongly non-degenerate ReLU witness whose unique perfect pattern has shape `(2, 3)`, with
no affine-copy neuron pairs. -/
def strongRelu23 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 0], ![0, 1], ![1, 1]]
  inBias := ![0, 0, -1]
  midWeight := ![![1, 2, 2], ![0, 1, 0], ![1, -2, -1]]
  midBias := ![-1, 0, 0]
  outWeight := ![-1, 2, 1]
  outBias := 0

/-- A strongly non-degenerate Heaviside witness whose unique perfect pattern has shape `(2, 3)`,
with no affine-copy neuron pairs. -/
def strongStep23 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 0], ![0, 1], ![-1, 1]]
  inBias := ![0, 0, 0]
  midWeight := ![![1, 2, 2], ![2, 0, 1], ![1, -1, -2]]
  midBias := ![-1, 0, 1]
  outWeight := ![-1, 1, -2]
  outBias := 2

end BooleanCircuits
