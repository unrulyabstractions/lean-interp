import LeanInterp.BooleanCircuits.IntNet

/-!
# Witness networks for the toy architecture `2 → 3 → 3 → 1`

Each network below computes XOR with all six hidden neurons and has exactly one other perfect node
mask, which is one of the toy study's 48 patterns. The witnesses cover every shape `(n₁, n₂)` of a
pattern that can be the unique perfect one: seven shapes for the ReLU and five for the Heaviside
step. In each witness the unique perfect pattern keeps the first `n₁` first-layer neurons and the
first `n₂` second-layer neurons. `ToyRealizable.lean` relabels the neurons to reach every
pattern of the same shape.

All weights lie in `{-1, 0, 1}`. We found the networks by a random search over such weights and
then check every claim about them in Lean by computation over the integers (`IntNet.lean`). The
search is not part of any proof.

In the descriptions below, `x₀, x₁` are the input bits, `p₀, p₁, p₂` the first-layer values,
`q₀, q₁, q₂` the second-layer values, and `H` the Heaviside step. A constant such as `relu(1)` is
a neuron with zero input weights, so it outputs its bias.

## Main declarations

* ReLU: `toyRelu12`, `toyRelu13`, `toyRelu21`, `toyRelu22`, `toyRelu23`, `toyRelu31`,
  `toyRelu32`.
* Heaviside: `toyStep21`, `toyStep22`, `toyStep23`, `toyStep31`, `toyStep32`.
-/

namespace BooleanCircuits

/-! ## ReLU witnesses -/

/-- A ReLU network whose only perfect pattern has shape `(1, 2)`: it keeps the first-layer neurons
`{0}` and the second-layer neurons `{0, 1}`. The first layer computes `p₀ = relu(x₀ + x₁)`,
`p₁ = relu(x₀)` and `p₂ = relu(-x₀ + x₁ + 1)`. The second layer computes `q₀ = relu(-p₀ + 1)`,
`q₁ = relu(p₀ + p₁ - p₂ - 1)` and `q₂ = relu(-p₂ + 1)`. The logit is `-q₀ - q₁ + q₂ + 1`. -/
def toyRelu12 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![1, 0], ![-1, 1]]
  inBias := ![0, 0, 1]
  midWeight := ![![-1, 0, 0], ![1, 1, -1], ![0, 0, -1]]
  midBias := ![1, -1, 1]
  outWeight := ![-1, -1, 1]
  outBias := 1

/-- A ReLU network whose only perfect pattern has shape `(1, 3)`: it keeps the first-layer neurons
`{0}` and the second-layer neurons `{0, 1, 2}`. The first layer computes `p₀ = relu(-x₀ + x₁ + 1)`,
`p₁ = relu(x₀ + x₁)` and `p₂ = relu(x₁)`. The second layer computes `q₀ = relu(-p₀ + 1)`,
`q₁ = relu(-p₀ + 1)` and `q₂ = relu(p₀ - p₁ + p₂)`. The logit is `q₀ + q₁ + q₂ - 1`. -/
def toyRelu13 : IntTwoLayerNet 3 3 where
  inWeight := ![![-1, 1], ![1, 1], ![0, 1]]
  inBias := ![1, 0, 0]
  midWeight := ![![-1, 0, 0], ![-1, 0, 0], ![1, -1, 1]]
  midBias := ![1, 1, 0]
  outWeight := ![1, 1, 1]
  outBias := -1

/-- A ReLU network whose only perfect pattern has shape `(2, 1)`: it keeps the first-layer neurons
`{0, 1}` and the second-layer neurons `{0}`. The first layer computes `p₀ = relu(x₀ + x₁ - 1)`,
`p₁ = relu(-x₀ - x₁ + 1)` and `p₂ = relu(x₀ - x₁ + 1)`. The second layer computes
`q₀ = relu(p₀ + p₁ + p₂)`, `q₁ = relu(-p₁ + 1)` and `q₂ = relu(-p₀ + 1)`. The logit is
`-q₀ + q₁ + q₂ + 1`. -/
def toyRelu21 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![-1, -1], ![1, -1]]
  inBias := ![-1, 1, 1]
  midWeight := ![![1, 1, 1], ![0, -1, 0], ![-1, 0, 0]]
  midBias := ![0, 1, 1]
  outWeight := ![-1, 1, 1]
  outBias := 1

/-- A ReLU network whose only perfect pattern has shape `(2, 2)`: it keeps the first-layer neurons
`{0, 1}` and the second-layer neurons `{0, 1}`. The first layer computes `p₀ = relu(x₀ + x₁)`,
`p₁ = relu(-x₀ - x₁ + 1)` and `p₂ = relu(1)`. The second layer computes `q₀ = relu(p₀ + p₁ - 1)`,
`q₁ = relu(-p₁ + p₂ + 1)` and `q₂ = relu(1)`. The logit is `-q₀ + q₁ - q₂`. -/
def toyRelu22 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![-1, -1], ![0, 0]]
  inBias := ![0, 1, 1]
  midWeight := ![![1, 1, 0], ![0, -1, 1], ![0, 0, 0]]
  midBias := ![-1, 1, 1]
  outWeight := ![-1, 1, -1]
  outBias := 0

/-- A ReLU network whose only perfect pattern has shape `(2, 3)`: it keeps the first-layer neurons
`{0, 1}` and the second-layer neurons `{0, 1, 2}`. The first layer computes `p₀ = relu(x₁)`,
`p₁ = relu(x₀)` and `p₂ = relu(0)`. The second layer computes `q₀ = relu(1)`,
`q₁ = relu(p₀ - p₁ + p₂)` and `q₂ = relu(-p₀ + p₁)`. The logit is `-q₀ + q₁ + q₂ + 1`. -/
def toyRelu23 : IntTwoLayerNet 3 3 where
  inWeight := ![![0, 1], ![1, 0], ![0, 0]]
  inBias := ![0, 0, 0]
  midWeight := ![![0, 0, 0], ![1, -1, 1], ![-1, 1, 0]]
  midBias := ![1, 0, 0]
  outWeight := ![-1, 1, 1]
  outBias := 1

/-- A ReLU network whose only perfect pattern has shape `(3, 1)`: it keeps the first-layer neurons
`{0, 1, 2}` and the second-layer neurons `{0}`. The first layer computes `p₀ = relu(-x₀ + x₁)`,
`p₁ = relu(x₀ + x₁ - 1)` and `p₂ = relu(-x₀ + 1)`. The second layer computes
`q₀ = relu(-p₀ + p₁ + p₂)`, `q₁ = relu(p₂)` and `q₂ = relu(p₂)`. The logit is `-q₀ - q₁ + q₂ + 1`.
-/
def toyRelu31 : IntTwoLayerNet 3 3 where
  inWeight := ![![-1, 1], ![1, 1], ![-1, 0]]
  inBias := ![0, -1, 1]
  midWeight := ![![-1, 1, 1], ![0, 0, 1], ![0, 0, 1]]
  midBias := ![0, 0, 0]
  outWeight := ![-1, -1, 1]
  outBias := 1

/-- A ReLU network whose only perfect pattern has shape `(3, 2)`: it keeps the first-layer neurons
`{0, 1, 2}` and the second-layer neurons `{0, 1}`. The first layer computes `p₀ = relu(x₀ - x₁)`,
`p₁ = relu(-x₀ + x₁)` and `p₂ = relu(1)`. The second layer computes `q₀ = relu(p₀ + p₂)`,
`q₁ = relu(-p₁ + 1)` and `q₂ = relu(p₂)`. The logit is `q₀ - q₁`. -/
def toyRelu32 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, -1], ![-1, 1], ![0, 0]]
  inBias := ![0, 0, 1]
  midWeight := ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1]]
  midBias := ![0, 1, 0]
  outWeight := ![1, -1, 0]
  outBias := 0

/-! ## Heaviside witnesses -/

/-- A Heaviside network whose only perfect pattern has shape `(2, 1)`: it keeps the first-layer
neurons `{0, 1}` and the second-layer neurons `{0}`. The first layer computes `p₀ = H(x₀ + x₁)`,
`p₁ = H(x₀ + x₁ - 1)` and `p₂ = H(-x₀ - x₁ + 1)`. The second layer computes `q₀ = H(p₀ - p₁ + p₂)`,
`q₁ = H(-p₂ + 1)` and `q₂ = H(p₀ + p₂)`. The logit is `q₀ + q₁ - q₂`. -/
def toyStep21 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![1, 1], ![-1, -1]]
  inBias := ![0, -1, 1]
  midWeight := ![![1, -1, 1], ![0, 0, -1], ![1, 0, 1]]
  midBias := ![0, 1, 0]
  outWeight := ![1, 1, -1]
  outBias := 0

/-- A Heaviside network whose only perfect pattern has shape `(2, 2)`: it keeps the first-layer
neurons `{0, 1}` and the second-layer neurons `{0, 1}`. The first layer computes
`p₀ = H(x₀ + x₁ - 1)`, `p₁ = H(x₀ + x₁)` and `p₂ = H(x₁)`. The second layer computes
`q₀ = H(p₁ - p₂)`, `q₁ = H(-p₀ + p₁)` and `q₂ = H(p₀ + p₂)`. The logit is `q₀ + q₁ + q₂ - 1`. -/
def toyStep22 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![1, 1], ![0, 1]]
  inBias := ![-1, 0, 0]
  midWeight := ![![0, 1, -1], ![-1, 1, 0], ![1, 0, 1]]
  midBias := ![0, 0, 0]
  outWeight := ![1, 1, 1]
  outBias := -1

/-- A Heaviside network whose only perfect pattern has shape `(2, 3)`: it keeps the first-layer
neurons `{0, 1}` and the second-layer neurons `{0, 1, 2}`. The first layer computes `p₀ = H(x₀)`,
`p₁ = H(-x₁ + 1)` and `p₂ = H(0)`. The second layer computes `q₀ = H(-p₀ + p₁)`, `q₁ = H(p₁ + 1)`
and `q₂ = H(p₀ - p₁)`. The logit is `-q₀ + q₁ - q₂`. -/
def toyStep23 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 0], ![0, -1], ![0, 0]]
  inBias := ![0, 1, 0]
  midWeight := ![![-1, 1, 0], ![0, 1, 0], ![1, -1, 0]]
  midBias := ![0, 1, 0]
  outWeight := ![-1, 1, -1]
  outBias := 0

/-- A Heaviside network whose only perfect pattern has shape `(3, 1)`: it keeps the first-layer
neurons `{0, 1, 2}` and the second-layer neurons `{0}`. The first layer computes `p₀ = H(x₀ + x₁)`,
`p₁ = H(x₀ - x₁)` and `p₂ = H(x₀)`. The second layer computes `q₀ = H(p₀ + p₁ - p₂)`, `q₁ = H(1)`
and `q₂ = H(p₁ + 1)`. The logit is `q₀ - q₁ + q₂`. -/
def toyStep31 : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![1, -1], ![1, 0]]
  inBias := ![0, 0, 0]
  midWeight := ![![1, 1, -1], ![0, 0, 0], ![0, 1, 0]]
  midBias := ![0, 1, 1]
  outWeight := ![1, -1, 1]
  outBias := 0

/-- A Heaviside network whose only perfect pattern has shape `(3, 2)`: it keeps the first-layer
neurons `{0, 1, 2}` and the second-layer neurons `{0, 1}`. The first layer computes `p₀ = H(x₁)`,
`p₁ = H(-x₀ + x₁)` and `p₂ = H(x₀)`. The second layer computes `q₀ = H(-p₀ + p₁ + p₂)`, `q₁ = H(p₁)`
and `q₂ = H(0)`. The logit is `q₀ + q₁`. -/
def toyStep32 : IntTwoLayerNet 3 3 where
  inWeight := ![![0, 1], ![-1, 1], ![1, 0]]
  inBias := ![0, 0, 0]
  midWeight := ![![-1, 1, 1], ![0, 1, 0], ![0, 0, 0]]
  midBias := ![0, 0, 0]
  outWeight := ![1, 1, 0]
  outBias := 0

end BooleanCircuits
