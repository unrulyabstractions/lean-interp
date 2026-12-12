import LeanInterp.WhichCircuit.Net

/-!
# A ReLU network computing XOR and two of its edge variants

This file builds the running example for findings C, F and G. The network has two inputs and
three hidden ReLU neurons.

* `h₀ = relu(x₀ + x₁)` and `h₁ = relu(x₀ + x₁ − 1)` compute XOR as `h₀ − 2 h₁ − 1/2`.
* `h₂ = relu(x₀)` has output weight `0`, so it never affects the output.

The node mask keeps `h₀` and `h₁`. Its **all-edges variant** keeps every edge between active
nodes. Its **cut variant** drops the edge from `x₁` to `h₀`. Both are valid edge masks in the sense
of `enumerate_edge_configs`. The all-edges variant computes XOR. The cut variant gets the input
`(0, 1)` wrong.

## Main declarations

* `xorNet`, `xorMask`, `allEdges`, `cutEdges`, `allVariant`, `cutVariant`.
* `canonicalInput`, `canonicalInputs`: the four corners of the unit square.
* Closed forms: `xorNet_logit`, `xorNet_intervene_zero`, `xorNet_intervene_two`,
  `allVariant_logit`, `cutVariant_logit`, `cutVariant_intervene_zero`, `allVariant_intervene_zero`.
-/

namespace WhichCircuit

/-- The XOR network: two inputs, three hidden ReLU neurons, one logit. -/
noncomputable def xorNet : OneHiddenNet (Fin 2) (Fin 3) where
  inWeight := ![![1, 1], ![1, 1], ![1, 0]]
  inBias := ![0, -1, 0]
  outWeight := ![1, -2, 0]
  outBias := -1 / 2
  act := relu

/-- The node mask `{h₀, h₁}`. Neuron `h₂` is out of the circuit. -/
def xorMask : Finset (Fin 3) := {0, 1}

/-- The all-edges variant: every edge between active nodes is kept. -/
def allEdges : EdgeMask (Fin 2) (Fin 3) where
  inEdge n _ := n != 2
  outEdge n := n != 2

/-- The cut variant: as `allEdges`, but the edge from input `x₁` to `h₀` is dropped. -/
def cutEdges : EdgeMask (Fin 2) (Fin 3) where
  inEdge n i := n != 2 && !(n == 0 && i == 1)
  outEdge n := n != 2

/-- The all-edges subcircuit of the node mask `xorMask`. -/
def allVariant : Subcircuit (Fin 2) (Fin 3) := ⟨xorMask, allEdges⟩

/-- The cut subcircuit of the node mask `xorMask`. It is an edge variant of `allVariant`. -/
def cutVariant : Subcircuit (Fin 2) (Fin 3) := ⟨xorMask, cutEdges⟩

/-- Both edge masks are valid for the node mask `xorMask`. -/
theorem allEdges_valid : allEdges.IsValidFor xorMask := by
  unfold EdgeMask.IsValidFor; decide

/-- The cut edge mask is valid for the node mask `xorMask`: `h₀` still reads `x₀`, and `x₁` still
feeds `h₁`. -/
theorem cutEdges_valid : cutEdges.IsValidFor xorMask := by
  unfold EdgeMask.IsValidFor; decide

/-- A canonical input: a pair of bits as a point of the unit square. -/
def canonicalInput (b : Bool × Bool) : Fin 2 → ℝ := ![bitVal b.1, bitVal b.2]

/-- Different bit pairs give different points. -/
theorem canonicalInput_injective : Function.Injective canonicalInput := by
  intro b c h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> simp_all [canonicalInput, bitVal]

/-- The four canonical inputs `(0,0), (0,1), (1,0), (1,1)`. -/
noncomputable def canonicalInputs : Finset (Fin 2 → ℝ) := Finset.univ.image canonicalInput

/-! ### Closed forms -/

/-- The XOR network's logit: `relu(x₀ + x₁) − 2 relu(x₀ + x₁ − 1) − 1/2`. -/
theorem xorNet_logit (x : Fin 2 → ℝ) :
    xorNet.logit x = relu (x 0 + x 1) - 2 * relu (-1 + (x 0 + x 1)) - 1 / 2 := by
  simp [xorNet, OneHiddenNet.logit, OneHiddenNet.readout, OneHiddenNet.hidden, Fin.sum_univ_succ]
  ring

/-- The XOR network with `a` added to `h₀`. -/
theorem xorNet_intervene_zero (a : ℝ) (x : Fin 2 → ℝ) :
    xorNet.intervene 0 a x = relu (x 0 + x 1) + a - 2 * relu (-1 + (x 0 + x 1)) - 1 / 2 := by
  simp [xorNet, OneHiddenNet.intervene, OneHiddenNet.readout, OneHiddenNet.hidden,
    Fin.sum_univ_succ]
  ring

/-- Adding a value to `h₂` does not change the XOR network: its output weight is `0`. -/
theorem xorNet_intervene_two (a : ℝ) (x : Fin 2 → ℝ) : xorNet.intervene 2 a x = xorNet.logit x := by
  simp [xorNet, OneHiddenNet.intervene, OneHiddenNet.logit, OneHiddenNet.readout,
    Fin.sum_univ_succ]

/-- The all-edges variant computes the same logit as the full network. -/
theorem allVariant_logit (x : Fin 2 → ℝ) :
    (xorNet.mask allVariant.edges).logit x = xorNet.logit x := by
  simp [xorNet, allVariant, allEdges, OneHiddenNet.mask, OneHiddenNet.logit,
    OneHiddenNet.readout, OneHiddenNet.hidden, Fin.sum_univ_succ]

/-- The all-edges variant with `a` added to `h₀` matches the full network with the same
intervention. -/
theorem allVariant_intervene_zero (a : ℝ) (x : Fin 2 → ℝ) :
    (xorNet.mask allVariant.edges).intervene 0 a x = xorNet.intervene 0 a x := by
  simp [xorNet, allVariant, allEdges, OneHiddenNet.mask, OneHiddenNet.intervene,
    OneHiddenNet.readout, OneHiddenNet.hidden, Fin.sum_univ_succ]

/-- The cut variant's logit: `h₀` now reads only `x₀`. -/
theorem cutVariant_logit (x : Fin 2 → ℝ) :
    (xorNet.mask cutVariant.edges).logit x = relu (x 0) - 2 * relu (-1 + (x 0 + x 1)) - 1 / 2 := by
  simp [xorNet, cutVariant, cutEdges, OneHiddenNet.mask, OneHiddenNet.logit,
    OneHiddenNet.readout, OneHiddenNet.hidden, Fin.sum_univ_succ]
  ring

/-- The cut variant with `a` added to `h₀`. -/
theorem cutVariant_intervene_zero (a : ℝ) (x : Fin 2 → ℝ) :
    (xorNet.mask cutVariant.edges).intervene 0 a x =
      relu (x 0) + a - 2 * relu (-1 + (x 0 + x 1)) - 1 / 2 := by
  simp [xorNet, cutVariant, cutEdges, OneHiddenNet.mask, OneHiddenNet.intervene,
    OneHiddenNet.readout, OneHiddenNet.hidden, Fin.sum_univ_succ]
  ring

end WhichCircuit
