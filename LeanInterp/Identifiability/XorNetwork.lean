import LeanInterp.Identifiability.Strategies

/-!
# A small MLP that computes XOR (Méloux et al., Section 3 and Figure 2)

The paper illustrates non-identifiability on a small MLP trained to compute XOR (Figure 2). We
build a network of the same kind by hand, with layer sizes `(2, 2, 2, 1)`, ReLU hidden units and
a linear output logit. Its weights are small integers, so every claim about it can be checked
exactly. Write `a` and `b` for the two input bits.

* Layer 1: `g = relu(a + b)` and `k = relu(a + b - 1)`. On bits, `g` takes the values
  `0, 1, 1, 2` and `k` the values `0, 0, 0, 1`.
* Layer 2: `g' = relu(g - k)` and `k' = relu(0 · g + k)`. On bits, `g'` is `a ∨ b` and `k'` is
  `a ∧ b`.
* Output: `y = g' - 2 k'`. On bits, `y` takes the values `0, 1, 1, -1`, so its prediction
  (`y > 1/2`) is `a xor b`.

The files `XorCircuits.lean`, `XorInterpretations.lean` and `XorAlignments.lean` find several
incompatible explanations of this network under each criterion of the paper.

## Main declarations

* `xorNet`: the network.
* `xorNet_stateWith_*`: its forward pass, one neuron at a time, for any kept edges and any forced
  values. `xorNet_state_*`: the same for the full network.
* `xorNet_predict`: the network computes XOR.
-/

namespace Identifiability

/-- **The XOR network**: layer sizes `(2, 2, 2, 1)`. Layer 1 computes `g = relu(a + b)` and
`k = relu(a + b - 1)`. Layer 2 computes `g' = relu(g - k)` and `k' = relu(0 · g + k)`. The output
is the linear logit `y = g' - 2 k'`. -/
noncomputable def xorNet : MLP where
  depth := 3
  width l := if l = 3 then 1 else 2
  weight l i j := match l, i, j with
    | 0, 0, _ => 1
    | 0, 1, _ => 1
    | 1, 0, 0 => 1
    | 1, 0, 1 => -1
    | 1, 1, 1 => 1
    | 2, 0, 0 => 1
    | 2, 0, 1 => -2
    | _, _, _ => 0
  bias l i := if l = 0 ∧ i = 1 then -1 else 0
  act l := if l = 2 then id else relu

/-- The XOR network has three weight layers. -/
@[simp] theorem xorNet_depth : xorNet.depth = 3 := rfl

/-- The XOR network has widths `2, 2, 2, 1`. -/
@[simp] theorem xorNet_width (l : ℕ) : xorNet.width l = if l = 3 then 1 else 2 := rfl

/-! ## The forward pass, neuron by neuron -/

section Forward

variable (keep : Neuron → Neuron → Prop) (f : Neuron → Option ℝ) (x : ℕ → ℝ)

/-- The input neurons read the input unless forced. -/
theorem xorNet_stateWith_input (i : ℕ) : xorNet.stateWith keep f x (0, i) = (f (0, i)).getD (x i) :=
  rfl

open Classical in
/-- Neuron `g = (1, 0)`: `relu(a + b)` over the kept edges. -/
theorem xorNet_stateWith_g : xorNet.stateWith keep f x (1, 0) = (f (1, 0)).getD
    (relu ((if keep (0, 0) (1, 0) then xorNet.stateWith keep f x (0, 0) else 0) +
      (if keep (0, 1) (1, 0) then xorNet.stateWith keep f x (0, 1) else 0))) := by
  simp [MLP.stateWith, MLP.layer, xorNet, Finset.sum_range_succ]

open Classical in
/-- Neuron `k = (1, 1)`: `relu(a + b - 1)` over the kept edges. -/
theorem xorNet_stateWith_k : xorNet.stateWith keep f x (1, 1) = (f (1, 1)).getD
    (relu (-1 + ((if keep (0, 0) (1, 1) then xorNet.stateWith keep f x (0, 0) else 0) +
      (if keep (0, 1) (1, 1) then xorNet.stateWith keep f x (0, 1) else 0)))) := by
  simp [MLP.stateWith, MLP.layer, xorNet, Finset.sum_range_succ]

open Classical in
/-- Neuron `g' = (2, 0)`: `relu(g - k)` over the kept edges. -/
theorem xorNet_stateWith_g' : xorNet.stateWith keep f x (2, 0) = (f (2, 0)).getD
    (relu ((if keep (1, 0) (2, 0) then xorNet.stateWith keep f x (1, 0) else 0) +
      (if keep (1, 1) (2, 0) then -xorNet.stateWith keep f x (1, 1) else 0))) := by
  simp [MLP.stateWith, MLP.layer, xorNet, Finset.sum_range_succ]

open Classical in
/-- Neuron `k' = (2, 1)`: `relu(0 · g + k)` over the kept edges. -/
theorem xorNet_stateWith_k' : xorNet.stateWith keep f x (2, 1) = (f (2, 1)).getD
    (relu (if keep (1, 1) (2, 1) then xorNet.stateWith keep f x (1, 1) else 0)) := by
  simp [MLP.stateWith, MLP.layer, xorNet, Finset.sum_range_succ]

open Classical in
/-- Neuron `y = (3, 0)`: the logit `g' - 2 k'` over the kept edges. -/
theorem xorNet_stateWith_y : xorNet.stateWith keep f x (3, 0) = (f (3, 0)).getD
    ((if keep (2, 0) (3, 0) then xorNet.stateWith keep f x (2, 0) else 0) +
      (if keep (2, 1) (3, 0) then -2 * xorNet.stateWith keep f x (2, 1) else 0)) := by
  simp [MLP.stateWith, MLP.layer, xorNet, Finset.sum_range_succ]

end Forward

section State

variable (f : Neuron → Option ℝ) (x : ℕ → ℝ)

/-- The full network's input neuron `a = (0, 0)`. -/
theorem xorNet_state_a : xorNet.state f x (0, 0) = (f (0, 0)).getD (x 0) := rfl

/-- The full network's input neuron `b = (0, 1)`. -/
theorem xorNet_state_b : xorNet.state f x (0, 1) = (f (0, 1)).getD (x 1) := rfl

/-- The full network's neuron `g = relu(a + b)`. -/
theorem xorNet_state_g : xorNet.state f x (1, 0) =
    (f (1, 0)).getD (relu (xorNet.state f x (0, 0) + xorNet.state f x (0, 1))) := by
  simp only [MLP.state, xorNet_stateWith_g, ite_true]

/-- The full network's neuron `k = relu(a + b - 1)`. -/
theorem xorNet_state_k : xorNet.state f x (1, 1) =
    (f (1, 1)).getD (relu (-1 + (xorNet.state f x (0, 0) + xorNet.state f x (0, 1)))) := by
  simp only [MLP.state, xorNet_stateWith_k, ite_true]

/-- The full network's neuron `g' = relu(g - k)`. -/
theorem xorNet_state_g' : xorNet.state f x (2, 0) =
    (f (2, 0)).getD (relu (xorNet.state f x (1, 0) + -xorNet.state f x (1, 1))) := by
  simp only [MLP.state, xorNet_stateWith_g', ite_true]

/-- The full network's neuron `k' = relu(k)`. -/
theorem xorNet_state_k' : xorNet.state f x (2, 1) =
    (f (2, 1)).getD (relu (xorNet.state f x (1, 1))) := by
  simp only [MLP.state, xorNet_stateWith_k', ite_true]

/-- The full network's output logit `y = g' - 2 k'`. -/
theorem xorNet_state_y : xorNet.state f x (3, 0) =
    (f (3, 0)).getD (xorNet.state f x (2, 0) + -2 * xorNet.state f x (2, 1)) := by
  simp only [MLP.state, xorNet_stateWith_y, ite_true]

end State

/-- The unforced forward pass on a pair of bits: the input neurons hold the bits as `0` or `1`. -/
theorem xorNet_state_bits (a b : Bool) :
    xorNet.state (fun _ ↦ none) (bitInput (a, b)) (0, 0) = (if a then 1 else 0) ∧
    xorNet.state (fun _ ↦ none) (bitInput (a, b)) (0, 1) = (if b then 1 else 0) := by
  simp [xorNet_state_a, xorNet_state_b, bitInput]

/-- **The network computes XOR.** On every pair of bits, the prediction of the output logit is
`a xor b`. -/
theorem xorNet_predict (a b : Bool) :
    predict (xorNet.state (fun _ ↦ none) (bitInput (a, b)) (3, 0)) = xor a b := by
  simp only [xorNet_state_y, xorNet_state_g', xorNet_state_k', xorNet_state_g, xorNet_state_k,
    xorNet_state_a, xorNet_state_b, Option.getD_none]
  cases a <;> cases b <;> norm_num [bitInput, relu, predict]

end Identifiability
