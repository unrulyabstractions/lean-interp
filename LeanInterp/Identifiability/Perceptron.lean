import LeanInterp.Identifiability.MLP

/-!
# XOR needs a hidden layer (Méloux et al., Section 3)

The paper opens its XOR example with a classical fact: "an MLP requires at least two layers to
compute the XOR function". We prove it for a network with no hidden layer. Such a network has one
output neuron that applies a monotone activation to `w₁ a + w₂ b + c`. Its prediction is then a
monotone function of `w₁ a + w₂ b + c`, so the set of inputs it labels `1` is cut out by a single
threshold.

The proof uses one identity. The pre-activations on the four inputs satisfy
`z(0,0) + z(1,1) = z(0,1) + z(1,0)`. So the larger of `z(0,0)` and `z(1,1)` is at least the smaller
of `z(0,1)` and `z(1,0)`. A monotone read-out that labels both of `(0,1)` and `(1,0)` with `1`
must then label `(0,0)` or `(1,1)` with `1` too.

## Main declarations

* `not_xor_of_monotone`: no monotone read-out of an affine function of the bits is XOR.
* `MLP.not_xor_of_depth_one`: no MLP without a hidden layer and with a monotone activation
  predicts XOR.
* `orNet_hypotheses`: a depth-one ReLU network that meets the hypotheses and computes OR.
-/

namespace Identifiability

/-- **No single threshold unit computes XOR.** For any weights `w₁`, `w₂`, bias `c` and any
monotone read-out `r` from reals to bits, the bit `r (w₁ a + w₂ b + c)` is not `a xor b` on all
four pairs of bits. -/
theorem not_xor_of_monotone (w₁ w₂ c : ℝ) {r : ℝ → Bool} (hr : Monotone r) :
    ¬ ∀ a b : Bool, r (w₁ * (if a then 1 else 0) + w₂ * (if b then 1 else 0) + c) = xor a b := by
  intro h
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  simp only [Bool.false_eq_true, ite_false, ite_true, mul_zero, mul_one, zero_add, add_zero,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at h00 h01 h10 h11
  -- `w₂ + c` and `w₁ + c` are read as `1`, `c` and `w₁ + w₂ + c` as `0`. The smaller weight `w`
  -- gives a pre-activation `w + c` below `c` (when `w ≤ 0`) or below `w₁ + w₂ + c` (when `w > 0`).
  have key : ∀ w w' : ℝ, w ≤ w' → r (w + c) = true → r c = false → r (w + w' + c) = false →
      False := by
    intro w w' hww' hw h0 h1
    rcases le_or_gt w 0 with hneg | hpos
    · have := hr (show w + c ≤ c by linarith)
      rw [hw, h0] at this
      exact absurd this (by decide)
    · have := hr (show w + c ≤ w + w' + c by linarith)
      rw [hw, h1] at this
      exact absurd this (by decide)
  rcases le_total w₁ w₂ with hw | hw
  · exact key w₁ w₂ hw h10 h00 h11
  · exact key w₂ w₁ hw h01 h00 (by rw [add_comm w₂ w₁]; exact h11)

/-- The prediction of a monotone activation is a monotone read-out. -/
theorem monotone_predict_comp {σ : ℝ → ℝ} (hσ : Monotone σ) : Monotone fun z ↦ predict (σ z) := by
  intro z z' hzz'
  refine Bool.le_iff_imp.2 fun h ↦ ?_
  simp only [predict, decide_eq_true_eq] at h ⊢
  exact lt_of_lt_of_le h (hσ hzz')

/-- **An MLP needs a hidden layer to compute XOR** (Section 3). An MLP of depth one, with two input
neurons and a monotone activation on its output layer, does not predict `a xor b` at its output
neuron `(1, 0)` on all four pairs of bits. -/
theorem MLP.not_xor_of_depth_one (N : MLP) (hwidth : N.width 0 = 2) (hσ : Monotone (N.act 0)) :
    ¬ ∀ a b : Bool, predict (N.state (fun _ ↦ none) (bitInput (a, b)) (1, 0)) = xor a b := by
  intro h
  apply not_xor_of_monotone (N.weight 0 0 0) (N.weight 0 0 1) (N.bias 0 0)
    (monotone_predict_comp hσ)
  intro a b
  rw [← h a b]
  congr 2
  simp [MLP.layer, hwidth, Finset.sum_range_succ, bitInput]
  ring

/-- A network with no hidden layer: one ReLU output neuron that reads `a + b`. -/
noncomputable def orNet : MLP where
  depth := 1
  width l := if l = 0 then 2 else 1
  weight _ _ _ := 1
  bias _ _ := 0
  act _ := relu

/-- **Sanity check: the hypotheses hold.** `orNet` has two input neurons and the monotone
activation ReLU, and it predicts `a ∨ b`. So a depth-one network computes OR but not XOR. -/
theorem orNet_hypotheses :
    orNet.width 0 = 2 ∧ Monotone (orNet.act 0) ∧
      ∀ a b : Bool, predict (orNet.state (fun _ ↦ none) (bitInput (a, b)) (1, 0)) = (a || b) := by
  refine ⟨rfl, fun _ _ h ↦ max_le_max h le_rfl, fun a b ↦ ?_⟩
  cases a <;> cases b <;>
    norm_num [orNet, MLP.state, MLP.stateWith, MLP.layer, Finset.sum_range_succ, bitInput, relu,
      predict]

end Identifiability
