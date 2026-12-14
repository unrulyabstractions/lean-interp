import LeanInterp.BooleanCircuits.ToyStudy

/-!
# Networks with integer weights, checked by computation

The exact results for the toy architecture `2 → 3 → 3 → 1` need explicit witness networks, and
for each witness we must check all 64 node masks on all four inputs. Real numbers cannot be
compared by computation in Lean. So we write the witnesses with integer weights and evaluate them
over the integers.

The ReLU and the Heaviside step send integers to integers. So for an integer network, every
real value inside the network is the image of an integer value of the same network evaluated
over `ℤ` (`IntTwoLayerNet.logit_toReal`). Perfectness of a mask then becomes a decidable
statement about integers (`IntTwoLayerNet.perfect_toReal_iff`), which `decide` checks.

## Main declarations

* `IntTwoLayerNet`, `IntTwoLayerNet.toReal`: an integer network and the real network it denotes.
* `IntTwoLayerNet.logit`, `IntTwoLayerNet.perfectB`: evaluation over `ℤ` and a Boolean test of
  perfectness.
* `reluInt`, `stepInt`: the ReLU and the Heaviside step on integers.
* `IntTwoLayerNet.logit_toReal`, `IntTwoLayerNet.perfect_toReal_iff`: the transfer to `ℝ`.
* `IntTwoLayerNet.flip`, `IntTwoLayerNet.perfectB_flip`: a witness for XOR gives one for XNOR.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- A **network with two hidden layers and integer weights**. The fields match those of
`TwoLayerNet`. -/
structure IntTwoLayerNet (h₁ h₂ : ℕ) where
  /-- The weight from input `j` to first-layer neuron `i`. -/
  inWeight : Fin h₁ → Fin 2 → ℤ
  /-- The bias of first-layer neuron `i`. -/
  inBias : Fin h₁ → ℤ
  /-- The weight from first-layer neuron `i` to second-layer neuron `k`. -/
  midWeight : Fin h₂ → Fin h₁ → ℤ
  /-- The bias of second-layer neuron `k`. -/
  midBias : Fin h₂ → ℤ
  /-- The weight from second-layer neuron `k` to the output. -/
  outWeight : Fin h₂ → ℤ
  /-- The output bias. -/
  outBias : ℤ

/-- The integer value of a bit: `1` for `true` and `0` for `false`. -/
def bitInt (b : Bool) : ℤ := if b then 1 else 0

/-- The real value of a bit is the cast of its integer value. -/
theorem bitValue_eq_cast (b : Bool) : bitValue b = (bitInt b : ℝ) := by
  cases b <;> simp [bitInt]

/-- The **ReLU on integers**: `max z 0`. -/
def reluInt (z : ℤ) : ℤ := max z 0

/-- The **Heaviside step on integers**: `1` on positive integers and `0` elsewhere. -/
def stepInt (z : ℤ) : ℤ := if 0 < z then 1 else 0

/-- The real ReLU of an integer is the cast of the integer ReLU. -/
theorem relu_intCast (z : ℤ) : relu (z : ℝ) = (reluInt z : ℝ) := by
  simp [relu, reluInt]

/-- The real Heaviside step of an integer is the cast of the integer step. -/
theorem heaviside_intCast (z : ℤ) : heaviside (z : ℝ) = (stepInt z : ℝ) := by
  unfold heaviside stepInt
  split_ifs with h₁ h₂ h₂ <;> simp_all

/-- The four inputs, in the order `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
def allInputs : List Input := [![false, false], ![false, true], ![true, false], ![true, true]]

/-- A statement holds for every input exactly when it holds for the four inputs of
`allInputs`. -/
theorem forall_input_iff_allInputs {P : Input → Prop} : (∀ x, P x) ↔ ∀ x ∈ allInputs, P x := by
  rw [Input.forall_iff]
  simp [allInputs]

namespace IntTwoLayerNet

variable {h₁ h₂ : ℕ} (N : IntTwoLayerNet h₁ h₂)

/-- The real network with the same weights. -/
def toReal : TwoLayerNet h₁ h₂ where
  inWeight i j := N.inWeight i j
  inBias i := N.inBias i
  midWeight k i := N.midWeight k i
  midBias k := N.midBias k
  outWeight k := N.outWeight k
  outBias := N.outBias

variable (τ : ℤ → ℤ)

/-- The pre-activation of first-layer neuron `i`, over the integers. -/
def preact (i : Fin h₁) (x : Input) : ℤ := N.inBias i + ∑ j, N.inWeight i j * bitInt (x j)

/-- The value of second-layer neuron `k` with first-layer mask `M₁`, over the integers, for an
integer activation `τ`. -/
def hidden₂ (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) : ℤ :=
  τ (N.midBias k + ∑ i ∈ M₁, N.midWeight k i * τ (N.preact i x))

/-- The masked logit of the node mask `(M₁, M₂)`, over the integers. -/
def logit (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) : ℤ :=
  N.outBias + ∑ k ∈ M₂, N.outWeight k * N.hidden₂ τ M₁ k x

/-- A Boolean test of perfectness: on each of the four inputs the logit is positive exactly when
`g` is `1`. -/
def perfectB (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) : Bool :=
  allInputs.all fun x ↦ decide (0 < N.logit τ M₁ M₂ x) == g x

variable {τ} {σ : ℝ → ℝ}

/-- The real pre-activation of a first-layer neuron is the cast of the integer one. -/
theorem toReal_preact (i : Fin h₁) (x : Input) : N.toReal.preact i x = (N.preact i x : ℝ) := by
  simp [TwoLayerNet.preact, preact, toReal, bitValue_eq_cast]

/-- **Transfer of a second-layer value.** If `σ` agrees with `τ` on integers, the value of a
second-layer neuron of the real network is the cast of the integer value. -/
theorem toReal_hidden₂ (hστ : ∀ z : ℤ, σ z = τ z) (M₁ : Finset (Fin h₁)) (k : Fin h₂)
    (x : Input) : N.toReal.hidden₂ σ M₁ k x = (N.hidden₂ τ M₁ k x : ℝ) := by
  have hin : N.toReal.midBias k + ∑ i ∈ M₁, N.toReal.midWeight k i * σ (N.toReal.preact i x) =
      ((N.midBias k + ∑ i ∈ M₁, N.midWeight k i * τ (N.preact i x) : ℤ) : ℝ) := by
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [toReal_preact, hστ]
    rfl
  rw [TwoLayerNet.hidden₂, hin, hστ, hidden₂]

/-- **Transfer of the logit.** If the real activation `σ` agrees with `τ` on integers, the masked
logit of the real network is the cast of the integer logit. -/
theorem logit_toReal (hστ : ∀ z : ℤ, σ z = τ z) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂))
    (x : Input) : N.toReal.logit σ M₁ M₂ x = (N.logit τ M₁ M₂ x : ℝ) := by
  simp only [TwoLayerNet.logit, logit, N.toReal_hidden₂ hστ]
  push_cast
  rfl

/-- **Transfer of perfectness.** If `σ` agrees with `τ` on integers, a mask of the real network
is perfect exactly when the integer test `perfectB` says so. -/
theorem perfect_toReal_iff (hστ : ∀ z : ℤ, σ z = τ z) (M₁ : Finset (Fin h₁))
    (M₂ : Finset (Fin h₂)) (g : Gate) :
    N.toReal.Perfect σ M₁ M₂ g ↔ N.perfectB τ M₁ M₂ g = true := by
  simp only [TwoLayerNet.Perfect, perfectB, List.all_eq_true, beq_iff_eq]
  rw [forall_input_iff_allInputs]
  refine forall₂_congr fun x _ ↦ ?_
  simp only [N.logit_toReal hστ, outputBit, Int.cast_pos]

/-- The transfer for the ReLU. -/
theorem perfect_toReal_relu_iff (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) :
    N.toReal.Perfect relu M₁ M₂ g ↔ N.perfectB reluInt M₁ M₂ g = true :=
  N.perfect_toReal_iff relu_intCast M₁ M₂ g

/-- The transfer for the Heaviside step. -/
theorem perfect_toReal_heaviside_iff (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) :
    N.toReal.Perfect heaviside M₁ M₂ g ↔ N.perfectB stepInt M₁ M₂ g = true :=
  N.perfect_toReal_iff heaviside_intCast M₁ M₂ g

/-! ## From XOR to XNOR -/

/-- The **flipped network**: output weights `-2 uₖ` and output bias `1 - 2c`. Its logit is
`1 - 2L` for every mask, so on integer logits it is positive exactly when `L ≤ 0`. -/
def flip : IntTwoLayerNet h₁ h₂ :=
  { N with outWeight := fun k ↦ -2 * N.outWeight k, outBias := 1 - 2 * N.outBias }

/-- Flipping changes only the output layer, so the hidden values stay the same. -/
theorem hidden₂_flip (τ : ℤ → ℤ) (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) :
    N.flip.hidden₂ τ M₁ k x = N.hidden₂ τ M₁ k x :=
  rfl

/-- The flipped network has logit `1 - 2L`. -/
theorem logit_flip (τ : ℤ → ℤ) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    N.flip.logit τ M₁ M₂ x = 1 - 2 * N.logit τ M₁ M₂ x := by
  simp only [logit, hidden₂_flip]
  simp only [flip, mul_assoc, ← Finset.mul_sum]
  ring

/-- A mask of the flipped network is perfect for XNOR exactly when the same mask of the original
network is perfect for XOR. -/
theorem perfectB_flip (τ : ℤ → ℤ) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) :
    N.flip.perfectB τ M₁ M₂ xnorGate = N.perfectB τ M₁ M₂ xorGate := by
  simp only [perfectB, logit_flip]
  refine List.all_congr rfl fun x ↦ ?_
  have hpos : (0 < 1 - 2 * N.logit τ M₁ M₂ x) ↔ ¬ (0 < N.logit τ M₁ M₂ x) := by omega
  have hdec : decide (0 < 1 - 2 * N.logit τ M₁ M₂ x) = !decide (0 < N.logit τ M₁ M₂ x) := by
    rw [← decide_not]
    exact decide_eq_decide.2 hpos
  rw [hdec, xnorGate, xorGate]
  cases decide (0 < N.logit τ M₁ M₂ x) <;> cases xor (x 0) (x 1) <;> rfl

end IntTwoLayerNet

end BooleanCircuits
