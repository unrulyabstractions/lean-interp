import LeanInterp.BooleanCircuits.ToyRelabel
import LeanInterp.BooleanCircuits.ToyTanhCert

/-!
# With `tanh`, the same 39 patterns as with the ReLU

The toy study trains its `2 → 3 → 3 → 1` networks with `tanh`. `ToyRealizable.lean` classifies
which of the 48 patterns can be the unique perfect pattern for the ReLU (39 patterns, all shapes
but `(1, 1)`) and for the Heaviside step (27 patterns). Here we prove that, for XOR and XNOR,
`tanh` realizes exactly the same 39 patterns as the ReLU (`patternRealizable_tanh_iff`).

The direction that rules out shape `(1, 1)` holds for every monotone activation
(`PatternRealizable.shape_ne`), and `tanh` is monotone. The direction that builds networks needs
one witness per shape. Each witness below has weights that are multiples of `1/4`. Its unique
perfect pattern is `firstPattern` of its shape, which keeps the first neurons of each layer. A
numerical search found the weights. The search is not part of any proof. Lean checks each
witness with interval arithmetic (`RatTwoLayerNet.certB`, `ToyTanhCert.lean`) and the certified
bounds on `tanh` of `ToyTanhEnclosure.lean`, all by computation in the kernel. Relabeling the
neurons moves the unique perfect pattern to every pattern of the same shape
(`TwoLayerNet.UniquePerfectPattern.relabel`). Negating the output layer turns a witness for XOR
into one for XNOR.

The shapes `(1, 2)` and `(1, 3)` separate `tanh` from the step. With the step, a lone
first-layer neuron passes on one bit, and one bit cannot determine XOR. A lone `tanh` neuron can
take up to four values on the four inputs. In the `(1, 2)` witness the kept neuron has equal input
weights. So `01` and `10` give one value, which lies between the values at `00` and `11`. XOR is
`1` exactly at that middle value. Two second-layer neurons make the logit positive there and
negative at both ends.

## Main declarations

* `tanhNet12`, `tanhNet13`, `tanhNet21`, `tanhNet22`, `tanhNet23`, `tanhNet31`, `tanhNet32`,
  `tanhBase`, and their certificates `tanhNet12_certB` … `tanhNet32_certB`.
* `patternRealizable_of_strictUniquePattern`: from one strict witness per shape to every pattern,
  for XOR and XNOR, for any activation.
* `patternRealizable_tanh_iff`, `patternRealizable_tanh_iff_relu`, `singleDeletion_unsound_tanh`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## The seven base witnesses -/

/-- A `tanh` network whose unique perfect pattern has shape `(1, 2)`: it keeps first-layer neuron
`0` and second-layer neurons `0, 1`. Neuron `0` has pre-activation `-3/2 (x₀ + x₁) + 3/2`, so the
inputs `01` and `10` give the same value. -/
def tanhNet12 : RatTwoLayerNet 3 3 where
  inWeight := ![![-3/2, -3/2], ![-1, 2], ![-1/2, 5/2]]
  inBias := ![3/2, 0, -1]
  midWeight := ![![1, -1, 2], ![-5, -2, 1], ![-5/2, 2, 1/2]]
  midBias := ![0, 3/2, -5/2]
  outWeight := ![3/2, 1, -2]
  outBias := -1/2

/-- A `tanh` network whose unique perfect pattern has shape `(1, 3)`: it keeps first-layer neuron
`0` and all three second-layer neurons. Neuron `0` has pre-activation `3/2 x₀ - x₁`, so the inputs
`01` and `10` give its two extreme values. -/
def tanhNet13 : RatTwoLayerNet 3 3 where
  inWeight := ![![3/2, -1], ![3/2, -1/2], ![-1, 2]]
  inBias := ![0, 1/2, -3/2]
  midWeight := ![![-2, -1/2, 1/2], ![-3, -1/2, 0], ![0, 9/2, -7/2]]
  midBias := ![3/2, 0, -3/2]
  outWeight := ![-7/2, 2, -3/2]
  outBias := 1

/-- A `tanh` network whose unique perfect pattern has shape `(2, 1)`: it keeps first-layer neurons
`0, 1` and second-layer neuron `0`. -/
def tanhNet21 : RatTwoLayerNet 3 3 where
  inWeight := ![![-2, 3/2], ![-2, 2], ![-3/2, -1/2]]
  inBias := ![-1/2, 1/2, -1]
  midWeight := ![![-5/2, 2, 3/2], ![1, 7/2, -3], ![0, 1/2, -4]]
  midBias := ![-1/2, 1, -2]
  outWeight := ![-3/2, -5/2, 2]
  outBias := 1

/-- A `tanh` network whose unique perfect pattern has shape `(2, 2)`: it keeps first-layer neurons
`0, 1` and second-layer neurons `0, 1`. -/
def tanhNet22 : RatTwoLayerNet 3 3 where
  inWeight := ![![-7/2, 3], ![-1, 1], ![0, 1]]
  inBias := ![-1/2, 1/2, 1]
  midWeight := ![![1, -1/2, -1], ![-1/2, -4, 0], ![-3/2, 1, 3]]
  midBias := ![3/2, -1, 3/2]
  outWeight := ![4, 2, 1]
  outBias := -3/2

/-- A `tanh` network whose unique perfect pattern has shape `(2, 3)`: it keeps first-layer neurons
`0, 1` and all three second-layer neurons. This pattern removes exactly one neuron, so the
single-deletion test detects it. -/
def tanhNet23 : RatTwoLayerNet 3 3 where
  inWeight := ![![-1, -1], ![-3/2, -3/2], ![1, -2]]
  inBias := ![1, 1/2, -1/2]
  midWeight := ![![-2, -1/2, 5/2], ![-1, -3, 1/2], ![3/2, 0, 3]]
  midBias := ![0, -1/2, 1/2]
  outWeight := ![-1, 5/2, 2]
  outBias := -1

/-- A `tanh` network whose unique perfect pattern has shape `(3, 1)`: it keeps all three
first-layer neurons and second-layer neuron `0`. -/
def tanhNet31 : RatTwoLayerNet 3 3 where
  inWeight := ![![-3/2, -13/4], ![-11/4, -1], ![1/2, 1/2]]
  inBias := ![3/4, 1/4, -1/4]
  midWeight := ![![3/4, 1/2, 2], ![0, -1, 1/4], ![1/2, 0, -1/4]]
  midBias := ![0, 1, 3/2]
  outWeight := ![-5/2, 3/2, -2]
  outBias := -1/4

/-- A `tanh` network whose unique perfect pattern has shape `(3, 2)`: it keeps all three
first-layer neurons and second-layer neurons `0, 1`. This pattern removes exactly one neuron, so
the single-deletion test detects it. -/
def tanhNet32 : RatTwoLayerNet 3 3 where
  inWeight := ![![5/4, -3], ![-15/4, -1/2], ![3/2, 1]]
  inBias := ![3/4, 1, -1]
  midWeight := ![![-3/4, 3, -11/4], ![-11/4, -7/2, 3/4], ![-5/4, -1/2, 1/2]]
  midBias := ![-2, -11/4, 5/4]
  outWeight := ![-5/4, -9/4, 2]
  outBias := -3/2

/-- A strongly non-degenerate `tanh` witness of shape `(1, 3)`: unlike `tanhNet13` (whose kept
second-layer neuron `2` has zero weight from first-layer neuron `0`), every kept second-layer
neuron reads neuron `0`, is non-constant and pairwise distinct under `M₁ = {0}`, and every neuron
is individually causally active in the full network. -/
def strongTanhNet13 : RatTwoLayerNet 3 3 where
  inWeight := ![![-3/2, -3/2], ![-1, 3/2], ![0, -3/2]]
  inBias := ![3/2, 1, 0]
  midWeight := ![![3, 1, 1/2], ![-3, 3/2, 1], ![-1, -1, -3/2]]
  midBias := ![-3/2, -1/2, -2]
  outWeight := ![-2, -2, 2]
  outBias := 1

/-- The `tanh` base witness for each shape. Shape `(1, 1)` has no witness, and `(3, 3)` is the
full mask. The last case returns `tanhNet32` and is never used. -/
def tanhBase : ℕ × ℕ → RatTwoLayerNet 3 3
  | (1, 2) => tanhNet12
  | (1, 3) => tanhNet13
  | (2, 1) => tanhNet21
  | (2, 2) => tanhNet22
  | (2, 3) => tanhNet23
  | (3, 1) => tanhNet31
  | (3, 2) => tanhNet32
  | _ => tanhNet32

/-! ## The certificates, checked in the kernel

Each certificate below evaluates, by computation in the kernel, the interval logits of the full
mask and the 48 patterns on all four inputs. -/

/-- The `(1, 2)` witness passes the interval certificate for XOR: its first pattern is the strict
unique perfect pattern. -/
theorem tanhNet12_certB :
    (tanhBase (1, 2)).certB tanhEnclosure xorGate (firstPattern (1, 2)) = true := by
  decide +kernel

/-- The `(1, 3)` witness passes the interval certificate for XOR. -/
theorem tanhNet13_certB :
    (tanhBase (1, 3)).certB tanhEnclosure xorGate (firstPattern (1, 3)) = true := by
  decide +kernel

/-- The strongly non-degenerate `(1, 3)` `tanh` witness passes the interval certificate for XOR. -/
theorem strongTanhNet13_certB :
    strongTanhNet13.certB tanhEnclosure xorGate (firstPattern (1, 3)) = true := by
  decide +kernel

/-- The `(2, 1)` witness passes the interval certificate for XOR. -/
theorem tanhNet21_certB :
    (tanhBase (2, 1)).certB tanhEnclosure xorGate (firstPattern (2, 1)) = true := by
  decide +kernel

/-- The `(2, 2)` witness passes the interval certificate for XOR. -/
theorem tanhNet22_certB :
    (tanhBase (2, 2)).certB tanhEnclosure xorGate (firstPattern (2, 2)) = true := by
  decide +kernel

/-- The `(2, 3)` witness passes the interval certificate for XOR. -/
theorem tanhNet23_certB :
    (tanhBase (2, 3)).certB tanhEnclosure xorGate (firstPattern (2, 3)) = true := by
  decide +kernel

/-- The `(3, 1)` witness passes the interval certificate for XOR. -/
theorem tanhNet31_certB :
    (tanhBase (3, 1)).certB tanhEnclosure xorGate (firstPattern (3, 1)) = true := by
  decide +kernel

/-- The `(3, 2)` witness passes the interval certificate for XOR. -/
theorem tanhNet32_certB :
    (tanhBase (3, 2)).certB tanhEnclosure xorGate (firstPattern (3, 2)) = true := by
  decide +kernel

/-- Every pattern of shape other than `(1, 1)` has one of the seven witnessed shapes. -/
theorem toyShape_cases :
    ∀ k : Fin 48, toyShape k ≠ (1, 1) →
      toyShape k = (1, 2) ∨ toyShape k = (1, 3) ∨ toyShape k = (2, 1) ∨ toyShape k = (2, 2) ∨
        toyShape k = (2, 3) ∨ toyShape k = (3, 1) ∨ toyShape k = (3, 2) := by
  decide

/-- **The base witness of every allowed shape passes its certificate.** -/
theorem tanhBase_certB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (tanhBase (toyShape k)).certB tanhEnclosure xorGate (firstPattern (toyShape k)) = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h]
  exacts [tanhNet12_certB, tanhNet13_certB, tanhNet21_certB, tanhNet22_certB, tanhNet23_certB,
    tanhNet31_certB, tanhNet32_certB]

/-! ## From one witness per shape to every pattern -/

/-- **One strict witness per shape gives every pattern of the shape**, for XOR and XNOR and any
activation. If `N` has the first pattern of the shape of `k` as its strict unique perfect pattern
for XOR, then relabeling `N` gives `k` for XOR, and negating its output layer first gives `k` for
XNOR. -/
theorem patternRealizable_of_strictUniquePattern {σ : ℝ → ℝ} {N : TwoLayerNet 3 3} {k : Fin 48}
    (hk : toyShape k ≠ (1, 1)) (hN : N.StrictUniquePattern σ xorGate (firstPattern (toyShape k)))
    {g : Gate} (hg : IsXorLike g) : PatternRealizable σ g k := by
  have hρ₁ := layerRelabel_injective (toyLayerMasks k).1
  have hρ₂ := layerRelabel_injective (toyLayerMasks k).2
  have himage := image_layerRelabel_toyNodeMask k hk
  rcases hg with rfl | rfl
  · exact ⟨_, hN.uniquePerfectPattern.relabel hρ₁ hρ₂ himage⟩
  · -- `xnorGate` is `fun x ↦ !xorGate x` by definition.
    have hneg : N.negOut.StrictUniquePattern σ xnorGate (firstPattern (toyShape k)) := hN.negOut
    exact ⟨_, hneg.uniquePerfectPattern.relabel hρ₁ hρ₂ himage⟩

/-! ## The classification for `tanh` -/

/-- **The `tanh` classification.** For XOR or XNOR, pattern `k` is the unique perfect pattern of
some perfect `tanh` network `2 → 3 → 3 → 1` exactly when its shape is not `(1, 1)`. These are the
same 39 patterns as for the ReLU. -/
theorem patternRealizable_tanh_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable Real.tanh g k ↔ toyShape k ≠ (1, 1) :=
  ⟨fun h ↦ h.shape_ne Real.tanh_monotone hg, fun hk ↦ patternRealizable_of_strictUniquePattern hk
    ((tanhBase (toyShape k)).strictUniquePattern_of_certB isEnclosure_tanh (tanhBase_certB hk))
    hg⟩

/-- **`tanh` and the ReLU realize the same patterns.** -/
theorem patternRealizable_tanh_iff_relu {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable Real.tanh g k ↔ PatternRealizable relu g k := by
  rw [patternRealizable_tanh_iff hg, patternRealizable_relu_iff hg]

/-- **False positives of the single-deletion test with `tanh`, for 33 patterns.** For every
pattern `k` whose shape is not `(1, 1)`, `(2, 3)` or `(3, 2)`, some perfect `tanh` network passes
the single-deletion test for XOR without being node identifiable. -/
theorem singleDeletion_unsound_tanh (k : Fin 48) (h11 : toyShape k ≠ (1, 1))
    (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.Perfect Real.tanh Finset.univ Finset.univ xorGate ∧
      N.PassesSingleDeletionTest Real.tanh xorGate ∧ ¬ N.NodeIdentifiable Real.tanh xorGate := by
  obtain ⟨N, hN⟩ := (patternRealizable_tanh_iff (Or.inl rfl) k).2 h11
  exact ⟨N, hN.1, hN.singleDeletion_unsound h23 h32⟩

/-- **Sanity check: `tanh` differs from the step.** Pattern `2` (shape `(1, 2)`) is realizable
with `tanh` for XOR and XNOR but not with the Heaviside step. Pattern `6` (shape `(1, 3)`)
is realizable with `tanh`. Pattern `0` (shape `(1, 1)`) is not. -/
theorem patternRealizable_tanh_examples :
    PatternRealizable Real.tanh xorGate 2 ∧ PatternRealizable Real.tanh xnorGate 2 ∧
      ¬ PatternRealizable heaviside xorGate 2 ∧ PatternRealizable Real.tanh xorGate 6 ∧
      ¬ PatternRealizable Real.tanh xorGate 0 := by
  simp only [patternRealizable_tanh_iff (Or.inl rfl), patternRealizable_tanh_iff (Or.inr rfl),
    patternRealizable_heaviside_iff (Or.inl rfl)]
  decide

end BooleanCircuits
