import LeanInterp.BooleanCircuits.TwoLayer

/-!
# The orthant criterion for two hidden layers

A **gate** is a Boolean function of two bits. A node mask keeps some hidden neurons of a network
`2 → h₁ → h₂ → 1`. The mask is **perfect** for a gate `g` when the output bit of its logit
(`1` exactly when the logit is positive) equals `g` on all four inputs. The **orthant** of `g` is
the set of vectors in `ℝ⁴`, indexed by the four inputs, that are positive where `g` is `1` and at
most `0` where `g` is `0` (`InOrthant`, in `Basic.lean`).

A node mask `(M₁, M₂)` is perfect for `g` exactly when its vector of masked logits lies in the
orthant of `g` (`TwoLayerNet.perfect_iff_inOrthant`). This follows directly from the definition of
perfect, as for one hidden layer.

A second fact explains why the two-layer case looks like the one-layer case. Fix the first-layer
mask `M₁`. On each input `x` the kept first-layer neurons produce a vector of values, the
**first-layer output** `p(x)` (`firstLayerOutput`). A removed neuron gives `0`. The second layer
reads `p(x)` in the same way as a one-hidden-layer network reads the bits of `x`. Both are
**readouts**: an output bias plus a weighted sum of fixed features (`Readout`). The criterion holds
for every readout (`Readout.perfect_iff_inOrthant`). A one-hidden-layer network is the readout of
its hidden neurons (`OneLayerNet.perfect_iff_toReadout`). A two-layer network with first-layer
mask `M₁` is the readout of its second layer over the first-layer output of `M₁`
(`TwoLayerNet.perfect_iff_secondLayer`).

When the first-layer output is the bits themselves, the second layer is a one-hidden-layer
network, and the two-layer criterion is the one-layer criterion
(`TwoLayerNet.perfect_iff_oneLayer_of_output_eq_bits`). The ReLU network `bitPassNet` passes the
bits through its first layer and meets this hypothesis (`bitPassNet_output_eq_bits`).

## Main declarations

* `outputBit_eq_iff_inOrthant`: a logit function gives `g` iff it lies in the orthant of `g`.
* `Readout`, `Readout.Perfect`, `Readout.perfect_iff_inOrthant`.
* `OneLayerNet.toReadout`, `OneLayerNet.perfect_iff_toReadout`.
* `TwoLayerNet.firstLayerOutput`, `TwoLayerNet.secondLayer`, `TwoLayerNet.perfect_iff_secondLayer`.
* `TwoLayerNet.perfect_iff_inOrthant`: the criterion for two hidden layers.
* `TwoLayerNet.nodeIdentifiable_iff_existsUnique_inOrthant`: identifiability through the criterion.
* `TwoLayerNet.secondLayerAsOneLayer`, `TwoLayerNet.perfect_iff_oneLayer_of_output_eq_bits`,
  `bitPassNet`, `bitPassNet_perfect`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- **A logit function `v` gives `g` on all four inputs exactly when `v` lies in the orthant of
`g`.** Every orthant criterion in this folder is an instance. -/
theorem outputBit_eq_iff_inOrthant (v : Input → ℝ) (g : Gate) :
    (∀ x, outputBit (v x) = g x) ↔ InOrthant g v := by
  refine forall_congr' fun x ↦ ?_
  cases g x <;> simp

/-! ## Readouts -/

/-- A **readout** of width `w`: fixed features `φᵢ : Input → ℝ`, output weights `uᵢ` and an
output bias `c`. Its logit is `c + ∑ᵢ uᵢ φᵢ(x)`. The hidden layer of a one-layer network and the
second layer of a two-layer network are both readouts. -/
structure Readout (w : ℕ) where
  /-- The feature `φᵢ`: the value of hidden neuron `i` on each input. -/
  feature : Fin w → Input → ℝ
  /-- The weight `uᵢ` from neuron `i` to the output. -/
  outWeight : Fin w → ℝ
  /-- The output bias `c`. -/
  outBias : ℝ

namespace Readout

variable {w : ℕ} (R : Readout w)

/-- The masked logit `c + ∑_{i ∈ M} uᵢ φᵢ(x)` of a readout. -/
def logit (M : Finset (Fin w)) (x : Input) : ℝ := R.outBias + ∑ i ∈ M, R.outWeight i * R.feature i x

/-- A mask `M` of a readout is **perfect** for `g` when its output bit equals `g` on all four
inputs. -/
def Perfect (M : Finset (Fin w)) (g : Gate) : Prop := ∀ x, outputBit (R.logit M x) = g x

/-- **The orthant criterion for readouts.** A mask is perfect for `g` exactly when its vector of
masked logits lies in the half-open orthant of `g`. -/
theorem perfect_iff_inOrthant (M : Finset (Fin w)) (g : Gate) :
    R.Perfect M g ↔ InOrthant g (R.logit M) :=
  outputBit_eq_iff_inOrthant _ g

end Readout

/-- A one-hidden-layer network as a readout: the features are the hidden values
`σ(aᵢ · x + bᵢ)`. -/
def OneLayerNet.toReadout {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w) : Readout w where
  feature i x := σ (N.preact i x)
  outWeight := N.outWeight
  outBias := N.outBias

/-- A mask of a one-hidden-layer network is perfect exactly when it is perfect for the readout of
its hidden neurons. With `Readout.perfect_iff_inOrthant` this gives back
`OneLayerNet.perfect_iff_inOrthant`. -/
theorem OneLayerNet.perfect_iff_toReadout {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w)
    (M : Finset (Fin w)) (g : Gate) : N.Perfect σ M g ↔ (N.toReadout σ).Perfect M g :=
  Iff.rfl

/-! ## The second layer as a readout of the first-layer output -/

namespace TwoLayerNet

variable {h₁ h₂ : ℕ} (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂)

/-- The **first-layer output** of the mask `M₁` on input `x`: the value `σ(aᵢ · x + bᵢ)` of each
kept first-layer neuron, and `0` for each removed one. -/
noncomputable def firstLayerOutput (M₁ : Finset (Fin h₁)) (x : Input) (i : Fin h₁) : ℝ :=
  if i ∈ M₁ then σ (N.preact i x) else 0

/-- The **second layer over a first-layer output** `p`: the readout whose feature `k` is the value
`σ(dₖ + ∑ᵢ Vₖᵢ pᵢ(x))` of second-layer neuron `k` when the first layer outputs `p(x)`. -/
def secondLayer (p : Input → Fin h₁ → ℝ) : Readout h₂ where
  feature k x := σ (N.midBias k + ∑ i, N.midWeight k i * p x i)
  outWeight := N.outWeight
  outBias := N.outBias

/-- The masked second-layer value is the feature of the second layer over the first-layer
output: removed first-layer neurons contribute `0`. -/
theorem hidden₂_eq_secondLayer (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) :
    N.hidden₂ σ M₁ k x = (N.secondLayer σ (N.firstLayerOutput σ M₁)).feature k x := by
  simp only [hidden₂, secondLayer, firstLayerOutput, mul_ite, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- The masked logit of `(M₁, M₂)` is the logit of `M₂` in the second layer over the
first-layer output of `M₁`. -/
theorem logit_eq_secondLayer (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    N.logit σ M₁ M₂ x = (N.secondLayer σ (N.firstLayerOutput σ M₁)).logit M₂ x := by
  simp only [logit, Readout.logit, hidden₂_eq_secondLayer]
  rfl

/-- **For a fixed first-layer mask, the second layer is a readout.** The mask `(M₁, M₂)` is
perfect exactly when `M₂` is perfect for the second layer over the first-layer output of
`M₁`. -/
theorem perfect_iff_secondLayer (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) :
    N.Perfect σ M₁ M₂ g ↔ (N.secondLayer σ (N.firstLayerOutput σ M₁)).Perfect M₂ g := by
  simp only [Perfect, Readout.Perfect, logit_eq_secondLayer]

/-- **The orthant criterion for two hidden layers.** A node mask `(M₁, M₂)` is perfect for `g`
exactly when its vector of masked logits
`L(x) = c + ∑_{k ∈ M₂} uₖ σ(dₖ + ∑_{i ∈ M₁} Vₖᵢ σ(aᵢ · x + bᵢ))` lies in the half-open orthant of
`g`. -/
theorem perfect_iff_inOrthant (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) :
    N.Perfect σ M₁ M₂ g ↔ InOrthant g (fun x ↦ N.logit σ M₁ M₂ x) :=
  outputBit_eq_iff_inOrthant _ g

/-- **Node identifiability through the criterion.** A two-layer network is node identifiable for
`g` exactly when one node mask, and no other, has its logit vector in the orthant of `g`. -/
theorem nodeIdentifiable_iff_existsUnique_inOrthant (g : Gate) :
    N.NodeIdentifiable σ g ↔
      ∃! M : Finset (Fin h₁) × Finset (Fin h₂), InOrthant g (fun x ↦ N.logit σ M.1 M.2 x) := by
  simp only [NodeIdentifiable, ← outputBit_eq_iff_inOrthant]
  rfl

/-! ## When the first layer passes the bits through -/

/-- The second layer of a network with two first-layer neurons, read as a one-hidden-layer
network on the bits: input weights `Vₖⱼ`, biases `dₖ`, output weights `uₖ`, output bias `c`. -/
def secondLayerAsOneLayer (N : TwoLayerNet 2 h₂) : OneLayerNet h₂ where
  inWeight := N.midWeight
  inBias := N.midBias
  outWeight := N.outWeight
  outBias := N.outBias

/-- **Reduction to one hidden layer.** If the first layer with mask `M₁` outputs the bits
themselves, the mask `(M₁, M₂)` is perfect exactly when `M₂` is perfect in the one-hidden-layer
network formed by the second layer. Then the orthant criteria of the two networks coincide. -/
theorem perfect_iff_oneLayer_of_output_eq_bits (N : TwoLayerNet 2 h₂) {M₁ : Finset (Fin 2)}
    (hp : N.firstLayerOutput σ M₁ = fun x j ↦ bitValue (x j)) (M₂ : Finset (Fin h₂))
    (g : Gate) : N.Perfect σ M₁ M₂ g ↔ N.secondLayerAsOneLayer.Perfect σ M₂ g := by
  rw [perfect_iff_secondLayer, hp]
  rfl

end TwoLayerNet

/-! ## A network whose first layer passes the bits through -/

/-- A ReLU network `2 → 2 → 2 → 1`. Its first layer computes `relu(x₀) = x₀` and
`relu(x₁) = x₁`. Its second layer computes `relu(x₀ + x₁)` and `relu(x₀ + x₁ - 1)`, and the logit
is `relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - 1/2`, whose output bit is XOR. -/
noncomputable def bitPassNet : TwoLayerNet 2 2 where
  inWeight := ![![1, 0], ![0, 1]]
  inBias _ := 0
  midWeight _ _ := 1
  midBias := ![0, -1]
  outWeight := ![1, -2]
  outBias := -1/2

/-- **Sanity check: the hypothesis of the reduction holds.** With both first-layer neurons kept,
the first-layer output of `bitPassNet` is the pair of bits. -/
theorem bitPassNet_output_eq_bits :
    bitPassNet.firstLayerOutput relu Finset.univ = fun x j ↦ bitValue (x j) := by
  have hnn : ∀ b, 0 ≤ bitValue b := fun b ↦ by cases b <;> norm_num [bitValue]
  funext x j
  simp only [TwoLayerNet.firstLayerOutput, Finset.mem_univ, ite_true, TwoLayerNet.preact,
    Fin.sum_univ_two]
  fin_cases j <;> simp [bitPassNet, relu, hnn]

/-- `bitPassNet` computes XOR. We prove it through the reduction: its second layer is a
one-hidden-layer network that computes XOR. -/
theorem bitPassNet_perfect : bitPassNet.Perfect relu Finset.univ Finset.univ xorGate := by
  rw [bitPassNet.perfect_iff_oneLayer_of_output_eq_bits relu bitPassNet_output_eq_bits,
    OneLayerNet.perfect_iff_inOrthant, InOrthant, Input.forall_iff]
  norm_num [OneLayerNet.contribution, OneLayerNet.preact_eq, TwoLayerNet.secondLayerAsOneLayer,
    bitPassNet, relu, xorGate]

/-- **Sanity check of the criterion on `bitPassNet`.** The full mask lies in the orthant of XOR.
The mask that drops the second-layer neuron `1` does not: its logit on `(1, 1)` is `3/2`. -/
theorem bitPassNet_criterion :
    InOrthant xorGate (fun x ↦ bitPassNet.logit relu Finset.univ Finset.univ x) ∧
      ¬ InOrthant xorGate (fun x ↦ bitPassNet.logit relu Finset.univ {0} x) := by
  refine ⟨(outputBit_eq_iff_inOrthant _ _).1 bitPassNet_perfect, fun h ↦ ?_⟩
  have h11 := (h ![true, true]).2 (by decide)
  norm_num [TwoLayerNet.logit, TwoLayerNet.hidden₂, TwoLayerNet.preact, Fin.sum_univ_two,
    bitPassNet, relu] at h11

end BooleanCircuits
