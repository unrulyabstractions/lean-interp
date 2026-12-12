import LeanInterp.BooleanCircuits.Coherence

/-!
# Two hidden layers: which node masks can compute XOR

The toy study's networks have two hidden layers, `2 → h₁ → h₂ → 1`. A node mask keeps a set `M₁`
of first-layer neurons and a set `M₂` of second-layer neurons. Its **shape** is the pair of counts
`(n₁, n₂) = (|M₁|, |M₂|)`. The masked logit is

  `L(x) = c + ∑_{k ∈ M₂} uₖ σ(dₖ + ∑_{i ∈ M₁} Vₖᵢ σ(aᵢ · x + bᵢ))`.

Removing a neuron removes all its edges and keeps every bias, as in the toy study.

For XOR and XNOR and a monotone activation, every perfect mask has `n₁ ≥ 1`, `n₂ ≥ 1` and
`(n₁, n₂) ≠ (1, 1)` (`TwoLayerNet.shape_of_perfect`). An empty layer makes the logit constant.
With one neuron in each layer the logit is `c + u σ(d + V σ(z))` for one affine `z`, a monotone or
antitone function of `z`, so the output is a half-plane. When `n₁ = 1` the single first-layer
neuron must read both inputs (`TwoLayerNet.reads_both_of_first_singleton`), since a network that
never reads input `j` cannot depend on it.

The shapes `(1, 2)` and `(2, 1)` occur, with ReLU witnesses `net12` and `net21`. A perfect network
with three hidden neurons in all is therefore node identifiable
(`TwoLayerNet.nodeIdentifiable_of_three_neurons`).

## Main declarations

* `TwoLayerNet`, `TwoLayerNet.logit`, `TwoLayerNet.Perfect`, `TwoLayerNet.NodeIdentifiable`.
* `TwoLayerNet.not_perfect_of_card_le_one`: no shape with `n₁ ≤ 1` and `n₂ ≤ 1` computes XOR.
* `TwoLayerNet.shape_of_perfect`: `n₁ ≥ 1`, `n₂ ≥ 1` and `n₁ + n₂ ≥ 3`.
* `TwoLayerNet.exists_reader_of_perfect`, `TwoLayerNet.reads_both_of_first_singleton`.
* `net12_perfect`, `net21_perfect`, `TwoLayerNet.nodeIdentifiable_of_three_neurons`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- A **network with two hidden layers** of widths `h₁` and `h₂`, two inputs and one output
logit. -/
structure TwoLayerNet (h₁ h₂ : ℕ) where
  /-- `inWeight i j` is the weight `aᵢⱼ` from input `j` to first-layer neuron `i`. -/
  inWeight : Fin h₁ → Fin 2 → ℝ
  /-- `inBias i` is the bias `bᵢ` of first-layer neuron `i`. -/
  inBias : Fin h₁ → ℝ
  /-- `midWeight k i` is the weight `Vₖᵢ` from first-layer neuron `i` to second-layer neuron `k`. -/
  midWeight : Fin h₂ → Fin h₁ → ℝ
  /-- `midBias k` is the bias `dₖ` of second-layer neuron `k`. -/
  midBias : Fin h₂ → ℝ
  /-- `outWeight k` is the weight `uₖ` from second-layer neuron `k` to the output. -/
  outWeight : Fin h₂ → ℝ
  /-- `outBias` is the output bias `c`. -/
  outBias : ℝ

namespace TwoLayerNet

variable {h₁ h₂ : ℕ} (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂)

/-- The pre-activation `aᵢ · x + bᵢ` of first-layer neuron `i`. -/
def preact (i : Fin h₁) (x : Input) : ℝ := N.inBias i + ∑ j, N.inWeight i j * bitValue (x j)

/-- The value of second-layer neuron `k` when only the first-layer neurons of `M₁` are kept. -/
def hidden₂ (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) : ℝ :=
  σ (N.midBias k + ∑ i ∈ M₁, N.midWeight k i * σ (N.preact i x))

/-- The **masked logit** of the node mask `(M₁, M₂)`. -/
def logit (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) : ℝ :=
  N.outBias + ∑ k ∈ M₂, N.outWeight k * N.hidden₂ σ M₁ k x

/-- A node mask `(M₁, M₂)` is **perfect** for `g` when its output bit equals `g` on all four
inputs. -/
def Perfect (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) : Prop :=
  ∀ x, outputBit (N.logit σ M₁ M₂ x) = g x

/-- The network is **node identifiable** for `g` when exactly one node mask is perfect. -/
def NodeIdentifiable (g : Gate) : Prop := ∃! M : Finset (Fin h₁) × Finset (Fin h₂),
  N.Perfect σ M.1 M.2 g

/-- The pre-activation of a first-layer neuron is an affine function of the bits. -/
theorem preact_eq_affine (i : Fin h₁) (x : Input) :
    N.preact i x = affine (N.inWeight i 0) (N.inWeight i 1) (N.inBias i) x := by
  simp only [preact, Fin.sum_univ_two, affine]
  ring

variable {σ N}

/-- With an empty layer the masked logit is the same on every input, so only a constant gate can
be computed. -/
theorem not_perfect_of_empty {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)} {g : Gate}
    (hg : ¬ IsConstantGate g) (hM : M₁ = ∅ ∨ M₂ = ∅) : ¬ N.Perfect σ M₁ M₂ g := by
  intro hp
  have hconst : ∀ x y, N.logit σ M₁ M₂ x = N.logit σ M₁ M₂ y := by
    rcases hM with rfl | rfl <;> intro x y <;> simp [logit, hidden₂]
  exact hg fun x y ↦ by rw [← hp x, ← hp y, hconst x y]

/-- **No mask with at most one neuron per layer computes XOR or XNOR**, for a monotone activation.
With one neuron in each layer, the output bit is a monotone or antitone read-out of one affine
function. -/
theorem not_perfect_of_card_le_one (hσ : Monotone σ) {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} {g : Gate} (hg : IsXorLike g) (h₁le : M₁.card ≤ 1)
    (h₂le : M₂.card ≤ 1) : ¬ N.Perfect σ M₁ M₂ g := by
  rcases M₁.eq_empty_or_nonempty with h₁e | ⟨i, hi⟩
  · exact not_perfect_of_empty hg.not_constant (Or.inl h₁e)
  rcases M₂.eq_empty_or_nonempty with h₂e | ⟨k, hk⟩
  · exact not_perfect_of_empty hg.not_constant (Or.inr h₂e)
  have hM₁ : M₁ = {i} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj ↦ Finset.card_le_one.1 h₁le j hj i hi⟩
  have hM₂ : M₂ = {k} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hk, fun j hj ↦ Finset.card_le_one.1 h₂le j hj k hk⟩
  subst hM₁ hM₂
  intro hp
  have hinner := monotone_or_antitone_affine_comp (f := id) (Or.inl monotone_id) hσ
    (N.midBias k) (N.midWeight k i)
  have hr := monotone_or_antitone_outputBit_comp
    (monotone_or_antitone_affine_comp hinner hσ N.outBias (N.outWeight k))
  refine not_xorLike_of_readout (N.inWeight i 0) (N.inWeight i 1) (N.inBias i) hr hg fun x ↦ ?_
  rw [← hp x, ← N.preact_eq_affine]
  simp [logit, hidden₂]

/-- **The shapes of perfect XOR masks.** For a monotone activation, a perfect mask for XOR or
XNOR has `n₁ ≥ 1`, `n₂ ≥ 1` and `n₁ + n₂ ≥ 3`, that is `(n₁, n₂) ≠ (1, 1)`. -/
theorem shape_of_perfect (hσ : Monotone σ) {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)}
    {g : Gate} (hg : IsXorLike g) (hp : N.Perfect σ M₁ M₂ g) :
    1 ≤ M₁.card ∧ 1 ≤ M₂.card ∧ 3 ≤ M₁.card + M₂.card := by
  have h₁pos : 1 ≤ M₁.card := Nat.one_le_iff_ne_zero.2 fun h ↦
    not_perfect_of_empty hg.not_constant (Or.inl (Finset.card_eq_zero.1 h)) hp
  have h₂pos : 1 ≤ M₂.card := Nat.one_le_iff_ne_zero.2 fun h ↦
    not_perfect_of_empty hg.not_constant (Or.inr (Finset.card_eq_zero.1 h)) hp
  refine ⟨h₁pos, h₂pos, ?_⟩
  by_contra hlt
  exact not_perfect_of_card_le_one hσ hg (by omega) (by omega) hp

/-- Turning bit `j` on does not change a first-layer neuron with `aᵢⱼ = 0`. -/
theorem preact_update_of_weight_eq_zero (N : TwoLayerNet h₁ h₂) {i : Fin h₁} {j : Fin 2}
    (h : N.inWeight i j = 0) (x : Input) (b : Bool) :
    N.preact i (Function.update x j b) = N.preact i x := by
  simp only [preact, Fin.sum_univ_two]
  revert j
  rw [Fin.forall_fin_two]
  constructor <;> intro h <;> simp [h]

/-- **A perfect XOR mask reads both inputs.** Some kept first-layer neuron has a nonzero weight
from each input. Otherwise the logit would not depend on that input. No assumption on `σ` is
needed. -/
theorem exists_reader_of_perfect {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)} {g : Gate}
    (hg : IsXorLike g) (hp : N.Perfect σ M₁ M₂ g) (j : Fin 2) :
    ∃ i ∈ M₁, N.inWeight i j ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hsame : ∀ x b, N.logit σ M₁ M₂ (Function.update x j b) = N.logit σ M₁ M₂ x := by
    intro x b
    simp only [logit, hidden₂]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    refine congrArg _ (congrArg σ (congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)))
    rw [N.preact_update_of_weight_eq_zero (hne i hi)]
  have hgate : g (Function.update ![false, false] j true) = g ![false, false] := by
    rw [← hp, ← hp, hsame]
  clear hsame hne hp
  revert hgate
  rcases hg with rfl | rfl <;> revert j <;> decide

/-- **With one first-layer neuron, it must read both inputs.** -/
theorem reads_both_of_first_singleton {i : Fin h₁} {M₂ : Finset (Fin h₂)} {g : Gate}
    (hg : IsXorLike g) (hp : N.Perfect σ {i} M₂ g) :
    N.inWeight i 0 ≠ 0 ∧ N.inWeight i 1 ≠ 0 := by
  obtain ⟨i₀, hi₀, h₀⟩ := N.exists_reader_of_perfect hg hp 0
  obtain ⟨i₁, hi₁, h₁⟩ := N.exists_reader_of_perfect hg hp 1
  rw [Finset.mem_singleton] at hi₀ hi₁
  subst hi₀ hi₁
  exact ⟨h₀, h₁⟩

/-- **Three hidden neurons in all force node identifiability.** For a monotone activation, a
perfect XOR or XNOR network with `h₁ + h₂ = 3` has the full mask as its only perfect mask. -/
theorem nodeIdentifiable_of_three_neurons (hσ : Monotone σ) (hsum : h₁ + h₂ = 3) {g : Gate}
    (hg : IsXorLike g) (hp : N.Perfect σ Finset.univ Finset.univ g) : N.NodeIdentifiable σ g := by
  refine ⟨(Finset.univ, Finset.univ), hp, fun M hM ↦ ?_⟩
  obtain ⟨-, -, h3⟩ := shape_of_perfect hσ hg hM
  have hle₁ : M.1.card ≤ h₁ := by simpa using Finset.card_le_univ M.1
  have hle₂ : M.2.card ≤ h₂ := by simpa using Finset.card_le_univ M.2
  exact Prod.ext (Finset.eq_univ_of_card _ (by simp; omega))
    (Finset.eq_univ_of_card _ (by simp; omega))

end TwoLayerNet

/-! ## ReLU witnesses for the shapes `(1, 2)` and `(2, 1)` -/

/-- Shape `(1, 2)`: the first layer computes `s = relu(x₀ + x₁)`, the second `relu(s)` and
`relu(s - 1)`, and the logit is `relu(s) - 2 relu(s - 1) - 1/2`. -/
noncomputable def net12 : TwoLayerNet 1 2 where
  inWeight _ _ := 1
  inBias _ := 0
  midWeight _ _ := 1
  midBias := ![0, -1]
  outWeight := ![1, -2]
  outBias := -1/2

/-- Shape `(2, 1)`: the first layer computes `relu(x₀ - x₁)` and `relu(x₁ - x₀)`, the second their
sum `|x₀ - x₁|` through a ReLU, and the logit is `|x₀ - x₁| - 1/2`. -/
noncomputable def net21 : TwoLayerNet 2 1 where
  inWeight := ![![1, -1], ![-1, 1]]
  inBias _ := 0
  midWeight _ _ := 1
  midBias _ := 0
  outWeight _ := 1
  outBias := -1/2

/-- `net12` computes XOR with the shape `(1, 2)`. -/
theorem net12_perfect : net12.Perfect relu Finset.univ Finset.univ xorGate := by
  unfold TwoLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [TwoLayerNet.logit, TwoLayerNet.hidden₂, TwoLayerNet.preact, Fin.sum_univ_two, net12,
    xorGate, relu, outputBit]

/-- `net21` computes XOR with the shape `(2, 1)`. -/
theorem net21_perfect : net21.Perfect relu Finset.univ Finset.univ xorGate := by
  unfold TwoLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [TwoLayerNet.logit, TwoLayerNet.hidden₂, TwoLayerNet.preact, Fin.sum_univ_two, net21,
    xorGate, relu, outputBit]

/-- **Sanity check: the hypotheses hold.** `net12` and `net21` are perfect XOR networks with a
monotone activation and three hidden neurons, so both shape results and the identifiability result
apply to them. -/
theorem net12_net21_nodeIdentifiable :
    net12.NodeIdentifiable relu xorGate ∧ net21.NodeIdentifiable relu xorGate :=
  ⟨net12.nodeIdentifiable_of_three_neurons relu_monotone rfl (Or.inl rfl) net12_perfect,
    net21.nodeIdentifiable_of_three_neurons relu_monotone rfl (Or.inl rfl) net21_perfect⟩

/-- In `net12` the single first-layer neuron reads both inputs, as it must. -/
theorem net12_reads_both : net12.inWeight 0 0 ≠ 0 ∧ net12.inWeight 0 1 ≠ 0 :=
  net12.reads_both_of_first_singleton (Or.inl rfl)
    (by simpa [Finset.univ_unique] using net12_perfect)

end BooleanCircuits
