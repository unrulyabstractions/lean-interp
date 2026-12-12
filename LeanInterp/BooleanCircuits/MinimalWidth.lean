import LeanInterp.BooleanCircuits.Threshold

/-!
# Minimal widths of the sixteen gates, and why minimal width forces identifiability

We find the smallest hidden layer that computes each two-input gate.

| gates | number | minimal width |
|---|---|---|
| the two constants | 2 | 0 |
| the threshold gates that are not constant | 12 | 1 |
| XOR and XNOR | 2 | 2 |

The lower bounds hold for every monotone activation and for every node mask, not only for whole
networks (`OneLayerNet.not_perfect_of_card_lt_widthBound`). Width `0` gives a constant logit. Width
`1` gives a monotone or antitone read-out of one affine function, and no such read-out is XOR or
XNOR. The upper bounds hold for the ReLU and for the Heaviside step (`isLeast_perfectWidths_relu`,
`isLeast_perfectWidths_heaviside`).

Minimal width implies node identifiability. A perfect mask of a network is itself a network of
width `|M|`. So a perfect mask has at least `w*(g)` neurons. If the whole network has exactly
`w*(g)` neurons, the only perfect mask is the whole network
(`OneLayerNet.nodeIdentifiable_of_width_eq`). Every two-neuron XOR network is therefore node
identifiable (`OneLayerNet.nodeIdentifiable_of_xorLike_width_two`).

## Main declarations

* `widthBound`: the minimal width `w*(g)` of the table above.
* `OneLayerNet.not_perfect_of_card_le_one`: no mask of at most one neuron computes XOR or XNOR.
* `OneLayerNet.not_perfect_of_card_lt_widthBound`: the lower bound for every gate.
* `perfectWidths`, `isLeast_perfectWidths_relu`, `isLeast_perfectWidths_heaviside`.
* `OneLayerNet.nodeIdentifiable_of_width_eq`: minimal width forces node identifiability.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- Whether a gate is constant is decidable: there are four inputs to compare. -/
instance : DecidablePred IsConstantGate := fun g ↦ by unfold IsConstantGate; infer_instance

/-- Whether a gate is XOR-like is decidable: gates on finitely many inputs have decidable
equality. -/
instance : DecidablePred IsXorLike := fun g ↦ by unfold IsXorLike; infer_instance

/-- The **minimal width** `w*(g)` of a gate: `0` for the two constants, `2` for XOR and XNOR, and
`1` for the other twelve gates. -/
def widthBound (g : Gate) : ℕ := if IsConstantGate g then 0 else if IsXorLike g then 2 else 1

/-- A constant gate needs no hidden neuron. -/
theorem widthBound_of_constant {g : Gate} (hc : IsConstantGate g) : widthBound g = 0 :=
  ite_eq_left hc

/-- An XOR-like gate needs two hidden neurons. -/
theorem widthBound_of_xorLike {g : Gate} (hx : IsXorLike g) : widthBound g = 2 := by
  rw [widthBound, ite_eq_right hx.not_constant, ite_eq_left hx]

/-- A gate that is neither constant nor XOR-like needs one hidden neuron. -/
theorem widthBound_of_threshold {g : Gate} (hc : ¬ IsConstantGate g) (hx : ¬ IsXorLike g) :
    widthBound g = 1 := by
  rw [widthBound, ite_eq_right hc, ite_eq_right hx]

/-- XOR needs two hidden neurons. -/
theorem widthBound_xor : widthBound xorGate = 2 :=
  widthBound_of_xorLike (Or.inl rfl)

/-! ## Lower bounds -/

/-- The output bit of a one-neuron mask is a read-out of that neuron's pre-activation. -/
theorem OneLayerNet.outputBit_logit_singleton {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w)
    (i : Fin w) (x : Input) :
    outputBit (N.logit σ {i} x) = (fun z ↦ outputBit (N.outBias + N.outWeight i * σ z))
      (affine (N.inWeight i 0) (N.inWeight i 1) (N.inBias i) x) := by
  rw [N.logit_singleton, OneLayerNet.contribution, N.preact_eq_affine]

/-- **No mask with at most one neuron computes XOR or XNOR**, for any monotone activation. The
empty mask outputs a constant. A one-neuron mask outputs a monotone or antitone read-out of an
affine function. -/
theorem OneLayerNet.not_perfect_of_card_le_one {w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet w) {M : Finset (Fin w)} (hM : M.card ≤ 1) {g : Gate} (hg : IsXorLike g) :
    ¬ N.Perfect σ M g := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact N.not_perfect_empty σ hg.not_constant
  have hMi : M = {i} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj ↦ Finset.card_le_one.1 hM j hj i hi⟩
  subst hMi
  intro hp
  have hr := monotone_or_antitone_outputBit_comp
    (monotone_or_antitone_affine_comp (f := id) (Or.inl monotone_id) hσ N.outBias (N.outWeight i))
  refine not_xorLike_of_readout (N.inWeight i 0) (N.inWeight i 1) (N.inBias i) hr hg fun x ↦ ?_
  rw [← hp x, N.outputBit_logit_singleton]
  rfl

/-- **The lower bound for every gate.** For a monotone activation, a node mask with fewer than
`w*(g)` neurons is not perfect for `g`. -/
theorem OneLayerNet.not_perfect_of_card_lt_widthBound {w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet w) {M : Finset (Fin w)} {g : Gate} (h : M.card < widthBound g) :
    ¬ N.Perfect σ M g := by
  unfold widthBound at h
  split_ifs at h with hc hx
  · omega
  · exact N.not_perfect_of_card_le_one hσ (by omega) hx
  · rw [Finset.card_eq_zero.1 (by omega : M.card = 0)]
    exact N.not_perfect_empty σ hc

/-- A perfect mask has at least `w*(g)` neurons. -/
theorem OneLayerNet.widthBound_le_card {w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet w)
    {M : Finset (Fin w)} {g : Gate} (h : N.Perfect σ M g) : widthBound g ≤ M.card :=
  not_lt.1 fun hlt ↦ N.not_perfect_of_card_lt_widthBound hσ hlt h

/-! ## Witnesses -/

/-- Two logits with the same sign give the same output bit. -/
theorem outputBit_congr {a b : ℝ} (h : 0 < a ↔ 0 < b) : outputBit a = outputBit b := by
  simp [outputBit, h]

/-- The ReLU is positive exactly on positive numbers. -/
theorem relu_pos_iff (z : ℝ) : 0 < relu z ↔ 0 < z := by simp [relu]

/-- The Heaviside step is positive exactly on positive numbers. -/
theorem heaviside_pos_iff (z : ℝ) : 0 < heaviside z ↔ 0 < z := by
  unfold heaviside
  split_ifs with h <;> simp [h]

/-- The network of width `0` whose logit is the constant `1` (for `t = true`) or `-1`. -/
noncomputable def constNet (t : Bool) : OneLayerNet 0 :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, if t then 1 else -1⟩

/-- A constant gate is computed by the network of width `0` with the right sign of bias. -/
theorem constNet_perfect (σ : ℝ → ℝ) {g : Gate} (hg : IsConstantGate g) :
    (constNet (g ![false, false])).Perfect σ Finset.univ g := by
  intro x
  rw [hg x ![false, false]]
  cases g ![false, false] <;> norm_num [OneLayerNet.logit, constNet, outputBit]

/-- The network of width `1` with the single neuron `σ(a₀ x₀ + a₁ x₁ + b)`, output weight `1` and
output bias `0`. -/
noncomputable def thresholdNet (a₀ a₁ b : ℝ) : OneLayerNet 1 :=
  ⟨fun _ ↦ ![a₀, a₁], fun _ ↦ b, fun _ ↦ 1, 0⟩

/-- A threshold gate is computed by `thresholdNet` for every activation that is positive exactly
on positive numbers, such as the ReLU and the Heaviside step. -/
theorem thresholdNet_perfect {σ : ℝ → ℝ} (hσ : ∀ z, 0 < σ z ↔ 0 < z) {g : Gate} {a₀ a₁ b : ℝ}
    (hg : ∀ x, g x = outputBit (affine a₀ a₁ b x)) :
    (thresholdNet a₀ a₁ b).Perfect σ Finset.univ g := by
  intro x
  rw [hg x]
  refine outputBit_congr ?_
  simp only [OneLayerNet.logit, Finset.univ_unique, Finset.sum_singleton, OneLayerNet.contribution,
    OneLayerNet.preact_eq_affine, thresholdNet, zero_add, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact hσ _

/-- Two neurons on the diagonal `x₀ + x₁`: `σ(x₀ + x₁ + b₁)` with output weight `s` and
`σ(x₀ + x₁ + b₂)` with output weight `s r`, and output bias `-s/2`. With `s = 1` it computes XOR
and with `s = -1` XNOR, for the parameters of `xorReluNet` and `xorStepNet`. -/
noncomputable def diagNet (b₁ b₂ r s : ℝ) : OneLayerNet 2 where
  inWeight _ _ := 1
  inBias := ![b₁, b₂]
  outWeight := ![s, s * r]
  outBias := -s / 2

/-- The ReLU network `relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - 1/2`, which computes XOR. -/
noncomputable def xorReluNet : OneLayerNet 2 := diagNet 0 (-1) (-2) 1

/-- The Heaviside network `H(x₀ + x₁ - 1/2) - H(x₀ + x₁ - 3/2) - 1/2`, which computes XOR. -/
noncomputable def xorStepNet : OneLayerNet 2 := diagNet (-1/2) (-3/2) (-1) 1

/-- `xorReluNet` computes XOR. -/
theorem xorReluNet_perfect : xorReluNet.Perfect relu Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, xorReluNet,
    diagNet, xorGate, relu, outputBit]

/-- With the output negated, `xorReluNet` computes XNOR. -/
theorem xnorReluNet_perfect : (diagNet 0 (-1) (-2) (-1)).Perfect relu Finset.univ xnorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, diagNet,
    xnorGate, relu, outputBit]

/-- `xorStepNet` computes XOR. -/
theorem xorStepNet_perfect : xorStepNet.Perfect heaviside Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, xorStepNet,
    diagNet, xorGate, heaviside, outputBit]

/-- With the output negated, `xorStepNet` computes XNOR. -/
theorem xnorStepNet_perfect :
    (diagNet (-1/2) (-3/2) (-1) (-1)).Perfect heaviside Finset.univ xnorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, diagNet,
    xnorGate, heaviside, outputBit]

/-- For an activation that is positive exactly on positive numbers and that computes XOR and XNOR
at width `2`, every gate has a perfect network of width `w*(g)`. -/
theorem exists_perfect_widthBound {σ : ℝ → ℝ} (hσ : ∀ z, 0 < σ z ↔ 0 < z)
    (hxor : ∃ N : OneLayerNet 2, N.Perfect σ Finset.univ xorGate)
    (hxnor : ∃ N : OneLayerNet 2, N.Perfect σ Finset.univ xnorGate) (g : Gate) :
    ∃ N : OneLayerNet (widthBound g), N.Perfect σ Finset.univ g := by
  by_cases hc : IsConstantGate g
  · rw [widthBound_of_constant hc]
    exact ⟨_, constNet_perfect σ hc⟩
  by_cases hx : IsXorLike g
  · rw [widthBound_of_xorLike hx]
    rcases hx with rfl | rfl
    exacts [hxor, hxnor]
  · rw [widthBound_of_threshold hc hx]
    obtain ⟨a₀, a₁, b, hg⟩ := isThresholdGate_of_not_xorLike hx
    exact ⟨_, thresholdNet_perfect hσ hg⟩

/-- The widths at which some network with activation `σ` computes `g` with all its neurons. -/
def perfectWidths (σ : ℝ → ℝ) (g : Gate) : Set ℕ :=
  {w | ∃ N : OneLayerNet w, N.Perfect σ Finset.univ g}

/-- **The lower bound on widths**, for every monotone activation. -/
theorem widthBound_mem_lowerBounds {σ : ℝ → ℝ} (hσ : Monotone σ) (g : Gate) :
    widthBound g ∈ lowerBounds (perfectWidths σ g) := by
  rintro w ⟨N, hN⟩
  simpa using N.widthBound_le_card hσ hN

/-- **Minimal widths with the ReLU.** The least width of a ReLU network computing `g` is `w*(g)`:
`0` for constants, `1` for the twelve other threshold gates, `2` for XOR and XNOR. -/
theorem isLeast_perfectWidths_relu (g : Gate) : IsLeast (perfectWidths relu g) (widthBound g) :=
  ⟨exists_perfect_widthBound relu_pos_iff ⟨_, xorReluNet_perfect⟩ ⟨_, xnorReluNet_perfect⟩ g,
    widthBound_mem_lowerBounds relu_monotone g⟩

/-- **Minimal widths with the Heaviside step.** The same table holds for the Heaviside step. -/
theorem isLeast_perfectWidths_heaviside (g : Gate) :
    IsLeast (perfectWidths heaviside g) (widthBound g) :=
  ⟨exists_perfect_widthBound heaviside_pos_iff ⟨_, xorStepNet_perfect⟩ ⟨_, xnorStepNet_perfect⟩ g,
    widthBound_mem_lowerBounds heaviside_monotone g⟩

/-! ## Minimal width forces node identifiability -/

/-- In a network of width `w*(g)` with a monotone activation, every perfect mask is the full
mask. -/
theorem OneLayerNet.eq_univ_of_perfect_of_width_eq {w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet w) {g : Gate} (hw : w = widthBound g) {M : Finset (Fin w)}
    (hM : N.Perfect σ M g) : M = Finset.univ := by
  have hle := N.widthBound_le_card hσ hM
  refine Finset.eq_univ_of_card M (le_antisymm (Finset.card_le_univ M) ?_)
  simpa [← hw] using hle

/-- **Minimal width forces node identifiability.** A perfect network of width `w*(g)` with a
monotone activation has exactly one perfect node mask, the full one. It is also the unique minimal
perfect mask. -/
theorem OneLayerNet.nodeIdentifiable_of_width_eq {w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet w) {g : Gate} (hw : w = widthBound g) (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ∧ N.UniqueMinimalPerfect σ g :=
  ⟨(N.nodeIdentifiable_iff_of_perfect_univ σ h).2 fun _ ↦ N.eq_univ_of_perfect_of_width_eq hσ hw,
    N.uniqueMinimalPerfect_of_forall σ h fun _ ↦ N.eq_univ_of_perfect_of_width_eq hσ hw⟩

/-- **Every perfect two-neuron XOR or XNOR network is node identifiable**, for any monotone
activation. -/
theorem OneLayerNet.nodeIdentifiable_of_xorLike_width_two {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet 2) {g : Gate} (hg : IsXorLike g) (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g := by
  exact (N.nodeIdentifiable_of_width_eq hσ (widthBound_of_xorLike hg).symm h).1

/-- **Sanity check: the hypotheses hold.** `xorReluNet` has width `2 = w*(XOR)`, a monotone
activation and a perfect full mask, so it meets the hypotheses of both identifiability results. -/
theorem xorReluNet_hypotheses :
    Monotone relu ∧ 2 = widthBound xorGate ∧ xorReluNet.Perfect relu Finset.univ xorGate ∧
      xorReluNet.NodeIdentifiable relu xorGate :=
  ⟨relu_monotone, widthBound_xor.symm, xorReluNet_perfect,
    xorReluNet.nodeIdentifiable_of_xorLike_width_two relu_monotone (Or.inl rfl)
      xorReluNet_perfect⟩

end BooleanCircuits
