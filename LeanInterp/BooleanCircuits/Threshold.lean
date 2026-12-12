import LeanInterp.BooleanCircuits.Basic

/-!
# Threshold gates and monotone read-outs

A **threshold gate** is a gate of the form `x ↦ [a₀ x₀ + a₁ x₁ + b > 0]`. Fourteen of the sixteen
gates are threshold gates. XOR and XNOR are not. We prove both halves.

* The lower half reuses `Identifiability.not_xor_of_monotone`, the perceptron result of the
  Méloux et al. formalization. A read-out `r : ℝ → Bool` that is monotone or antitone, applied to
  an affine function of the bits, is never XOR or XNOR (`not_xorLike_of_readout`).
* The upper half is a table: `thresholdParams` lists weights and a bias for each of the fourteen
  other gates (`isThresholdGate_of_not_xorLike`).

The read-out lemma is the engine of every lower bound in this folder. A network with one hidden
neuron has output bit `[c + w σ(z) > 0]` with `z` affine in the bits. For a monotone `σ` this is a
monotone read-out of `z` when `w ≥ 0`, and an antitone one when `w ≤ 0`
(`monotone_or_antitone_affine_comp`).

## Main declarations

* `not_xorLike_of_readout`: no monotone or antitone read-out of an affine function is XOR-like.
* `monotone_or_antitone_affine_comp`: `z ↦ c + u σ(f z)` stays monotone or antitone.
* `IsThresholdGate`, `isThresholdGate_iff`: a gate is a threshold gate iff it is not XOR-like.
* `gateOf`, `gate_eq_gateOf`: a gate is determined by its truth table.
-/

namespace BooleanCircuits

/-! ## Monotone and antitone read-outs are never XOR-like -/

/-- The affine function `b + a₀ x₀ + a₁ x₁` of the bits of an input. -/
def affine (a₀ a₁ b : ℝ) (x : Input) : ℝ := b + a₀ * bitValue (x 0) + a₁ * bitValue (x 1)

/-- A monotone read-out of an affine function is not XOR. This restates
`Identifiability.not_xor_of_monotone` for the inputs of this folder. -/
theorem not_xor_of_monotone_readout (a₀ a₁ b : ℝ) {r : ℝ → Bool} (hr : Monotone r) :
    ¬ ∀ x, r (affine a₀ a₁ b x) = xorGate x := by
  intro h
  refine Identifiability.not_xor_of_monotone a₀ a₁ b hr fun p q ↦ ?_
  have hpq := h ![p, q]
  cases p <;> cases q <;> norm_num [affine, xorGate] at hpq ⊢ <;> convert hpq using 2 <;> ring

/-- An antitone read-out of an affine function is not XOR. We reflect the read-out: `z ↦ r (-z)`
is monotone and reads the negated affine function. -/
theorem not_xor_of_antitone_readout (a₀ a₁ b : ℝ) {r : ℝ → Bool} (hr : Antitone r) :
    ¬ ∀ x, r (affine a₀ a₁ b x) = xorGate x := by
  intro h
  refine not_xor_of_monotone_readout (-a₀) (-a₁) (-b) (r := fun z ↦ r (-z))
    (fun z z' hz ↦ hr (neg_le_neg hz)) fun x ↦ ?_
  rw [← h x]
  congr 1
  simp only [affine]
  ring

/-- Negating a monotone read-out gives an antitone one. -/
theorem antitone_not_of_monotone {r : ℝ → Bool} (hr : Monotone r) : Antitone fun z ↦ !r z := by
  intro z z' h
  change (!r z') ≤ (!r z)
  have := hr h
  revert this
  cases r z <;> cases r z' <;> decide

/-- Negating an antitone read-out gives a monotone one. -/
theorem monotone_not_of_antitone {r : ℝ → Bool} (hr : Antitone r) : Monotone fun z ↦ !r z := by
  intro z z' h
  change (!r z) ≤ (!r z')
  have := hr h
  revert this
  cases r z <;> cases r z' <;> decide

/-- **No monotone or antitone read-out of an affine function is XOR or XNOR.** For XNOR we negate
the read-out, which swaps monotone and antitone and turns XNOR into XOR. -/
theorem not_xorLike_of_readout (a₀ a₁ b : ℝ) {r : ℝ → Bool} (hr : Monotone r ∨ Antitone r)
    {g : Gate} (hg : IsXorLike g) : ¬ ∀ x, r (affine a₀ a₁ b x) = g x := by
  intro h
  rcases hg with rfl | rfl
  · rcases hr with hr | hr
    · exact not_xor_of_monotone_readout a₀ a₁ b hr h
    · exact not_xor_of_antitone_readout a₀ a₁ b hr h
  · have hneg : ∀ x, (fun z ↦ !r z) (affine a₀ a₁ b x) = xorGate x := fun x ↦ by
      simp only [h x, xnorGate, xorGate, Bool.not_not]
    rcases hr with hr | hr
    · exact not_xor_of_antitone_readout a₀ a₁ b (antitone_not_of_monotone hr) hneg
    · exact not_xor_of_monotone_readout a₀ a₁ b (monotone_not_of_antitone hr) hneg

/-- The pre-activation of a hidden neuron is an affine function of the bits. -/
theorem OneLayerNet.preact_eq_affine {w : ℕ} (N : OneLayerNet w) (i : Fin w) (x : Input) :
    N.preact i x = affine (N.inWeight i 0) (N.inWeight i 1) (N.inBias i) x := by
  rw [N.preact_eq, affine]

/-! ## Composing with a monotone activation -/

/-- **Monotone or antitone maps stay so under `z ↦ c + u σ(f z)`** for a monotone `σ`. The sign of
`u` decides whether the direction flips. -/
theorem monotone_or_antitone_affine_comp {f σ : ℝ → ℝ} (hf : Monotone f ∨ Antitone f)
    (hσ : Monotone σ) (c u : ℝ) :
    Monotone (fun z ↦ c + u * σ (f z)) ∨ Antitone (fun z ↦ c + u * σ (f z)) := by
  rcases le_total 0 u with hu | hu
  · rcases hf with hf | hf
    · exact Or.inl fun z z' h ↦ add_le_add_right (mul_le_mul_of_nonneg_left (hσ (hf h)) hu) c
    · exact Or.inr fun z z' h ↦ add_le_add_right (mul_le_mul_of_nonneg_left (hσ (hf h)) hu) c
  · rcases hf with hf | hf
    · exact Or.inr fun z z' h ↦ add_le_add_right (mul_le_mul_of_nonpos_left (hσ (hf h)) hu) c
    · exact Or.inl fun z z' h ↦ add_le_add_right (mul_le_mul_of_nonpos_left (hσ (hf h)) hu) c

/-- The output bit of a monotone or antitone logit is a monotone or antitone read-out. -/
theorem monotone_or_antitone_outputBit_comp {f : ℝ → ℝ} (hf : Monotone f ∨ Antitone f) :
    Monotone (fun z ↦ outputBit (f z)) ∨ Antitone (fun z ↦ outputBit (f z)) :=
  hf.imp outputBit_monotone.comp outputBit_monotone.comp_antitone

/-! ## Threshold gates -/

/-- A **threshold gate** is the output bit of an affine function of the bits:
`x ↦ [b + a₀ x₀ + a₁ x₁ > 0]`. -/
def IsThresholdGate (g : Gate) : Prop := ∃ a₀ a₁ b : ℝ, ∀ x, g x = outputBit (affine a₀ a₁ b x)

/-- A threshold gate is not XOR-like, because `outputBit` is a monotone read-out. -/
theorem IsThresholdGate.not_xorLike {g : Gate} (h : IsThresholdGate g) : ¬ IsXorLike g := by
  obtain ⟨a₀, a₁, b, hg⟩ := h
  exact fun hx ↦ not_xorLike_of_readout a₀ a₁ b (Or.inl outputBit_monotone) hx
    fun x ↦ (hg x).symm

/-- The gate with truth table `t₀₀, t₀₁, t₁₀, t₁₁`, where `tₚq` is its value on `x₀ = p`,
`x₁ = q`. -/
def gateOf (t₀₀ t₀₁ t₁₀ t₁₁ : Bool) : Gate :=
  fun x ↦ if x 0 then (if x 1 then t₁₁ else t₁₀) else (if x 1 then t₀₁ else t₀₀)

/-- Every gate is the gate of its own truth table. -/
theorem gate_eq_gateOf (g : Gate) :
    g = gateOf (g ![false, false]) (g ![false, true]) (g ![true, false]) (g ![true, true]) := by
  have h : ∀ x, g x = gateOf (g ![false, false]) (g ![false, true]) (g ![true, false])
      (g ![true, true]) x := by
    rw [Input.forall_iff]
    simp [gateOf]
  exact funext h

/-- XOR has the truth table `0, 1, 1, 0`. -/
theorem gateOf_xor : gateOf false true true false = xorGate := by
  have h : ∀ x, gateOf false true true false x = xorGate x := by
    rw [Input.forall_iff]
    simp [gateOf, xorGate]
  exact funext h

/-- XNOR has the truth table `1, 0, 0, 1`. -/
theorem gateOf_xnor : gateOf true false false true = xnorGate := by
  have h : ∀ x, gateOf true false false true x = xnorGate x := by
    rw [Input.forall_iff]
    simp [gateOf, xnorGate]
  exact funext h

/-- Weights `(a₀, a₁)` and a bias `b` for each threshold gate, indexed by its truth table
`t₀₀, t₀₁, t₁₀, t₁₁`. The gate is `[b + a₀ x₀ + a₁ x₁ > 0]`. XOR and XNOR get `(0, 0, 0)`, which
computes neither. -/
noncomputable def thresholdParams : Bool → Bool → Bool → Bool → ℝ × ℝ × ℝ
  | false, false, false, false => (0, 0, -1/2)
  | true, true, true, true => (0, 0, 1/2)
  | false, false, false, true => (1, 1, -3/2)
  | false, true, true, true => (1, 1, -1/2)
  | true, true, true, false => (-1, -1, 3/2)
  | true, false, false, false => (-1, -1, 1/2)
  | false, false, true, true => (1, 0, -1/2)
  | true, true, false, false => (-1, 0, 1/2)
  | false, true, false, true => (0, 1, -1/2)
  | true, false, true, false => (0, -1, 1/2)
  | false, false, true, false => (1, -1, -1/2)
  | false, true, false, false => (-1, 1, -1/2)
  | true, true, false, true => (-1, 1, 1/2)
  | true, false, true, true => (1, -1, 1/2)
  | false, true, true, false => (0, 0, 0)
  | true, false, false, true => (0, 0, 0)

/-- **Every gate other than XOR and XNOR is a threshold gate.** We check the sixteen truth tables
against `thresholdParams`. -/
theorem isThresholdGate_of_not_xorLike {g : Gate} (hg : ¬ IsXorLike g) : IsThresholdGate g := by
  rw [gate_eq_gateOf g] at hg ⊢
  generalize g ![false, false] = t₀₀ at hg ⊢
  generalize g ![false, true] = t₀₁ at hg ⊢
  generalize g ![true, false] = t₁₀ at hg ⊢
  generalize g ![true, true] = t₁₁ at hg ⊢
  refine ⟨(thresholdParams t₀₀ t₀₁ t₁₀ t₁₁).1, (thresholdParams t₀₀ t₀₁ t₁₀ t₁₁).2.1,
    (thresholdParams t₀₀ t₀₁ t₁₀ t₁₁).2.2, ?_⟩
  cases t₀₀ <;> cases t₀₁ <;> cases t₁₀ <;> cases t₁₁ <;>
    first
    | exact absurd (Or.inl gateOf_xor) hg
    | exact absurd (Or.inr gateOf_xnor) hg
    | (rw [Input.forall_iff]; norm_num [thresholdParams, gateOf, affine, outputBit])

/-- **The threshold gates are exactly the gates other than XOR and XNOR.** -/
theorem isThresholdGate_iff {g : Gate} : IsThresholdGate g ↔ ¬ IsXorLike g :=
  ⟨IsThresholdGate.not_xorLike, isThresholdGate_of_not_xorLike⟩

/-- XOR is not constant. -/
theorem xorGate_not_constant : ¬ IsConstantGate xorGate := fun h ↦ by
  simpa [xorGate] using h ![false, false] ![false, true]

/-- XNOR is not constant. -/
theorem xnorGate_not_constant : ¬ IsConstantGate xnorGate := fun h ↦ by
  simpa [xnorGate] using h ![false, false] ![false, true]

/-- An XOR-like gate is not constant. -/
theorem IsXorLike.not_constant {g : Gate} (hg : IsXorLike g) : ¬ IsConstantGate g := by
  rcases hg with rfl | rfl
  exacts [xorGate_not_constant, xnorGate_not_constant]

end BooleanCircuits
