import LeanInterp.BooleanCircuits.ToyLeakyAll

/-!
# Strict perfection: correct bits with a margin

`Perfect` asks only that each output bit be right. The threshold is strict, so a logit of exactly
`0` counts as the bit `0`. A network can then be perfect on a set of measure zero: every ReLU and
Heaviside witness of `ToyWitnesses.lean` has a full logit equal to `0` on some input where XOR is
`0`, and a tiny change of one weight can break it. This file adds the robust notion.

A mask is **strictly perfect with margin `δ > 0`** when its logit is at least `δ` where the gate is
`1` and at most `-δ` where the gate is `0` (`OneLayerNet.StrictPerfect`,
`TwoLayerNet.StrictPerfect`). On the four inputs this is the same as a nonzero logit with the right
bit on each input (`OneLayerNet.exists_strictPerfect_iff`, `TwoLayerNet.exists_strictPerfect_iff`).
A strict unique perfect pattern (`StrictUniquePattern`, from `ToyTanhCert.lean`) has a strictly
perfect full mask and a strictly perfect pattern `k`
(`TwoLayerNet.StrictUniquePattern.exists_strictPerfect`).

We restate the existence half of the classification of `ToyRealizable.lean`, `ToyTanh.lean` and
`ToyLeakyAll.lean` under strict perfection (`StrictPatternRealizable`).

* **ReLU.** The leaky ReLU certificates of `ToyLeaky.lean` cover every slope in `[0, 3/20]`, and
  slope `0` is the ReLU. So the ReLU witnesses with logit `2 L - 1` are strict
  (`strictPatternRealizable_relu_iff`).
* **`tanh` and the leaky ReLU.** Their certificates were strict already
  (`strictPatternRealizable_tanh_iff`, `strictPatternRealizable_leaky_iff_of_ne_one`).
* **Heaviside.** New witnesses in `ToyStrictStep.lean`.

The impossibility halves need no new work: a strict witness is a witness.

## Main declarations

* `OneLayerNet.StrictPerfect`, `OneLayerNet.StrictPerfect.perfect`,
  `OneLayerNet.exists_strictPerfect_iff`, `zeroLogitNet_not_strictPerfect`,
  `xorReluNet_strictPerfect`.
* `TwoLayerNet.StrictPerfect`, `TwoLayerNet.StrictPerfect.perfect`,
  `TwoLayerNet.exists_strictPerfect_iff`, `TwoLayerNet.StrictUniquePattern.exists_strictPerfect`.
* `StrictPatternRealizable`, `TwoLayerNet.StrictUniquePattern.relabel`,
  `strictPatternRealizable_of_strictUniquePattern`.
* `strictPatternRealizable_relu_iff`, `strictPatternRealizable_tanh_iff`,
  `strictPatternRealizable_leaky_iff_of_ne_one`.
-/

namespace BooleanCircuits

open Identifiability (relu)

namespace OneLayerNet

variable {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w)

/-- The mask `M` is **strictly perfect with margin `δ`** for `g`: `δ > 0`, the logit is at least
`δ` on every input where `g` is `1`, and at most `-δ` on every input where `g` is `0`. A change of
every logit by less than `δ` keeps the mask perfect. -/
def StrictPerfect (δ : ℝ) (M : Finset (Fin w)) (g : Gate) : Prop :=
  0 < δ ∧ ∀ x, (g x = true → δ ≤ N.logit σ M x) ∧ (g x = false → N.logit σ M x ≤ -δ)

variable {σ N}

/-- **A strictly perfect mask lies in the open orthant** of `g`. -/
theorem StrictPerfect.inOpenOrthant {δ : ℝ} {M : Finset (Fin w)} {g : Gate}
    (h : N.StrictPerfect σ δ M g) : InOpenOrthant g (N.logit σ M) := by
  obtain ⟨hδ, hx⟩ := h
  exact fun x ↦ ⟨fun ht ↦ lt_of_lt_of_le hδ ((hx x).1 ht),
    fun hf ↦ lt_of_le_of_lt ((hx x).2 hf) (neg_lt_zero.2 hδ)⟩

/-- **A strictly perfect mask is perfect.** -/
theorem StrictPerfect.perfect {δ : ℝ} {M : Finset (Fin w)} {g : Gate}
    (h : N.StrictPerfect σ δ M g) : N.Perfect σ M g :=
  (N.perfect_iff_inOrthant σ M g).2 h.inOpenOrthant.inOrthant

/-- **On four inputs, a margin exists exactly when the logit vector lies in the open orthant.**
The margin is the least absolute value of the four logits. -/
theorem exists_strictPerfect_iff {M : Finset (Fin w)} {g : Gate} :
    (∃ δ, N.StrictPerfect σ δ M g) ↔ InOpenOrthant g (N.logit σ M) := by
  refine ⟨fun ⟨_, h⟩ ↦ h.inOpenOrthant, fun h ↦ ?_⟩
  let δ := Finset.univ.inf' Finset.univ_nonempty fun x ↦ |N.logit σ M x|
  have hpos : 0 < δ := (Finset.lt_inf'_iff _).2 fun x _ ↦ by
    cases hg : g x
    · exact abs_pos.2 ((h x).2 hg).ne
    · exact abs_pos.2 ((h x).1 hg).ne'
  refine ⟨δ, hpos, fun x ↦ ?_⟩
  have hle : δ ≤ |N.logit σ M x| := Finset.inf'_le _ (Finset.mem_univ x)
  refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
  · rwa [abs_of_pos ((h x).1 ht)] at hle
  · rw [abs_of_neg ((h x).2 hf)] at hle
    linarith

end OneLayerNet

/-- **Perfection without a margin fails strict perfection.** `zeroLogitNet` is perfect for XOR
(`zeroLogitNet_perfect`), but its logit on `(0, 0)` is `0`, so no margin `δ > 0` works. -/
theorem zeroLogitNet_not_strictPerfect :
    ¬ ∃ δ, zeroLogitNet.StrictPerfect relu δ Finset.univ xorGate :=
  fun h ↦ zeroLogitNet_not_inOpenOrthant (OneLayerNet.exists_strictPerfect_iff.1 h)

/-- **Sanity check: one-layer strict perfection is not vacuous.** `xorReluNet` is strictly perfect
for XOR with margin `1/2`. -/
theorem xorReluNet_strictPerfect :
    xorReluNet.StrictPerfect relu (1 / 2) Finset.univ xorGate := by
  refine ⟨by norm_num, ?_⟩
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact, xorReluNet, diagNet,
    relu, xorGate, Fin.sum_univ_two]

/-- The width-three and width-four one-layer witnesses `dupNet`, `signNet`, `stepNet`,
`cancelNet`, `cohDupStrictNet`, and `disjointDualXorNet` are all strictly perfect with positive
margins, whereas `cohDupNet` sits on the zero-logit boundary. -/
theorem oneLayer_witnesses_strictPerfect :
    dupNet.StrictPerfect relu (1 / 2) Finset.univ xorGate ∧
      signNet.StrictPerfect relu (1 / 2) Finset.univ xorGate ∧
      stepNet.StrictPerfect heaviside (1 / 10) Finset.univ xorGate ∧
      cancelNet.StrictPerfect relu (1 / 2) Finset.univ xorGate ∧
      cohDupStrictNet.StrictPerfect relu (1 / 2) Finset.univ xorGate ∧
      cohDupStrictNet.StrictPerfect relu (1 / 2) (Finset.univ.erase 2) xorGate ∧
      disjointDualXorNet.StrictPerfect relu (1 / 2) Finset.univ xorGate ∧
      ¬ ∃ δ, cohDupNet.StrictPerfect relu δ Finset.univ xorGate := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩,
    ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, dupNet, xorGate, relu]
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, signNet, xorGate, relu]
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, stepNet, xorGate, heaviside]
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_four, cancelNet, xorGate, relu]
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, cohDupStrictNet, xorGate, relu]
  · rw [show (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} by decide, Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      cohDupStrictNet, xorGate, relu]
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_four, disjointDualXorNet, xorGate, relu]
  · rintro ⟨δ, hδ, hx⟩
    have h00 := (hx ![false, false]).2 (by simp [xorGate])
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, cohDupNet, relu] at h00
    linarith

/-- `rescaledDupNet` is strictly perfect with margin `1 / 2` on the full mask and on both minimal
perfect masks `{0, 1}` and `{0, 2}`. -/
theorem rescaledDupNet_strictPerfect :
    rescaledDupNet.StrictPerfect relu (1 / 2) Finset.univ xorGate ∧
      rescaledDupNet.StrictPerfect relu (1 / 2) {0, 1} xorGate ∧
      rescaledDupNet.StrictPerfect relu (1 / 2) {0, 2} xorGate := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, rescaledDupNet, xorGate, relu]
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      rescaledDupNet, xorGate, relu]
  · rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      rescaledDupNet, xorGate, relu]

namespace TwoLayerNet

variable {h₁ h₂ : ℕ} (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂)

/-- The mask `(M₁, M₂)` is **strictly perfect with margin `δ`** for `g`: `δ > 0`, the logit is at
least `δ` on every input where `g` is `1`, and at most `-δ` on every input where `g` is `0`. A
change of every logit by less than `δ` keeps the mask perfect. -/
def StrictPerfect (δ : ℝ) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) : Prop :=
  0 < δ ∧ ∀ x, (g x = true → δ ≤ N.logit σ M₁ M₂ x) ∧ (g x = false → N.logit σ M₁ M₂ x ≤ -δ)

variable {σ N}

/-- A strictly perfect mask strictly decides `g` on every input: its logit is nonzero and its
output bit is right. -/
theorem StrictPerfect.strictlyDecidesAt {δ : ℝ} {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)}
    {g : Gate} (h : N.StrictPerfect σ δ M₁ M₂ g) (x : Input) :
    N.StrictlyDecidesAt σ M₁ M₂ x (g x) := by
  obtain ⟨hδ, hx⟩ := h
  cases hg : g x
  · have hle := (hx x).2 hg
    exact ⟨by linarith, by simp only [outputBit_eq_false_iff]; linarith⟩
  · have hge := (hx x).1 hg
    exact ⟨by linarith, by simp only [outputBit_eq_true_iff]; linarith⟩

/-- **A strictly perfect mask is perfect.** -/
theorem StrictPerfect.perfect {δ : ℝ} {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)} {g : Gate}
    (h : N.StrictPerfect σ δ M₁ M₂ g) : N.Perfect σ M₁ M₂ g :=
  fun x ↦ (h.strictlyDecidesAt x).2

/-- A nonzero logit with output bit `g x` lies at least its absolute value away from `0`, on the
side that `g x` asks for. -/
theorem abs_le_of_strictlyDecidesAt {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)} {x : Input}
    {b : Bool} (h : N.StrictlyDecidesAt σ M₁ M₂ x b) {δ : ℝ} (hδ : δ ≤ |N.logit σ M₁ M₂ x|) :
    (b = true → δ ≤ N.logit σ M₁ M₂ x) ∧ (b = false → N.logit σ M₁ M₂ x ≤ -δ) := by
  obtain ⟨-, hb⟩ := h
  refine ⟨fun hbt ↦ ?_, fun hbf ↦ ?_⟩
  · rw [hbt, outputBit_eq_true_iff] at hb
    rwa [abs_of_pos hb] at hδ
  · rw [hbf, outputBit_eq_false_iff] at hb
    rw [abs_of_nonpos hb] at hδ
    linarith

/-- **On four inputs, a margin exists exactly when every logit is nonzero with the right bit.**
The margin is the least absolute value of the four logits. -/
theorem exists_strictPerfect_iff {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)} {g : Gate} :
    (∃ δ, N.StrictPerfect σ δ M₁ M₂ g) ↔ ∀ x, N.StrictlyDecidesAt σ M₁ M₂ x (g x) := by
  refine ⟨fun ⟨δ, h⟩ ↦ h.strictlyDecidesAt, fun h ↦ ?_⟩
  -- The margin: the least absolute value of a logit over the four inputs.
  let δ := Finset.univ.inf' Finset.univ_nonempty fun x ↦ |N.logit σ M₁ M₂ x|
  have hpos : 0 < δ := (Finset.lt_inf'_iff _).2 fun x _ ↦ abs_pos.2 (h x).1
  refine ⟨δ, hpos, fun x ↦ abs_le_of_strictlyDecidesAt (h x) ?_⟩
  exact Finset.inf'_le _ (Finset.mem_univ x)

/-- **A strict unique perfect pattern has strictly perfect masks.** Both the full mask and
pattern `k` are strictly perfect with some margin. -/
theorem StrictUniquePattern.exists_strictPerfect {N : TwoLayerNet 3 3} {g : Gate} {k : Fin 48}
    (h : N.StrictUniquePattern σ g k) :
    (∃ δ, N.StrictPerfect σ δ Finset.univ Finset.univ g) ∧
      ∃ δ, N.StrictPerfect σ δ (toyNodeMask k).1 (toyNodeMask k).2 g :=
  ⟨exists_strictPerfect_iff.2 h.1, exists_strictPerfect_iff.2 h.2.1⟩

/-- **Sanity check: strict perfection is not vacuous and is stronger than perfection.**
`bitPassNet` is strictly perfect for XOR with margin `1/2`. -/
theorem bitPassNet_strictPerfect :
    bitPassNet.StrictPerfect relu (1 / 2) Finset.univ Finset.univ xorGate := by
  refine ⟨by norm_num, ?_⟩
  rw [Input.forall_iff]
  norm_num [logit, hidden₂, preact, bitPassNet, relu, xorGate, Fin.sum_univ_two]

end TwoLayerNet

/-! ## Strict realizability -/

/-- Pattern `k` is **strictly realizable** for `σ` and `g` when some `2 → 3 → 3 → 1` network has
`k` as its strict unique perfect pattern: the full mask and pattern `k` are strictly perfect, and
every other pattern gives a nonzero logit of the wrong sign on some input. -/
def StrictPatternRealizable (σ : ℝ → ℝ) (g : Gate) (k : Fin 48) : Prop :=
  ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern σ g k

/-- A strictly realizable pattern is realizable. -/
theorem StrictPatternRealizable.patternRealizable {σ : ℝ → ℝ} {g : Gate} {k : Fin 48}
    (h : StrictPatternRealizable σ g k) : PatternRealizable σ g k :=
  let ⟨N, hN⟩ := h
  ⟨N, hN.uniquePerfectPattern⟩

/-- For every monotone activation, the nine patterns of shape `(1, 1)` are not strictly
realizable. -/
theorem StrictPatternRealizable.shape_ne {σ : ℝ → ℝ} (hσ : Monotone σ) {g : Gate}
    (hg : IsXorLike g) {k : Fin 48} (h : StrictPatternRealizable σ g k) : toyShape k ≠ (1, 1) :=
  h.patternRealizable.shape_ne hσ hg

/-- A relabeled mask strictly decides a bit exactly when its image mask does in the old
network. -/
theorem TwoLayerNet.strictlyDecidesAt_relabel {σ : ℝ → ℝ} {h₁ h₂ : ℕ} (N : TwoLayerNet h₁ h₂)
    {ρ₁ : Fin h₁ → Fin h₁} {ρ₂ : Fin h₂ → Fin h₂} (hρ₁ : Function.Injective ρ₁)
    (hρ₂ : Function.Injective ρ₂) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input)
    (b : Bool) : (N.relabel ρ₁ ρ₂).StrictlyDecidesAt σ M₁ M₂ x b ↔
      N.StrictlyDecidesAt σ (M₁.image ρ₁) (M₂.image ρ₂) x b := by
  simp only [TwoLayerNet.StrictlyDecidesAt, N.logit_relabel σ hρ₁ hρ₂]

/-- **Relabeling moves the strict unique perfect pattern**, for any activation. This is
`TwoLayerNet.UniquePerfectPattern.relabel` for strict patterns. -/
theorem TwoLayerNet.StrictUniquePattern.relabel {σ : ℝ → ℝ} {N : TwoLayerNet 3 3} {g : Gate}
    {k₀ k : Fin 48} (h : N.StrictUniquePattern σ g k₀) {ρ₁ ρ₂ : Fin 3 → Fin 3}
    (hρ₁ : Function.Injective ρ₁) (hρ₂ : Function.Injective ρ₂)
    (hk : ((toyNodeMask k).1.image ρ₁, (toyNodeMask k).2.image ρ₂) = toyNodeMask k₀) :
    (N.relabel ρ₁ ρ₂).StrictUniquePattern σ g k := by
  obtain ⟨hfull, hpat, hother⟩ := h
  have himg : ∀ k' x b, (N.relabel ρ₁ ρ₂).StrictlyDecidesAt σ (toyNodeMask k').1
      (toyNodeMask k').2 x b ↔ N.StrictlyDecidesAt σ ((toyNodeMask k').1.image ρ₁)
      ((toyNodeMask k').2.image ρ₂) x b := fun k' x b ↦
    N.strictlyDecidesAt_relabel hρ₁ hρ₂ _ _ x b
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun k' hk' ↦ ?_⟩
  · rw [N.strictlyDecidesAt_relabel hρ₁ hρ₂, image_univ_of_injective hρ₁,
      image_univ_of_injective hρ₂]
    exact hfull x
  · have h₁ : (toyNodeMask k).1.image ρ₁ = (toyNodeMask k₀).1 := congrArg Prod.fst hk
    have h₂ : (toyNodeMask k).2.image ρ₂ = (toyNodeMask k₀).2 := congrArg Prod.snd hk
    rw [himg, h₁, h₂]
    exact hpat x
  · -- The image of `k'` is a pattern `j`, and `j ≠ k₀` because the relabelings are injective.
    obtain ⟨j, hj⟩ := exists_toyNodeMask_image hρ₁ hρ₂ k'
    have hjk : j ≠ k₀ := by
      rintro rfl
      rw [← hk, Prod.mk.injEq] at hj
      exact hk' (toyNodeMask_injective (Prod.ext ((Finset.image_injective hρ₁) hj.1)
        ((Finset.image_injective hρ₂) hj.2))).symm
    obtain ⟨x, hx⟩ := hother j hjk
    refine ⟨x, (himg k' x _).2 ?_⟩
    have h₁ : (toyNodeMask j).1 = (toyNodeMask k').1.image ρ₁ := congrArg Prod.fst hj
    have h₂ : (toyNodeMask j).2 = (toyNodeMask k').2.image ρ₂ := congrArg Prod.snd hj
    rw [← h₁, ← h₂]
    exact hx

/-- **One strict witness per shape gives every pattern of the shape, strictly**, for XOR and
XNOR and any activation. This is `patternRealizable_of_strictUniquePattern` with the strict
conclusion. -/
theorem strictPatternRealizable_of_strictUniquePattern {σ : ℝ → ℝ} {N : TwoLayerNet 3 3}
    {k : Fin 48} (hk : toyShape k ≠ (1, 1))
    (hN : N.StrictUniquePattern σ xorGate (firstPattern (toyShape k))) {g : Gate}
    (hg : IsXorLike g) : StrictPatternRealizable σ g k := by
  have hρ₁ := layerRelabel_injective (toyLayerMasks k).1
  have hρ₂ := layerRelabel_injective (toyLayerMasks k).2
  have himage := image_layerRelabel_toyNodeMask k hk
  rcases hg with rfl | rfl
  · exact ⟨_, hN.relabel hρ₁ hρ₂ himage⟩
  · -- `xnorGate` is `fun x ↦ !xorGate x` by definition.
    have hneg : N.negOut.StrictUniquePattern σ xnorGate (firstPattern (toyShape k)) := hN.negOut
    exact ⟨_, hneg.relabel hρ₁ hρ₂ himage⟩

/-! ## The ReLU, `tanh` and the leaky ReLU, strictly -/

/-- **The strict ReLU classification.** For XOR or XNOR, pattern `k` is the strict unique perfect
pattern of some `2 → 3 → 3 → 1` ReLU network exactly when its shape is not `(1, 1)`. The witnesses
are the leaky ReLU witnesses `leakyBase` at slope `0`: the ReLU witnesses of `ToyWitnesses.lean`
with logit `2 L - 1`, which is odd on every input and so never `0`. -/
theorem strictPatternRealizable_relu_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    StrictPatternRealizable relu g k ↔ toyShape k ≠ (1, 1) := by
  refine ⟨fun h ↦ h.shape_ne relu_monotone hg, fun hk ↦ ?_⟩
  have hE : IsEnclosure (leakyRelu 0) smallSlopeEnclosure :=
    isEnclosure_leakyRelu le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hN := (leakyBase (toyShape k)).strictUniquePattern_of_certB hE (leakyBase_certB hk)
  rw [leakyRelu_zero] at hN
  exact strictPatternRealizable_of_strictUniquePattern hk hN hg

/-- **The strict `tanh` classification.** The `tanh` certificates of `ToyTanh.lean` are strict. -/
theorem strictPatternRealizable_tanh_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    StrictPatternRealizable Real.tanh g k ↔ toyShape k ≠ (1, 1) :=
  ⟨fun h ↦ h.shape_ne Real.tanh_monotone hg, fun hk ↦
    strictPatternRealizable_of_strictUniquePattern hk
      ((tanhBase (toyShape k)).strictUniquePattern_of_certB isEnclosure_tanh (tanhBase_certB hk))
      hg⟩

/-- The leaky ReLU certificates of `ToyLeakyAll.lean` are strict, for every slope in `[0, 1)`. -/
theorem strictPatternRealizable_leaky_of_lt_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {g : Gate}
    (hg : IsXorLike g) (k : Fin 48) :
    StrictPatternRealizable (leakyRelu α) g k ↔ toyShape k ≠ (1, 1) := by
  refine ⟨fun h ↦ h.shape_ne (leakyRelu_monotone h0) hg, fun hk ↦ ?_⟩
  have hlast : α < ((leakyBreaks (toyShape k)).getLastD 0 : ℚ) := by
    rw [leakyBreaks_getLastD k hk]
    exact_mod_cast h1
  have hN := SlopeNet.strictUniquePattern_of_piecesCertB 0 _ (leakyNetBase_piecesCertB hk)
    (by exact_mod_cast h0) hlast h1.le
  exact strictPatternRealizable_of_strictUniquePattern hk hN hg

/-- Dividing the outer weights by `c ≠ 0` keeps a strict unique perfect pattern when the activation
is multiplied by `c`, because every masked logit stays the same. -/
theorem TwoLayerNet.StrictUniquePattern.divOuter {σ : ℝ → ℝ} {N : TwoLayerNet 3 3} {g : Gate}
    {k : Fin 48} (h : N.StrictUniquePattern σ g k) {c : ℝ} (hc : c ≠ 0) :
    (N.divOuter c).StrictUniquePattern (fun z ↦ c * σ z) g k := by
  have hdec : ∀ M₁ M₂ x b, (N.divOuter c).StrictlyDecidesAt (fun z ↦ c * σ z) M₁ M₂ x b ↔
      N.StrictlyDecidesAt σ M₁ M₂ x b := fun M₁ M₂ x b ↦ by
    simp only [StrictlyDecidesAt, N.logit_divOuter σ hc]
  obtain ⟨hfull, hpat, hother⟩ := h
  exact ⟨fun x ↦ (hdec _ _ _ _).2 (hfull x), fun x ↦ (hdec _ _ _ _).2 (hpat x),
    fun k' hk' ↦ let ⟨x, hx⟩ := hother k' hk'; ⟨x, (hdec _ _ _ _).2 hx⟩⟩

/-- **The strict leaky ReLU classification, for every nonnegative slope `α ≠ 1`.** Slopes above
`1` reduce to slopes below `1` by `leakyRelu_eq_mul_inv`. -/
theorem strictPatternRealizable_leaky_iff_of_ne_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≠ 1) {g : Gate}
    (hg : IsXorLike g) (k : Fin 48) :
    StrictPatternRealizable (leakyRelu α) g k ↔ toyShape k ≠ (1, 1) := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact strictPatternRealizable_leaky_of_lt_one h0 hlt hg k
  refine ⟨fun h ↦ h.shape_ne (leakyRelu_monotone h0) hg, fun hk ↦ ?_⟩
  have hpos : 0 < α := by linarith
  obtain ⟨N, hN⟩ := (strictPatternRealizable_leaky_of_lt_one (inv_nonneg.2 hpos.le)
    (inv_lt_one_of_one_lt₀ hgt) hg k).2 hk
  have hfun : leakyRelu α = fun z ↦ α * leakyRelu α⁻¹ z := funext (leakyRelu_eq_mul_inv hpos)
  exact ⟨N.divOuter α, hfun ▸ hN.divOuter hpos.ne'⟩

/-- **Sanity check: strict realizability is not vacuous.** Pattern `47`, reported perfect by the
toy study, is strictly realizable with the ReLU, with `tanh` and with PyTorch's leaky slope `1/100`.
Pattern `0` (shape `(1, 1)`) is not strictly realizable with the ReLU. -/
theorem strictPatternRealizable_examples :
    StrictPatternRealizable relu xorGate 47 ∧ StrictPatternRealizable Real.tanh xnorGate 47 ∧
      StrictPatternRealizable (leakyRelu (1 / 100)) xorGate 47 ∧
      ¬ StrictPatternRealizable relu xorGate 0 := by
  have h₀ : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have h₁ : (1 / 100 : ℝ) ≠ 1 := by norm_num
  simp only [strictPatternRealizable_relu_iff (Or.inl rfl),
    strictPatternRealizable_tanh_iff (Or.inr rfl),
    strictPatternRealizable_leaky_iff_of_ne_one h₀ h₁ (Or.inl rfl)]
  decide

end BooleanCircuits
