import LeanInterp.BooleanCircuits.ToyIdentifiable

/-!
# Which of the toy study's 48 patterns can be the unique perfect subcircuit

The toy study trains a `2 → 3 → 3 → 1` network on XOR and lists which of its 48 node patterns
are perfect. The trained network itself is perfect, and the toy study leaves the full mask out of
its list. So the natural question is: for which patterns `k` is there a perfect network in which
`k` is the only perfect pattern (`TwoLayerNet.UniquePerfectPattern`)? We answer it exactly for
the ReLU and for the Heaviside step, for XOR and for XNOR.

* **ReLU.** Pattern `k` can be the unique perfect pattern exactly when its shape is not `(1, 1)`
  (`patternRealizable_relu_iff`). That is 39 of the 48 patterns.
* **Heaviside.** Pattern `k` can be the unique perfect pattern exactly when it keeps at least two
  first-layer neurons (`patternRealizable_heaviside_iff`). That is 27 of the 48 patterns
  (`toy_two_first_card`).

The impossible patterns need proofs. The shape `(1, 1)` is never perfect, for any monotone
activation (`toy_not_perfect_of_shape_one_one`). With the Heaviside step, a single first-layer
neuron outputs one bit `H(z)` of its pre-activation `z = a · x + b`, and the logit is a function
of that bit. So the output bit is a monotone or antitone function of `z`, and it is never XOR or
XNOR (`TwoLayerNet.not_perfect_heaviside_of_first_singleton`). This argument does not apply to the
ReLU, because a ReLU neuron can take three values on the four inputs.

The possible patterns need witnesses. `ToyWitnesses.lean` gives one network per shape, whose
unique perfect pattern keeps the first neurons of each layer. Relabeling the neurons of each layer
moves that pattern to any other pattern of the same shape (`toyWitness`). One computation checks
all 49 candidate masks of every relabeled witness (`reluWitness_uniqueB`, `stepWitness_uniqueB`).
For XNOR we flip the sign of the logit (`IntTwoLayerNet.flip`). The suffix `B` in `uniqueB` and
`perfectB` marks a Boolean test that Lean evaluates by computation.

A unique perfect pattern that is not a single deletion gives a false positive of the
single-deletion test: the network passes the test but is not node identifiable. With the ReLU
this happens for 33 of the 48 patterns (`singleDeletion_unsound_relu`).

## Main declarations

* `TwoLayerNet.UniquePerfectPattern`, `PatternRealizable`.
* `TwoLayerNet.not_perfect_heaviside_of_first_singleton`.
* `IntTwoLayerNet.relabel`, `layerRelabel`, `toyWitness`, `IntTwoLayerNet.uniqueB`.
* `reluWitness_uniqueB`, `stepWitness_uniqueB`.
* `patternRealizable_relu_iff`, `patternRealizable_heaviside_iff`, `toy_two_first_card`.
* `TwoLayerNet.UniquePerfectPattern.singleDeletion_unsound`, `singleDeletion_unsound_relu`,
  `toy_not_single_deletion_card`: false positives of the single-deletion test.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- Pattern `k` is the **unique perfect pattern** of a `2 → 3 → 3 → 1` network for `g` when the
full network is perfect and pattern `k` is the only one of the toy study's 48 patterns that is
perfect. Masks with an empty layer are never perfect for a non-constant gate, so then the
network has exactly two perfect masks: the full mask and pattern `k`. -/
def TwoLayerNet.UniquePerfectPattern (σ : ℝ → ℝ) (N : TwoLayerNet 3 3) (g : Gate) (k : Fin 48) :
    Prop :=
  N.Perfect σ Finset.univ Finset.univ g ∧
    ∀ k', N.Perfect σ (toyNodeMask k').1 (toyNodeMask k').2 g ↔ k' = k

/-- Pattern `k` is **realizable** as the unique perfect pattern for `σ` and `g` when some
`2 → 3 → 3 → 1` network with activation `σ` has `k` as its unique perfect pattern for `g`. -/
def PatternRealizable (σ : ℝ → ℝ) (g : Gate) (k : Fin 48) : Prop :=
  ∃ N : TwoLayerNet 3 3, N.UniquePerfectPattern σ g k

/-! ## The impossible patterns -/

/-- For `z ≤ z'`, either the step takes the same value at both points, or it goes from `0`
to `1`. -/
theorem heaviside_cases {z z' : ℝ} (h : z ≤ z') :
    heaviside z = heaviside z' ∨ (heaviside z = 0 ∧ heaviside z' = 1) := by
  unfold heaviside
  split_ifs with hz hz'
  · exact Or.inl rfl
  · exact absurd (hz.trans_le h) hz'
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl rfl

/-- **Any function of the step is monotone or antitone.** The step takes only the values `0` and
`1`, so a Boolean function of it changes value at most once. -/
theorem monotone_or_antitone_comp_heaviside (φ : ℝ → Bool) :
    Monotone (fun z ↦ φ (heaviside z)) ∨ Antitone (fun z ↦ φ (heaviside z)) := by
  rcases le_total (φ 0) (φ 1) with h | h
  · refine Or.inl fun z z' hzz' ↦ ?_
    rcases heaviside_cases hzz' with heq | ⟨h0, h1⟩
    · exact (congrArg φ heq).le
    · simpa only [h0, h1] using h
  · refine Or.inr fun z z' hzz' ↦ ?_
    rcases heaviside_cases hzz' with heq | ⟨h0, h1⟩
    · exact (congrArg φ heq).ge
    · simpa only [h0, h1] using h

/-- **With the Heaviside step, one first-layer neuron never suffices for XOR or XNOR**, whatever
the second layer. The neuron outputs one bit `H(z)` of an affine `z`, and the logit is a function
of that bit. -/
theorem TwoLayerNet.not_perfect_heaviside_of_first_singleton {h₁ h₂ : ℕ} (N : TwoLayerNet h₁ h₂)
    {i : Fin h₁} {M₂ : Finset (Fin h₂)} {g : Gate} (hg : IsXorLike g) :
    ¬ N.Perfect heaviside {i} M₂ g := by
  intro hp
  -- `φ t` is the output bit when the kept first-layer neuron outputs `t`.
  let φ : ℝ → Bool := fun t ↦
    outputBit (N.outBias + ∑ k ∈ M₂, N.outWeight k * heaviside (N.midBias k + N.midWeight k i * t))
  refine not_xorLike_of_readout (N.inWeight i 0) (N.inWeight i 1) (N.inBias i)
    (monotone_or_antitone_comp_heaviside φ) hg fun x ↦ ?_
  rw [← hp x, ← N.preact_eq_affine]
  simp only [φ, logit, hidden₂, Finset.sum_singleton]

/-- With the Heaviside step, a pattern that keeps one first-layer neuron is never perfect for
XOR or XNOR. -/
theorem toy_not_perfect_heaviside {N : TwoLayerNet 3 3} {g : Gate} (hg : IsXorLike g) {k : Fin 48}
    (hk : (toyShape k).1 = 1) :
    ¬ N.Perfect heaviside (toyNodeMask k).1 (toyNodeMask k).2 g := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (show (toyNodeMask k).1.card = 1 from hk)
  rw [hi]
  exact N.not_perfect_heaviside_of_first_singleton hg

/-- A realizable pattern is perfect in some network. -/
theorem PatternRealizable.exists_perfect {σ : ℝ → ℝ} {g : Gate} {k : Fin 48}
    (h : PatternRealizable σ g k) :
    ∃ N : TwoLayerNet 3 3, N.Perfect σ (toyNodeMask k).1 (toyNodeMask k).2 g := by
  obtain ⟨N, -, hall⟩ := h
  exact ⟨N, (hall k).2 rfl⟩

/-- **For every monotone activation, the nine patterns of shape `(1, 1)` are not realizable.** -/
theorem PatternRealizable.shape_ne {σ : ℝ → ℝ} (hσ : Monotone σ) {g : Gate} (hg : IsXorLike g)
    {k : Fin 48} (h : PatternRealizable σ g k) : toyShape k ≠ (1, 1) := by
  intro hk
  obtain ⟨N, hN⟩ := h.exists_perfect
  exact toy_not_perfect_of_shape_one_one hσ N hg hk hN

/-! ## Relabeled witnesses, checked by computation -/

/-- **Relabeling** the neurons of an integer network: new first-layer neuron `i` is old neuron
`ρ₁ i`, and new second-layer neuron `j` is old neuron `ρ₂ j`. -/
def IntTwoLayerNet.relabel {h₁ h₂ : ℕ} (N : IntTwoLayerNet h₁ h₂) (ρ₁ : Fin h₁ → Fin h₁)
    (ρ₂ : Fin h₂ → Fin h₂) : IntTwoLayerNet h₁ h₂ where
  inWeight i := N.inWeight (ρ₁ i)
  inBias i := N.inBias (ρ₁ i)
  midWeight j i := N.midWeight (ρ₂ j) (ρ₁ i)
  midBias j := N.midBias (ρ₂ j)
  outWeight j := N.outWeight (ρ₂ j)
  outBias := N.outBias

/-- The relabeling for a 3-bit layer mask `m` between `1` and `7`. New neuron `i` is old neuron
`layerRelabel m i`. It sends the neurons kept by `m` to the old positions `0, 1, …`, where the base
witness keeps its neurons. For example `m = 6` keeps neurons `1, 2`, and `layerRelabel 6` sends
new neurons `1, 2` to old neurons `0, 1`. The masks `1`, `3` and `7` already keep the first
neurons, so they need no relabeling. -/
def layerRelabel : ℕ → Fin 3 → Fin 3
  | 2 => ![1, 0, 2]
  | 4 => ![2, 1, 0]
  | 5 => ![0, 2, 1]
  | 6 => ![2, 0, 1]
  | _ => id

/-- The **witness for pattern `k`**: the base witness for the shape of `k`, with its neurons
relabeled so that its unique perfect pattern becomes `k`. -/
def toyWitness (base : ℕ × ℕ → IntTwoLayerNet 3 3) (k : Fin 48) : IntTwoLayerNet 3 3 :=
  (base (toyShape k)).relabel (layerRelabel (toyLayerMasks k).1)
    (layerRelabel (toyLayerMasks k).2)

/-- The ReLU base witness for each shape. Shape `(1, 1)` and the full shape `(3, 3)` have no
witness; the last case returns `toyRelu32` for them, and the classification never uses it. -/
def reluBase : ℕ × ℕ → IntTwoLayerNet 3 3
  | (1, 2) => toyRelu12
  | (1, 3) => toyRelu13
  | (2, 1) => toyRelu21
  | (2, 2) => toyRelu22
  | (2, 3) => toyRelu23
  | (3, 1) => toyRelu31
  | (3, 2) => toyRelu32
  | _ => toyRelu32

/-- The Heaviside base witness for each shape with at least two first-layer neurons. The other
shapes have no witness; the last case returns `toyStep32` for them, and the classification never
uses it. -/
def stepBase : ℕ × ℕ → IntTwoLayerNet 3 3
  | (2, 1) => toyStep21
  | (2, 2) => toyStep22
  | (2, 3) => toyStep23
  | (3, 1) => toyStep31
  | (3, 2) => toyStep32
  | _ => toyStep32

/-- A Boolean test that pattern `k` is the unique perfect pattern of an integer network: the full
mask is perfect, and among the 48 patterns exactly pattern `k` is. -/
def IntTwoLayerNet.uniqueB (N : IntTwoLayerNet 3 3) (τ : ℤ → ℤ) (g : Gate) (k : Fin 48) : Bool :=
  N.perfectB τ Finset.univ Finset.univ g &&
    (List.finRange 48).all fun k' ↦
      N.perfectB τ (toyNodeMask k').1 (toyNodeMask k').2 g == decide (k' = k)

/-- **The integer test transfers to the real network.** If `σ` agrees with `τ` on integers and
the test passes, then `k` is the unique perfect pattern of the real network. -/
theorem IntTwoLayerNet.uniquePerfectPattern_of_uniqueB {σ : ℝ → ℝ} {τ : ℤ → ℤ}
    (hστ : ∀ z : ℤ, σ z = τ z) (N : IntTwoLayerNet 3 3) {g : Gate} {k : Fin 48}
    (h : N.uniqueB τ g k = true) : N.toReal.UniquePerfectPattern σ g k := by
  simp only [uniqueB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    beq_iff_eq] at h
  refine ⟨(N.perfect_toReal_iff hστ _ _ _).2 h.1, fun k' ↦ ?_⟩
  rw [N.perfect_toReal_iff hστ, h.2 k', decide_eq_true_iff]

/-- Flipping the logit turns the XOR test into the XNOR test. -/
theorem IntTwoLayerNet.uniqueB_flip (N : IntTwoLayerNet 3 3) (τ : ℤ → ℤ) (k : Fin 48) :
    N.flip.uniqueB τ xnorGate k = N.uniqueB τ xorGate k := by
  simp only [uniqueB, perfectB_flip]

/-- **The ReLU witnesses pass the test.** For every pattern `k` of shape other than `(1, 1)`, the
relabeled ReLU witness has `k` as its unique perfect pattern for XOR. This checks all 49
candidate masks of 39 networks on all four inputs, by computation in the kernel. -/
theorem reluWitness_uniqueB :
    ∀ k : Fin 48, toyShape k ≠ (1, 1) →
      (toyWitness reluBase k).uniqueB reluInt xorGate k = true := by
  decide +kernel

/-- **The Heaviside witnesses pass the test.** For every pattern `k` that keeps at least two
first-layer neurons, the relabeled Heaviside witness has `k` as its unique perfect pattern for
XOR. -/
theorem stepWitness_uniqueB :
    ∀ k : Fin 48, 2 ≤ (toyShape k).1 →
      (toyWitness stepBase k).uniqueB stepInt xorGate k = true := by
  decide +kernel

/-- A passing XOR witness gives realizability for XOR and, flipped, for XNOR. -/
theorem patternRealizable_of_uniqueB {σ : ℝ → ℝ} {τ : ℤ → ℤ} (hστ : ∀ z : ℤ, σ z = τ z)
    {N : IntTwoLayerNet 3 3} {k : Fin 48} (h : N.uniqueB τ xorGate k = true) {g : Gate}
    (hg : IsXorLike g) : PatternRealizable σ g k := by
  rcases hg with rfl | rfl
  · exact ⟨N.toReal, N.uniquePerfectPattern_of_uniqueB hστ h⟩
  · exact ⟨N.flip.toReal, N.flip.uniquePerfectPattern_of_uniqueB hστ (by rwa [N.uniqueB_flip])⟩

/-! ## The classification -/

/-- **The ReLU classification.** For XOR or XNOR, pattern `k` is the unique perfect pattern of
some perfect ReLU network `2 → 3 → 3 → 1` exactly when its shape is not `(1, 1)`. -/
theorem patternRealizable_relu_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable relu g k ↔ toyShape k ≠ (1, 1) :=
  ⟨fun h ↦ h.shape_ne relu_monotone hg,
    fun hk ↦ patternRealizable_of_uniqueB relu_intCast (reluWitness_uniqueB k hk) hg⟩

/-- **The Heaviside classification.** For XOR or XNOR, pattern `k` is the unique perfect pattern
of some perfect Heaviside network `2 → 3 → 3 → 1` exactly when it keeps at least two first-layer
neurons. -/
theorem patternRealizable_heaviside_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable heaviside g k ↔ 2 ≤ (toyShape k).1 := by
  refine ⟨fun h ↦ ?_,
    fun hk ↦ patternRealizable_of_uniqueB heaviside_intCast (stepWitness_uniqueB k hk) hg⟩
  obtain ⟨N, hN⟩ := h.exists_perfect
  -- Every pattern keeps at least one first-layer neuron, so `n₁ < 2` means `n₁ = 1`.
  have hpos := (toy_layers_nonempty k).1
  by_contra hlt
  exact toy_not_perfect_heaviside hg (by omega) hN

/-- Exactly 27 patterns keep at least two first-layer neurons. -/
theorem toy_two_first_card :
    (Finset.univ.filter (fun k : Fin 48 ↦ 2 ≤ (toyShape k).1)).card = 27 := by
  decide

/-- **Sanity check: the classification is not vacuous.** Pattern `47`, reported perfect by the
toy study, is realizable for both activations. Pattern `0` is realizable for neither. Pattern `2`
(shape `(1, 2)`) is realizable only for the ReLU. -/
theorem patternRealizable_examples :
    PatternRealizable relu xorGate 47 ∧ PatternRealizable heaviside xorGate 47 ∧
      ¬ PatternRealizable relu xorGate 0 ∧ ¬ PatternRealizable heaviside xorGate 0 ∧
      PatternRealizable relu xorGate 2 ∧ ¬ PatternRealizable heaviside xorGate 2 := by
  simp only [patternRealizable_relu_iff (Or.inl rfl), patternRealizable_heaviside_iff (Or.inl rfl)]
  decide

/-! ## False positives of the single-deletion test -/

/-- Each single deletion in the first layer is a pattern of shape `(2, 3)`. -/
theorem exists_toyNodeMask_erase_first (i : Fin 3) :
    ∃ k, toyNodeMask k = (Finset.univ.erase i, Finset.univ) ∧ toyShape k = (2, 3) := by
  revert i
  decide

/-- Each single deletion in the second layer is a pattern of shape `(3, 2)`. -/
theorem exists_toyNodeMask_erase_second (j : Fin 3) :
    ∃ k, toyNodeMask k = (Finset.univ, Finset.univ.erase j) ∧ toyShape k = (3, 2) := by
  revert j
  decide

/-- A network with a unique perfect pattern is not node identifiable: the full mask and pattern
`k` are two different perfect masks. -/
theorem TwoLayerNet.UniquePerfectPattern.not_nodeIdentifiable {σ : ℝ → ℝ} {N : TwoLayerNet 3 3}
    {g : Gate} {k : Fin 48} (h : N.UniquePerfectPattern σ g k) : ¬ N.NodeIdentifiable σ g := by
  rw [N.nodeIdentifiable_iff_of_perfect_univ h.1]
  exact fun hid ↦ toyNodeMask_ne_univ k (hid _ ((h.2 k).2 rfl))

/-- **A unique perfect pattern that is not a single deletion gives a false positive.** If
pattern `k` is the unique perfect pattern and its shape is neither `(2, 3)` nor `(3, 2)`, then no
single deletion is perfect, yet the network is not node identifiable. -/
theorem TwoLayerNet.UniquePerfectPattern.singleDeletion_unsound {σ : ℝ → ℝ} {N : TwoLayerNet 3 3}
    {g : Gate} {k : Fin 48} (h : N.UniquePerfectPattern σ g k) (h23 : toyShape k ≠ (2, 3))
    (h32 : toyShape k ≠ (3, 2)) : N.PassesSingleDeletionTest σ g ∧ ¬ N.NodeIdentifiable σ g := by
  refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, h.not_nodeIdentifiable⟩
  · -- The deletion of `i` is a pattern `k'` of shape `(2, 3)`. If it were perfect, `k' = k`.
    obtain ⟨k', hk', hshape⟩ := exists_toyNodeMask_erase_first i
    have hp : N.Perfect σ (toyNodeMask k').1 (toyNodeMask k').2 g := by rwa [hk']
    have hkk : k' = k := (h.2 k').1 hp
    subst hkk
    exact h23 hshape
  · obtain ⟨k', hk', hshape⟩ := exists_toyNodeMask_erase_second j
    have hp : N.Perfect σ (toyNodeMask k').1 (toyNodeMask k').2 g := by rwa [hk']
    have hkk : k' = k := (h.2 k').1 hp
    subst hkk
    exact h32 hshape

/-- **False positives for 33 patterns.** For every pattern `k` whose shape is not
`(1, 1)`, `(2, 3)` or `(3, 2)`, some perfect ReLU network passes the single-deletion test for XOR
without being node identifiable, because pattern `k` is perfect. -/
theorem singleDeletion_unsound_relu (k : Fin 48) (h11 : toyShape k ≠ (1, 1))
    (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.Perfect relu Finset.univ Finset.univ xorGate ∧
      N.PassesSingleDeletionTest relu xorGate ∧ ¬ N.NodeIdentifiable relu xorGate := by
  obtain ⟨N, hN⟩ := (patternRealizable_relu_iff (Or.inl rfl) k).2 h11
  exact ⟨N, hN.1, hN.singleDeletion_unsound h23 h32⟩

/-- Exactly 33 patterns have a shape other than `(1, 1)`, `(2, 3)` and `(3, 2)`. -/
theorem toy_not_single_deletion_card :
    (Finset.univ.filter (fun k : Fin 48 ↦
      toyShape k ≠ (1, 1) ∧ toyShape k ≠ (2, 3) ∧ toyShape k ≠ (3, 2))).card = 33 := by
  decide

end BooleanCircuits
