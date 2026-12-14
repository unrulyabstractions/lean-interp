import LeanInterp.BooleanCircuits.Flip

/-!
# Width is not the condition: XOR networks with three hidden neurons

At width two every XOR network is node identifiable (`MinimalWidth.lean`). At width three both
outcomes occur.

* `dupNet` duplicates a neuron. Its hidden neurons are `relu(x₀ + x₁)`, `relu(x₀ + x₁ - 1)` and
  `relu(x₀ + x₁ - 1)` again, with output weights `1, -3, -3` and output bias `-1/2`. The masks
  `{0, 1}` and `{0, 2}` are both minimal perfect, so neither node identifiability nor the weaker
  uniqueness of the minimal perfect mask holds. The two masks compute the same logits, so the
  minimal perfect mask is unique up to logit equivalence.
* `signNet` is node identifiable. Its neurons are `relu(x₀ + x₁ - 1)`, `relu(x₀)` and `relu(x₁)`
  with output weights `-2, 1, 1` and output bias `-1/2`. The flip lemma forces each neuron into
  every perfect mask: neuron `1` is the only positive reader of `x₀`, neuron `2` the only positive
  reader of `x₁`, and neuron `0` the only negative reader of `x₀`.
* `stepNet` is the same story with the Heaviside step: `H(x₀ + x₁ - 1/2)`, `H(x₀ - 1/2)` and
  `H(x₁ - 1/2)` with output weights `1, -3/10, -3/10` and output bias `-1/2`. On bits,
  `H(xⱼ - 1/2) = relu(xⱼ) = xⱼ`, so this network has the same logits as the mixed network with a
  step neuron and two ReLU neurons.

The exact condition is simple. For XOR or XNOR, masks of size `0` and `1` are never perfect. So
a perfect network of width `w` is node identifiable exactly when no mask of size between `2` and
`w - 1` is perfect (`OneLayerNet.nodeIdentifiable_iff_no_proper_perfect`). At width three this
says that no pair of neurons satisfies the orthant criterion
(`OneLayerNet.nodeIdentifiable_iff_no_pair_inOrthant`).

## Main declarations

* `dupNet`, `dupNet_minimalPerfect_01`, `dupNet_minimalPerfect_02`,
  `dupNet_not_nodeIdentifiable`, `dupNet_not_uniqueMinimalPerfect`,
  `dupNet_uniqueMinimalPerfectUpToEquiv`.
* `signNet`, `signNet_nodeIdentifiable`; `stepNet`, `stepNet_nodeIdentifiable`.
* `OneLayerNet.nodeIdentifiable_iff_no_proper_perfect`,
  `OneLayerNet.nodeIdentifiable_iff_no_pair_inOrthant`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## The exact condition -/

/-- **Identifiability for XOR-like gates.** For a monotone activation and a perfect network of any
width `w`, node identifiability holds exactly when no mask with at least `2` and fewer than `w`
neurons is perfect. Smaller masks never are. -/
theorem OneLayerNet.nodeIdentifiable_iff_no_proper_perfect {w : ℕ} {σ : ℝ → ℝ}
    (hσ : Monotone σ) (N : OneLayerNet w) {g : Gate} (hg : IsXorLike g)
    (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ M : Finset (Fin w), 2 ≤ M.card → M.card < w → ¬ N.Perfect σ M g := by
  rw [N.nodeIdentifiable_iff_of_perfect_univ σ h]
  constructor
  · intro hall M _ hlt hp
    have := hall M hp
    subst this
    simp at hlt
  · intro hno M hp
    have h2 : 2 ≤ M.card := by simpa [widthBound_of_xorLike hg] using N.widthBound_le_card hσ hp
    have hle : M.card ≤ w := by simpa using Finset.card_le_univ M
    refine Finset.eq_univ_of_card M ?_
    by_contra hne
    exact hno M h2 (by simp at hne; omega) hp

/-- **The exact condition at width three.** A perfect XOR or XNOR network with three hidden
neurons and a monotone activation is node identifiable exactly when no pair of neurons satisfies
the orthant criterion. -/
theorem OneLayerNet.nodeIdentifiable_iff_no_pair_inOrthant {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet 3) {g : Gate} (hg : IsXorLike g) (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ M : Finset (Fin 3), M.card = 2 →
      ¬ InOrthant g (fun x ↦ N.outBias + ∑ i ∈ M, N.contribution σ i x) := by
  rw [N.nodeIdentifiable_iff_no_proper_perfect hσ hg h]
  simp only [← OneLayerNet.perfect_iff_inOrthant]
  constructor
  · intro hno M hM
    exact hno M hM.ge (by omega)
  · intro hno M h2 h3
    exact hno M (by omega)

/-! ## A duplicated neuron: two minimal perfect masks -/

/-- The network `relu(x₀ + x₁) - 3 relu(x₀ + x₁ - 1) - 3 relu(x₀ + x₁ - 1) - 1/2`. Its last two
neurons are copies. -/
noncomputable def dupNet : OneLayerNet 3 where
  inWeight _ _ := 1
  inBias := ![0, -1, -1]
  outWeight := ![1, -3, -3]
  outBias := -1/2

/-- `dupNet` computes XOR. -/
theorem dupNet_perfect : dupNet.Perfect relu Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, Fin.sum_univ_three,
    dupNet, xorGate, relu, outputBit]

/-- The mask `{0, 1}` of `dupNet` computes XOR. -/
theorem dupNet_perfect_01 : dupNet.Perfect relu {0, 1} xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, dupNet, xorGate,
    relu, outputBit]

/-- The mask `{0, 2}` of `dupNet` computes XOR. -/
theorem dupNet_perfect_02 : dupNet.Perfect relu {0, 2} xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, dupNet, xorGate,
    relu, outputBit]

/-- A perfect XOR mask with two neurons is minimal perfect, because no smaller mask computes
XOR. -/
theorem OneLayerNet.minimalPerfect_of_card_two {w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet w) {M : Finset (Fin w)} (hM : M.card = 2) {g : Gate} (hg : IsXorLike g)
    (hp : N.Perfect σ M g) : N.MinimalPerfect σ M g :=
  ⟨hp, fun M' hM' ↦
    N.not_perfect_of_card_le_one hσ (by have := Finset.card_lt_card hM'; omega) hg⟩

/-- `{0, 1}` is a minimal perfect mask of `dupNet`. -/
theorem dupNet_minimalPerfect_01 : dupNet.MinimalPerfect relu {0, 1} xorGate :=
  dupNet.minimalPerfect_of_card_two relu_monotone (by decide) (Or.inl rfl) dupNet_perfect_01

/-- `{0, 2}` is a minimal perfect mask of `dupNet`. -/
theorem dupNet_minimalPerfect_02 : dupNet.MinimalPerfect relu {0, 2} xorGate :=
  dupNet.minimalPerfect_of_card_two relu_monotone (by decide) (Or.inl rfl) dupNet_perfect_02

/-- **`dupNet` is not node identifiable**: `{0, 1}` and `{0, 2}` are both perfect. -/
theorem dupNet_not_nodeIdentifiable : ¬ dupNet.NodeIdentifiable relu xorGate := by
  rintro ⟨M, -, huniq⟩
  have h := (huniq _ dupNet_perfect_01).trans (huniq _ dupNet_perfect_02).symm
  revert h
  decide

/-- **`dupNet` has two minimal perfect masks**, `{0, 1}` and `{0, 2}`, which are incomparable. -/
theorem dupNet_not_uniqueMinimalPerfect : ¬ dupNet.UniqueMinimalPerfect relu xorGate := by
  rintro ⟨M, -, huniq⟩
  have h := (huniq _ dupNet_minimalPerfect_01).trans (huniq _ dupNet_minimalPerfect_02).symm
  revert h
  decide

/-! ## Width three and identifiable -/

/-- If neuron `k` is the only neuron with a positive (or only one with a negative) effective sign
`uₖ aₖⱼ` on some input, then the flip lemma puts `k` in every perfect XOR mask. -/
theorem OneLayerNet.mem_of_unique_sign {w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ)
    (N : OneLayerNet w) {M : Finset (Fin w)} {g : Gate} (hg : IsXorLike g)
    (hp : N.Perfect σ M g) (j : Fin 2) (k : Fin w)
    (hk : (∀ i, 0 < N.outWeight i * N.inWeight i j → i = k) ∨
      (∀ i, N.outWeight i * N.inWeight i j < 0 → i = k)) : k ∈ M := by
  obtain ⟨⟨i, hi, hpos⟩, ⟨i', hi', hneg⟩⟩ := N.flip_lemma hσ hg hp j
  rcases hk with hk | hk
  · exact hk i hpos ▸ hi
  · exact hk i' hneg ▸ hi'

/-- The network `-2 relu(x₀ + x₁ - 1) + relu(x₀) + relu(x₁) - 1/2`. -/
noncomputable def signNet : OneLayerNet 3 where
  inWeight := ![![1, 1], ![1, 0], ![0, 1]]
  inBias := ![-1, 0, 0]
  outWeight := ![-2, 1, 1]
  outBias := -1/2

/-- `signNet` computes XOR. -/
theorem signNet_perfect : signNet.Perfect relu Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, Fin.sum_univ_three,
    signNet, xorGate, relu, outputBit]

/-- **`signNet` is node identifiable.** By the flip lemma each of its three neurons lies in every
perfect mask. -/
theorem signNet_nodeIdentifiable : signNet.NodeIdentifiable relu xorGate := by
  refine (signNet.nodeIdentifiable_iff_of_perfect_univ relu signNet_perfect).2 fun M hp ↦ ?_
  have hmem := signNet.mem_of_unique_sign relu_monotone (Or.inl rfl) hp
  refine Finset.eq_univ_of_forall fun k ↦ ?_
  fin_cases k
  · exact hmem 0 0 (Or.inr fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [signNet] at hi)
  · exact hmem 0 1 (Or.inl fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [signNet] at hi)
  · exact hmem 1 2 (Or.inl fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [signNet] at hi)

/-- The Heaviside network `H(x₀ + x₁ - 1/2) - (3/10) H(x₀ - 1/2) - (3/10) H(x₁ - 1/2) - 1/2`. -/
noncomputable def stepNet : OneLayerNet 3 where
  inWeight := ![![1, 1], ![1, 0], ![0, 1]]
  inBias := ![-1/2, -1/2, -1/2]
  outWeight := ![1, -3/10, -3/10]
  outBias := -1/2

/-- `stepNet` computes XOR. -/
theorem stepNet_perfect : stepNet.Perfect heaviside Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, Fin.sum_univ_three,
    stepNet, xorGate, heaviside, outputBit]

/-- **`stepNet` is node identifiable.** Neuron `0` is the only positive reader of `x₀`, neuron `1`
the only negative reader of `x₀`, and neuron `2` the only negative reader of `x₁`. -/
theorem stepNet_nodeIdentifiable : stepNet.NodeIdentifiable heaviside xorGate := by
  refine (stepNet.nodeIdentifiable_iff_of_perfect_univ heaviside stepNet_perfect).2 fun M hp ↦ ?_
  have hmem := stepNet.mem_of_unique_sign heaviside_monotone (Or.inl rfl) hp
  refine Finset.eq_univ_of_forall fun k ↦ ?_
  fin_cases k
  · exact hmem 0 0 (Or.inl fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [stepNet] at hi)
  · exact hmem 0 1 (Or.inr fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [stepNet] at hi)
  · exact hmem 1 2 (Or.inr fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [stepNet] at hi)

/-- **Sanity check: the width-three condition is not vacuous.** `dupNet` and `signNet` both meet
its hypotheses (a monotone activation and a perfect full mask). One has a perfect pair and one does
not, so the condition separates them. -/
theorem widthThree_condition_separates :
    (¬ ∀ M : Finset (Fin 3), M.card = 2 → ¬ dupNet.Perfect relu M xorGate) ∧
      (∀ M : Finset (Fin 3), M.card = 2 → ¬ signNet.Perfect relu M xorGate) := by
  refine ⟨fun h ↦ h {0, 1} (by decide) dupNet_perfect_01, fun M hM hp ↦ ?_⟩
  have := (signNet.nodeIdentifiable_iff_no_proper_perfect relu_monotone (Or.inl rfl)
    signNet_perfect).1 signNet_nodeIdentifiable M hM.ge (by omega)
  exact this hp

/-! ## A duplicated neuron is one explanation up to equivalence -/

/-- In `dupNet` the masks `{0, 1}` and `{0, 2}` are logit equivalent: neurons `1` and `2` are
copies. -/
theorem dupNet_logitEquivalent : dupNet.LogitEquivalent relu {0, 1} {0, 2} := by
  intro x
  simp [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact, dupNet]

/-- Every minimal perfect mask of `dupNet` is `{0, 1}` or `{0, 2}`. Neuron `0` is the only
positive reader of `x₀`, so the flip lemma keeps it. A mask needs two neurons, and a mask with
both copies contains the perfect mask `{0, 1}`. -/
theorem dupNet_minimalPerfect_cases {M : Finset (Fin 3)}
    (h : dupNet.MinimalPerfect relu M xorGate) : M = {0, 1} ∨ M = {0, 2} := by
  obtain ⟨hp, hmin⟩ := h
  have h0 : (0 : Fin 3) ∈ M := dupNet.mem_of_unique_sign relu_monotone (Or.inl rfl) hp 0 0
    (Or.inl fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [dupNet] at hi)
  have hcard : 2 ≤ M.card := by
    by_contra hlt
    exact dupNet.not_perfect_of_card_le_one relu_monotone (by omega) (Or.inl rfl) hp
  have h12 : ¬ ((1 : Fin 3) ∈ M ∧ (2 : Fin 3) ∈ M) := by
    rintro ⟨h1, h2⟩
    have huniv : M = Finset.univ := by
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    exact hmin {0, 1} (by rw [huniv]; decide) dupNet_perfect_01
  by_cases h1 : (1 : Fin 3) ∈ M
  · have h2 : (2 : Fin 3) ∉ M := fun h2 ↦ h12 ⟨h1, h2⟩
    left
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  · by_cases h2 : (2 : Fin 3) ∈ M
    · right
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · -- Otherwise `M ⊆ {0}`, which has one element.
      have hsub : M ⊆ {0} := fun i hi ↦ by fin_cases i <;> simp_all
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega

/-- **Sanity check: the headline notion forgives copies.** `dupNet` has two minimal perfect masks
(`dupNet_not_uniqueMinimalPerfect`), but they are logit equivalent, so `dupNet` has a unique
minimal perfect mask up to equivalence. -/
theorem dupNet_uniqueMinimalPerfectUpToEquiv :
    dupNet.UniqueMinimalPerfectUpToEquiv relu xorGate := by
  refine ⟨⟨_, dupNet_minimalPerfect_01⟩, fun M M' hM hM' x ↦ ?_⟩
  rcases dupNet_minimalPerfect_cases hM with rfl | rfl <;>
    rcases dupNet_minimalPerfect_cases hM' with rfl | rfl
  · rfl
  · exact dupNet_logitEquivalent x
  · exact (dupNet_logitEquivalent x).symm
  · rfl

end BooleanCircuits
