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
  `dupNet_uniqueMinimalPerfectUpToEquiv`, `dupNet_uniqueMinimalPerfectUpToContrib`.
* `disjointDualXorNet`, `disjointDualXorNet_uniqueMinimalPerfectUpToEquiv`,
  `disjointDualXorNet_not_uniqueMinimalPerfectUpToContrib`,
  `disjointDualXorNet_not_uniqueMinimalPerfectUpToScaledContrib`.
* `rescaledDupNet`, `rescaledDupNet_uniqueMinimalPerfectUpToScaledContrib`,
  `rescaledDupNet_not_uniqueMinimalPerfectUpToEquiv`.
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

/-- **Sanity check: logit equivalence forgives exact copies.** `dupNet` has two minimal perfect
masks (`dupNet_not_uniqueMinimalPerfect`), and they are logit equivalent. -/
theorem dupNet_uniqueMinimalPerfectUpToEquiv :
    dupNet.UniqueMinimalPerfectUpToEquiv relu xorGate := by
  refine ⟨⟨_, dupNet_minimalPerfect_01⟩, fun M M' hM hM' x ↦ ?_⟩
  rcases dupNet_minimalPerfect_cases hM with rfl | rfl <;>
    rcases dupNet_minimalPerfect_cases hM' with rfl | rfl
  · rfl
  · exact dupNet_logitEquivalent x
  · exact (dupNet_logitEquivalent x).symm
  · rfl

/-- In `dupNet`, `{0, 1}` and `{0, 2}` are also structurally contribution equivalent: swapping
neuron `1` with neuron `2` preserves each neuron's contribution function. -/
theorem dupNet_contributionEquiv : dupNet.ContributionEquiv relu {0, 1} {0, 2} := by
  let f : ({0, 1} : Finset (Fin 3)) → ({0, 2} : Finset (Fin 3)) := fun i ↦
    if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  let g : ({0, 2} : Finset (Fin 3)) → ({0, 1} : Finset (Fin 3)) := fun j ↦
    if j.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  refine ⟨⟨f, g, fun i ↦ ?_, fun j ↦ ?_⟩, fun i x ↦ ?_⟩
  · ext
    have hi : i.val = 0 ∨ i.val = 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    rcases hi with h | h <;> simp [f, g, h]
  · ext
    have hj : j.val = 0 ∨ j.val = 2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using j.property
    rcases hj with h | h <;> simp [f, g, h]
  · have hi : i.val = 0 ∨ i.val = 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    rcases hi with h | h <;>
      simp [f, h, OneLayerNet.contribution, OneLayerNet.preact_eq, dupNet]

/-- **`dupNet` has a unique minimal perfect mask up to contribution equivalence.** -/
theorem dupNet_uniqueMinimalPerfectUpToContrib :
    dupNet.UniqueMinimalPerfectUpToContrib relu xorGate := by
  refine ⟨⟨_, dupNet_minimalPerfect_01⟩, fun M M' hM hM' ↦ ?_⟩
  rcases dupNet_minimalPerfect_cases hM with rfl | rfl <;>
    rcases dupNet_minimalPerfect_cases hM' with rfl | rfl
  · exact ⟨Equiv.refl _, fun _ _ ↦ rfl⟩
  · exact dupNet_contributionEquiv
  · obtain ⟨e, he⟩ := dupNet_contributionEquiv
    exact ⟨e.symm, fun j x ↦ by simpa using (he (e.symm j) x).symm⟩
  · exact ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

/-! ## Separating extensional logit equivalence from structural contribution equivalence -/

/-- A width-four ReLU network housing two completely disjoint XOR mechanisms: `{0, 1}` computes
`relu(x₀ - x₁) + relu(x₁ - x₀) - 1/2`, and `{2, 3}` computes
`relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - 1/2`. Both minimal perfect subcircuits produce the same
logit vector `(-1/2, 1/2, 1/2, -1/2)` on the four inputs, yet their four hidden neurons compute
four pairwise non-proportional contribution functions. -/
noncomputable def disjointDualXorNet : OneLayerNet 4 where
  inWeight := ![![1, -1], ![-1, 1], ![1, 1], ![1, 1]]
  inBias := ![0, 0, 0, -1]
  outWeight := ![1, 1, 1, -2]
  outBias := -1 / 2

/-- The full mask of `disjointDualXorNet` computes XOR. -/
theorem disjointDualXorNet_perfect : disjointDualXorNet.Perfect relu Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
    Fin.sum_univ_four, disjointDualXorNet, xorGate, relu, outputBit]

/-- The subcircuit `{0, 1}` of `disjointDualXorNet` is minimal perfect for XOR. -/
theorem disjointDualXorNet_minimal_01 :
    disjointDualXorNet.MinimalPerfect relu {0, 1} xorGate := by
  refine disjointDualXorNet.minimalPerfect_of_card_two relu_monotone (by decide) (Or.inl rfl) ?_
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
    disjointDualXorNet, xorGate, relu, outputBit]

/-- The subcircuit `{2, 3}` of `disjointDualXorNet` is minimal perfect for XOR. -/
theorem disjointDualXorNet_minimal_23 :
    disjointDualXorNet.MinimalPerfect relu {2, 3} xorGate := by
  refine disjointDualXorNet.minimalPerfect_of_card_two relu_monotone (by decide) (Or.inl rfl) ?_
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
    disjointDualXorNet, xorGate, relu, outputBit]

/-- The minimal perfect masks of `disjointDualXorNet` are exactly `{0, 1}` and `{2, 3}`. -/
theorem disjointDualXorNet_minimal_cases {M : Finset (Fin 4)}
    (hM : disjointDualXorNet.MinimalPerfect relu M xorGate) : M = {0, 1} ∨ M = {2, 3} := by
  obtain ⟨hp, hmin⟩ := hM
  have hcard : 2 ≤ M.card := by
    by_contra hlt
    exact disjointDualXorNet.not_perfect_of_card_le_one relu_monotone (by omega) (Or.inl rfl) hp
  by_cases h01 : ({0, 1} : Finset (Fin 4)) ⊆ M
  · left
    by_contra hne
    exact hmin {0, 1} (Finset.ssubset_iff_subset_ne.mpr ⟨h01, fun h ↦ hne h.symm⟩)
      disjointDualXorNet_minimal_01.1
  · by_cases h23 : ({2, 3} : Finset (Fin 4)) ⊆ M
    · right
      by_contra hne
      exact hmin {2, 3} (Finset.ssubset_iff_subset_ne.mpr ⟨h23, fun h ↦ hne h.symm⟩)
        disjointDualXorNet_minimal_23.1
    · have hcases : M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} := by
        clear hp hmin
        revert M hcard h01 h23
        decide
      rcases hcases with rfl | rfl | rfl | rfl
      · have h := hp ![true, true]
        norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
          disjointDualXorNet, xorGate, relu, outputBit] at h
      · have h := hp ![false, true]
        norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
          disjointDualXorNet, xorGate, relu, outputBit] at h
      · have h := hp ![true, true]
        norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
          disjointDualXorNet, xorGate, relu, outputBit] at h
      · have h := hp ![true, false]
        norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
          disjointDualXorNet, xorGate, relu, outputBit] at h

/-- **Logit equivalence equates two disjoint XOR mechanisms.** `disjointDualXorNet` passes
`UniqueMinimalPerfectUpToEquiv` even though `{0, 1}` and `{2, 3}` are disjoint. -/
theorem disjointDualXorNet_uniqueMinimalPerfectUpToEquiv :
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} ∧
      disjointDualXorNet.UniqueMinimalPerfectUpToEquiv relu xorGate := by
  have heq : disjointDualXorNet.LogitEquivalent relu {0, 1} {2, 3} := by
    rw [OneLayerNet.LogitEquivalent, Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      disjointDualXorNet, relu]
  refine ⟨by decide, ⟨{0, 1}, disjointDualXorNet_minimal_01⟩, fun M M' hM hM' x ↦ ?_⟩
  rcases disjointDualXorNet_minimal_cases hM with rfl | rfl <;>
    rcases disjointDualXorNet_minimal_cases hM' with rfl | rfl
  · rfl
  · exact heq x
  · exact (heq x).symm
  · rfl

/-- **Scaled contribution equivalence separates the two disjoint XOR mechanisms.** In
`disjointDualXorNet`, no neuron of `{2, 3}` is a positive multiple of neuron `0` (`relu(x₀ - x₁)`):
neuron `2` is positive at `(0, 1)` where neuron `0` is `0`, and neuron `3` is `0` at `(1, 0)` where
neuron `0` is `1`. -/
theorem disjointDualXorNet_not_uniqueMinimalPerfectUpToScaledContrib :
    ¬ disjointDualXorNet.UniqueMinimalPerfectUpToScaledContrib relu xorGate := by
  intro h
  obtain ⟨e, he⟩ := h.2 {0, 1} {2, 3} disjointDualXorNet_minimal_01 disjointDualXorNet_minimal_23
  obtain ⟨c, hc, hcx⟩ := he ⟨0, by decide⟩
  have hmem : (e ⟨0, by decide⟩).val = 2 ∨ (e ⟨0, by decide⟩).val = 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (e ⟨0, by decide⟩).property
  rcases hmem with h2 | h3
  · have h01 := hcx ![false, true]
    rw [h2] at h01
    norm_num [OneLayerNet.contribution, OneLayerNet.preact_eq, disjointDualXorNet, relu] at h01
  · have h10 := hcx ![true, false]
    rw [h3] at h10
    norm_num [OneLayerNet.contribution, OneLayerNet.preact_eq, disjointDualXorNet, relu] at h10
    linarith

/-- Consequently `disjointDualXorNet` also fails exact contribution equivalence. -/
theorem disjointDualXorNet_not_uniqueMinimalPerfectUpToContrib :
    ¬ disjointDualXorNet.UniqueMinimalPerfectUpToContrib relu xorGate :=
  fun h ↦ disjointDualXorNet_not_uniqueMinimalPerfectUpToScaledContrib h.upToScaledContrib

/-- A width-three ReLU network where neuron `2` is a `2×` rescaled copy of neuron `1`:
`relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - 4 relu(x₀ + x₁ - 1) - 1/2`. -/
noncomputable def rescaledDupNet : OneLayerNet 3 where
  inWeight _ _ := 1
  inBias := ![0, -1, -1]
  outWeight := ![1, -2, -4]
  outBias := -1 / 2

/-- `{0, 1}` is minimal perfect for `rescaledDupNet`. -/
theorem rescaledDupNet_minimal_01 : rescaledDupNet.MinimalPerfect relu {0, 1} xorGate := by
  refine rescaledDupNet.minimalPerfect_of_card_two relu_monotone (by decide) (Or.inl rfl) ?_
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
    rescaledDupNet, xorGate, relu, outputBit]

/-- `{0, 2}` is minimal perfect for `rescaledDupNet`. -/
theorem rescaledDupNet_minimal_02 : rescaledDupNet.MinimalPerfect relu {0, 2} xorGate := by
  refine rescaledDupNet.minimalPerfect_of_card_two relu_monotone (by decide) (Or.inl rfl) ?_
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
    rescaledDupNet, xorGate, relu, outputBit]

/-- Every minimal perfect mask of `rescaledDupNet` is `{0, 1}` or `{0, 2}`. -/
theorem rescaledDupNet_minimal_cases {M : Finset (Fin 3)}
    (h : rescaledDupNet.MinimalPerfect relu M xorGate) : M = {0, 1} ∨ M = {0, 2} := by
  obtain ⟨hp, hmin⟩ := h
  have h0 : (0 : Fin 3) ∈ M := rescaledDupNet.mem_of_unique_sign relu_monotone (Or.inl rfl) hp 0 0
    (Or.inl fun i hi ↦ by fin_cases i <;> first | rfl | norm_num [rescaledDupNet] at hi)
  have hcard : 2 ≤ M.card := by
    by_contra hlt
    exact rescaledDupNet.not_perfect_of_card_le_one relu_monotone (by omega) (Or.inl rfl) hp
  have h12 : ¬ ((1 : Fin 3) ∈ M ∧ (2 : Fin 3) ∈ M) := by
    rintro ⟨h1, h2⟩
    have huniv : M = Finset.univ := by
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    exact hmin {0, 1} (by rw [huniv]; decide) rescaledDupNet_minimal_01.1
  by_cases h1 : (1 : Fin 3) ∈ M
  · have h2 : (2 : Fin 3) ∉ M := fun h2 ↦ h12 ⟨h1, h2⟩
    left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · by_cases h2 : (2 : Fin 3) ∈ M
    · right; ext i; fin_cases i <;> simp [h0, h1, h2]
    · have hsub : M ⊆ {0} := fun i hi ↦ by fin_cases i <;> simp_all
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega

/-- **Scaled contribution equivalence forgives a `2×` rescaled copy, while logit equivalence rejects
it.** Thus `UniqueMinimalPerfectUpToEquiv` and `UniqueMinimalPerfectUpToScaledContrib` are
incomparable: neither implies the other. -/
theorem rescaledDupNet_separates_scaledContrib_and_logitEquiv :
    rescaledDupNet.UniqueMinimalPerfectUpToScaledContrib relu xorGate ∧
      ¬ rescaledDupNet.UniqueMinimalPerfectUpToEquiv relu xorGate := by
  have hsc : rescaledDupNet.ScaledContributionEquiv relu {0, 1} {0, 2} := by
    let f : ({0, 1} : Finset (Fin 3)) → ({0, 2} : Finset (Fin 3)) := fun i ↦
      if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
    let g : ({0, 2} : Finset (Fin 3)) → ({0, 1} : Finset (Fin 3)) := fun j ↦
      if j.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    refine ⟨⟨f, g, fun i ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_⟩
    · ext
      have hi : i.val = 0 ∨ i.val = 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
      rcases hi with h | h <;> simp [f, g, h]
    · ext
      have hj : j.val = 0 ∨ j.val = 2 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using j.property
      rcases hj with h | h <;> simp [f, g, h]
    · have hi : i.val = 0 ∨ i.val = 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
      rcases hi with h | h
      · refine ⟨1, one_pos, fun x ↦ ?_⟩
        simp [f, h, OneLayerNet.contribution, OneLayerNet.preact_eq, rescaledDupNet]
      · refine ⟨2, by norm_num, fun x ↦ ?_⟩
        simp [f, h, OneLayerNet.contribution, OneLayerNet.preact_eq, rescaledDupNet]; ring
  refine ⟨⟨⟨{0, 1}, rescaledDupNet_minimal_01⟩, fun M M' hM hM' ↦ ?_⟩, fun heq ↦ ?_⟩
  · rcases rescaledDupNet_minimal_cases hM with rfl | rfl <;>
      rcases rescaledDupNet_minimal_cases hM' with rfl | rfl
    · exact ⟨Equiv.refl _, fun _ ↦ ⟨1, one_pos, fun _ ↦ by simp⟩⟩
    · exact hsc
    · obtain ⟨e, he⟩ := hsc
      refine ⟨e.symm, fun j ↦ ?_⟩
      obtain ⟨c, hc, hcx⟩ := he (e.symm j)
      refine ⟨c⁻¹, inv_pos.2 hc, fun x ↦ ?_⟩
      have hx := hcx x
      simp only [Equiv.apply_symm_apply] at hx
      rw [hx, inv_mul_cancel_left₀ hc.ne']
    · exact ⟨Equiv.refl _, fun _ ↦ ⟨1, one_pos, fun _ ↦ by simp⟩⟩
  · have h11 := heq.2 {0, 1} {0, 2} rescaledDupNet_minimal_01 rescaledDupNet_minimal_02
      ![true, true]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      rescaledDupNet, relu] at h11

end BooleanCircuits
