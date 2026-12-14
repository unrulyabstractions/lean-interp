import LeanInterp.BooleanCircuits.WidthThree

/-!
# Sign coherence and the single-deletion test

Checking node identifiability means checking every mask. A cheaper test deletes one neuron at a
time. We ask when this test is exact.

A neuron is **sign coherent** for `g` when its contribution vector lies in the **closed orthant**
of `g`: at least `0` where `g` is `1`, and at most `0` where `g` is `0`. Adding a coherent neuron
to a perfect mask only pushes each logit further onto its correct side. So when every neuron is
coherent, the perfect masks are upward closed (`OneLayerNet.perfect_mono`). A perfect network is
then node identifiable exactly when every single deletion breaks perfection
(`OneLayerNet.nodeIdentifiable_iff_single_deletion`).

At width three the test is exact for XOR even without coherence, because a double deletion leaves
a single neuron (`OneLayerNet.nodeIdentifiable_iff_single_deletion_of_width_three`).
From width four on, the test fails without coherence. `cancelNet` has four neurons. Two of them
compute XOR (`relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - 1/2`), and the other two are `10 relu(x₀)` and
`-10 relu(x₀)`, which cancel. Deleting any one neuron breaks perfection, but deleting the
cancelling pair does not. So `cancelNet` passes the single-deletion test and is not node
identifiable (`cancelNet_single_deletions`, `cancelNet_not_nodeIdentifiable`).

## Main declarations

* `InClosedOrthant`, `OneLayerNet.perfect_mono`: coherent neurons keep a mask perfect.
* `OneLayerNet.nodeIdentifiable_iff_single_deletion`: the single-deletion test under coherence.
* `OneLayerNet.nodeIdentifiable_iff_single_deletion_of_width_three`: exact at width three.
* `cohDupNet_hypotheses`: a coherent network where the test detects non-identifiability.
* `cancelNet`, `cancelNet_single_deletions`, `cancelNet_not_nodeIdentifiable`,
  `cancelNet_not_coherent`: the test fails without coherence.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- A vector `v`, indexed by the four inputs, lies in the **closed orthant of `g`** when it is at
least `0` where `g` is `1` and at most `0` where `g` is `0`. -/
def InClosedOrthant (g : Gate) (v : Input → ℝ) : Prop :=
  ∀ x, (g x = true → 0 ≤ v x) ∧ (g x = false → v x ≤ 0)

namespace OneLayerNet

variable {w : ℕ} {σ : ℝ → ℝ}

/-- **Coherent neurons keep a mask perfect.** If `M` is perfect for `g` and every neuron of `M'`
outside `M` is sign coherent for `g`, then the larger mask `M'` is perfect too. -/
theorem perfect_mono (N : OneLayerNet w) {M M' : Finset (Fin w)} {g : Gate}
    (hM : N.Perfect σ M g) (hsub : M ⊆ M')
    (hcoh : ∀ i ∈ M', i ∉ M → InClosedOrthant g (N.contribution σ i)) : N.Perfect σ M' g := by
  intro x
  have hsplit : N.logit σ M' x = N.logit σ M x + ∑ i ∈ M' \ M, N.contribution σ i x := by
    simp only [logit, ← Finset.sum_sdiff hsub]
    ring
  have hx := hM x
  rw [hsplit]
  cases hg : g x
  · rw [hg, outputBit_eq_false_iff] at hx
    have hextra : ∑ i ∈ M' \ M, N.contribution σ i x ≤ 0 := Finset.sum_nonpos fun i hi ↦
      ((hcoh i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2) x).2 hg
    rw [outputBit_eq_false_iff]
    linarith
  · rw [hg, outputBit_eq_true_iff] at hx
    have hextra : 0 ≤ ∑ i ∈ M' \ M, N.contribution σ i x := Finset.sum_nonneg fun i hi ↦
      ((hcoh i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2) x).1 hg
    rw [outputBit_eq_true_iff]
    linarith

/-- **The single-deletion test under sign coherence.** If every neuron is sign coherent for `g`
and the full mask is perfect, then the network is node identifiable exactly when deleting any one
neuron breaks perfection. -/
theorem nodeIdentifiable_iff_single_deletion (N : OneLayerNet w) {g : Gate}
    (hcoh : ∀ i, InClosedOrthant g (N.contribution σ i)) (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ i, ¬ N.Perfect σ (Finset.univ.erase i) g := by
  rw [N.nodeIdentifiable_iff_of_perfect_univ σ h]
  constructor
  · intro hall i hp
    have hmem : i ∈ Finset.univ.erase i := by
      rw [hall _ hp]
      exact Finset.mem_univ i
    exact Finset.notMem_erase i Finset.univ hmem
  · intro hdel M hp
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, i ∉ M := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hne (Finset.eq_univ_of_forall hall)
    refine hdel i (N.perfect_mono hp (fun k hk ↦ ?_) fun k _ _ ↦ hcoh k)
    exact Finset.mem_erase.2 ⟨fun hki ↦ hi (hki ▸ hk), Finset.mem_univ k⟩

/-- **At width three the single-deletion test is exact for XOR, with no coherence.** A double
deletion leaves one neuron, which never computes XOR or XNOR. So for a perfect network with three
hidden neurons and a monotone activation, node identifiability holds exactly when every single
deletion breaks perfection. -/
theorem nodeIdentifiable_iff_single_deletion_of_width_three (hσ : Monotone σ)
    (N : OneLayerNet 3) {g : Gate} (hg : IsXorLike g) (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ i, ¬ N.Perfect σ (Finset.univ.erase i) g := by
  rw [N.nodeIdentifiable_iff_no_proper_perfect hσ hg h]
  constructor
  · intro hno i
    exact hno _ (by simp) (by simp)
  · intro hdel M h2 h3 hp
    obtain ⟨i, hi⟩ : ∃ i, i ∉ M := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      rw [Finset.eq_univ_of_forall hall] at h3
      simp at h3
    have hsub : M ⊆ Finset.univ.erase i := fun k hk ↦
      Finset.mem_erase.2 ⟨fun hki ↦ hi (hki ▸ hk), Finset.mem_univ k⟩
    have hcard : (Finset.univ.erase i).card ≤ M.card := by simp; omega
    exact hdel i (Finset.eq_of_subset_of_card_le hsub hcard ▸ hp)

end OneLayerNet

/-! ## A coherent network where the test detects a redundant neuron -/

/-- The network `relu(x₀ - x₁) + relu(x₁ - x₀) + relu(x₁ - x₀)`, with output bias `0`. Its last
two neurons are copies. Every neuron is sign coherent for XOR. -/
noncomputable def cohDupNet : OneLayerNet 3 where
  inWeight := ![![1, -1], ![-1, 1], ![-1, 1]]
  inBias := ![0, 0, 0]
  outWeight := ![1, 1, 1]
  outBias := 0

/-- **Sanity check: the hypotheses hold.** Every neuron of `cohDupNet` is sign coherent for XOR
and its full mask is perfect. Deleting neuron `2` keeps it perfect, so the test reports that it is
not node identifiable. -/
theorem cohDupNet_hypotheses :
    (∀ i, InClosedOrthant xorGate (cohDupNet.contribution relu i)) ∧
      cohDupNet.Perfect relu Finset.univ xorGate ∧
      cohDupNet.Perfect relu (Finset.univ.erase 2) xorGate ∧
      ¬ cohDupNet.NodeIdentifiable relu xorGate := by
  have hcoh : ∀ i, InClosedOrthant xorGate (cohDupNet.contribution relu i) := by
    intro i
    unfold InClosedOrthant
    rw [Input.forall_iff]
    fin_cases i <;>
      norm_num [OneLayerNet.contribution, OneLayerNet.preact_eq, cohDupNet, xorGate, relu]
  have hfull : cohDupNet.Perfect relu Finset.univ xorGate := by
    unfold OneLayerNet.Perfect
    rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, cohDupNet, xorGate, relu, outputBit]
  have hdel : cohDupNet.Perfect relu (Finset.univ.erase 2) xorGate := by
    rw [show (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} by decide]
    unfold OneLayerNet.Perfect
    rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, cohDupNet,
      xorGate, relu, outputBit]
  exact ⟨hcoh, hfull, hdel, fun hid ↦
    ((cohDupNet.nodeIdentifiable_iff_single_deletion hcoh hfull).1 hid) 2 hdel⟩

/-- A strict-margin variant of `cohDupNet` with output bias `-1/2`: every neuron remains sign
coherent for XOR, and both the full mask and `{0, 1}` achieve margin `1/2` (`ToyStrict.lean`). -/
noncomputable def cohDupStrictNet : OneLayerNet 3 where
  inWeight := ![![1, -1], ![-1, 1], ![-1, 1]]
  inBias := ![0, 0, 0]
  outWeight := ![1, 1, 1]
  outBias := -1 / 2

/-- Every neuron of `cohDupStrictNet` is sign coherent for XOR, both `Finset.univ` and
`Finset.univ.erase 2` are perfect, and `cohDupStrictNet` is not node identifiable. -/
theorem cohDupStrictNet_hypotheses :
    (∀ i, InClosedOrthant xorGate (cohDupStrictNet.contribution relu i)) ∧
      cohDupStrictNet.Perfect relu Finset.univ xorGate ∧
      cohDupStrictNet.Perfect relu (Finset.univ.erase 2) xorGate ∧
      ¬ cohDupStrictNet.NodeIdentifiable relu xorGate := by
  have hcoh : ∀ i, InClosedOrthant xorGate (cohDupStrictNet.contribution relu i) := by
    intro i
    unfold InClosedOrthant
    rw [Input.forall_iff]
    fin_cases i <;>
      norm_num [OneLayerNet.contribution, OneLayerNet.preact_eq, cohDupStrictNet, xorGate, relu]
  have hfull : cohDupStrictNet.Perfect relu Finset.univ xorGate := by
    unfold OneLayerNet.Perfect
    rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
      Fin.sum_univ_three, cohDupStrictNet, xorGate, relu, outputBit]
  have hdel : cohDupStrictNet.Perfect relu (Finset.univ.erase 2) xorGate := by
    rw [show (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} by decide]
    unfold OneLayerNet.Perfect
    rw [Input.forall_iff]
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, cohDupStrictNet,
      xorGate, relu, outputBit]
  exact ⟨hcoh, hfull, hdel, fun hid ↦
    ((cohDupStrictNet.nodeIdentifiable_iff_single_deletion hcoh hfull).1 hid) 2 hdel⟩

/-- **Sanity check: the width-three test applies.** `signNet` and `dupNet` meet its hypotheses.
Every single deletion breaks `signNet`, and deleting neuron `2` keeps `dupNet` perfect. -/
theorem widthThree_single_deletion_examples :
    (∀ i, ¬ signNet.Perfect relu (Finset.univ.erase i) xorGate) ∧
      dupNet.Perfect relu (Finset.univ.erase 2) xorGate :=
  ⟨(signNet.nodeIdentifiable_iff_single_deletion_of_width_three relu_monotone (Or.inl rfl)
      signNet_perfect).1 signNet_nodeIdentifiable,
    by rw [show (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} by decide]; exact dupNet_perfect_01⟩

/-! ## Without coherence the test fails -/

/-- The network `relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) + 10 relu(x₀) - 10 relu(x₀) - 1/2`. Its last
two neurons cancel. -/
noncomputable def cancelNet : OneLayerNet 4 where
  inWeight := ![![1, 1], ![1, 1], ![1, 0], ![1, 0]]
  inBias := ![0, -1, 0, 0]
  outWeight := ![1, -2, 10, -10]
  outBias := -1/2

/-- `cancelNet` computes XOR. -/
theorem cancelNet_perfect : cancelNet.Perfect relu Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, Fin.sum_univ_four,
    cancelNet, xorGate, relu, outputBit]

/-- The mask `{0, 1}` of `cancelNet` computes XOR: deleting the cancelling pair keeps it
perfect. -/
theorem cancelNet_perfect_01 : cancelNet.Perfect relu {0, 1} xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, cancelNet,
    xorGate, relu, outputBit]

/-- **Every single deletion breaks `cancelNet`.** Without neuron `0` the input `(0, 1)` fails,
without neuron `1` the input `(1, 1)`, without neuron `2` the input `(1, 0)`, and without neuron
`3` the input `(1, 1)`. -/
theorem cancelNet_single_deletions (i : Fin 4) :
    ¬ cancelNet.Perfect relu (Finset.univ.erase i) xorGate := by
  intro hp
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  · have h := hp ![false, true]
    rw [show (Finset.univ.erase 0 : Finset (Fin 4)) = {1, 2, 3} by decide] at h
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, cancelNet,
      xorGate, relu, outputBit] at h
  · have h := hp ![true, true]
    rw [show (Finset.univ.erase 1 : Finset (Fin 4)) = {0, 2, 3} by decide] at h
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, cancelNet,
      xorGate, relu, outputBit] at h
  · have h := hp ![true, false]
    rw [show (Finset.univ.erase 2 : Finset (Fin 4)) = {0, 1, 3} by decide] at h
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, cancelNet,
      xorGate, relu, outputBit] at h
  · have h := hp ![true, true]
    rw [show (Finset.univ.erase 3 : Finset (Fin 4)) = {0, 1, 2} by decide] at h
    norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, cancelNet,
      xorGate, relu, outputBit] at h

/-- **`cancelNet` is not node identifiable**, although it passes the single-deletion test. -/
theorem cancelNet_not_nodeIdentifiable : ¬ cancelNet.NodeIdentifiable relu xorGate := by
  rw [cancelNet.nodeIdentifiable_iff_of_perfect_univ relu cancelNet_perfect]
  intro hall
  have h := hall _ cancelNet_perfect_01
  revert h
  decide

/-- So some neuron of `cancelNet` is not sign coherent: otherwise the single-deletion test would
be exact. -/
theorem cancelNet_not_coherent : ¬ ∀ i, InClosedOrthant xorGate (cancelNet.contribution relu i) :=
  fun hcoh ↦ cancelNet_not_nodeIdentifiable
    ((cancelNet.nodeIdentifiable_iff_single_deletion hcoh cancelNet_perfect).2
      cancelNet_single_deletions)

end BooleanCircuits
