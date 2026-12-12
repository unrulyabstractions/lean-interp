import LeanInterp.BooleanCircuits.Flip

/-!
# Edge masks keep biases: a cut neuron still adds a constant

An edge mask removes edges and keeps every bias. A hidden neuron whose input edges are all cut,
but whose output edge is kept, still outputs `σ(bᵢ)` and adds the constant `uᵢ σ(bᵢ)` to the
logit (`OneLayerNet.contribution_restrict_of_cut`). Such a neuron is never a reader in the flip
lemma, since its effective input weights are `0`. It can still be needed, because it shifts the
logit.

`biasNet` shows this. Its neurons are `relu(x₀ + x₁)` with output weight `1`,
`relu(x₀ + x₁ - 1)` with output weight `-2`, and `relu(x₀ + 1)` with output weight `-1`, and the
output bias is `1/2`. The edge mask `biasMask` keeps every edge except the input edges of the
third neuron. That neuron then adds the constant `-relu(1) = -1`, and the masked logit is
`relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - 1/2`, which computes XOR. This mask is minimal perfect: the
flip lemma forces every edge of the first two neurons, and without the third neuron's output edge
the logit on `(0, 0)` is `1/2` (`biasMask_minimalEdgePerfect`). The toy study's
`enumerate_edge_configs` never generates `biasMask`: it keeps an input edge of every kept neuron.
Our edge masks allow any set of edges.

## Main declarations

* `OneLayerNet.contribution_restrict_of_cut`: a cut neuron adds `uᵢ σ(bᵢ)`.
* `EdgeMask.Le`, `OneLayerNet.MinimalEdgePerfect`.
* `biasNet`, `biasMask`, `biasMask_minimalEdgePerfect`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- The edge mask `m'` is **contained in** `m` when every edge that `m'` keeps, `m` keeps too. -/
def EdgeMask.Le {w : ℕ} (m' m : EdgeMask w) : Prop :=
  (∀ i j, m'.keepIn i j = true → m.keepIn i j = true) ∧ m'.keepOut ⊆ m.keepOut

namespace OneLayerNet

variable {w : ℕ}

/-- An edge mask is **minimal perfect** when it is perfect and no edge mask contained in it and
different from it is perfect. -/
def MinimalEdgePerfect (σ : ℝ → ℝ) (N : OneLayerNet w) (m : EdgeMask w) (g : Gate) : Prop :=
  N.EdgePerfect σ m g ∧ ∀ m', m'.Le m → m' ≠ m → ¬ N.EdgePerfect σ m' g

/-- **A cut neuron adds a constant.** If every input edge of neuron `i` is cut, its contribution
in the restricted network is `uᵢ σ(bᵢ)` on every input, because the bias is kept. -/
theorem contribution_restrict_of_cut (σ : ℝ → ℝ) (N : OneLayerNet w)
    {keepIn : Fin w → Fin 2 → Bool} {i : Fin w} (hcut : ∀ j, keepIn i j = false) (x : Input) :
    (N.restrict keepIn).contribution σ i x = N.outWeight i * σ (N.inBias i) := by
  simp [contribution, preact, restrict, hcut]

end OneLayerNet

/-- The network `relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - relu(x₀ + 1) + 1/2`. -/
noncomputable def biasNet : OneLayerNet 3 where
  inWeight := ![![1, 1], ![1, 1], ![1, 0]]
  inBias := ![0, -1, 1]
  outWeight := ![1, -2, -1]
  outBias := 1/2

/-- The edge mask of `biasNet` that keeps every edge except the two input edges of neuron `2`. -/
def biasMask : EdgeMask 3 := ⟨fun i _ ↦ decide (i ≠ 2), Finset.univ⟩

/-- `biasMask` computes XOR: neuron `2` adds the constant `-1`. -/
theorem biasMask_edgePerfect : biasNet.EdgePerfect relu biasMask xorGate := by
  unfold OneLayerNet.EdgePerfect OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
    OneLayerNet.restrict, Fin.sum_univ_three, biasNet, biasMask, xorGate, relu, outputBit]

/-- Without the output edge of neuron `2`, the logit on `(0, 0)` is `1/2`, so the mask fails. -/
theorem biasMask_needs_neuron_two (keepIn : Fin 3 → Fin 2 → Bool) :
    ¬ biasNet.EdgePerfect relu ⟨keepIn, {0, 1}⟩ xorGate := by
  intro hp
  have h := hp ![false, false]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq,
    OneLayerNet.restrict, biasNet, xorGate, relu, outputBit] at h

/-- **`biasMask` is minimal perfect, and it keeps a neuron with no input edge.** -/
theorem biasMask_minimalEdgePerfect :
    biasNet.MinimalEdgePerfect relu biasMask xorGate ∧ 2 ∈ biasMask.keepOut ∧
      ∀ j, biasMask.keepIn 2 j = false := by
  refine ⟨⟨biasMask_edgePerfect, fun m hle hne hp ↦ hne ?_⟩, Finset.mem_univ _,
    fun j ↦ by simp [biasMask]⟩
  have hcut : ∀ j, m.keepIn 2 j = false := fun j ↦ by
    by_contra h
    have := hle.1 2 j (Bool.not_eq_false _ ▸ h)
    simp [biasMask] at this
  have hflip := biasNet.edge_flip_lemma relu_monotone (Or.inl rfl) hp
  -- Neuron `0` is the only positive reader of each input. Neuron `1` is the only negative reader
  -- whose input edges can be kept, since the input edges of neuron `2` are cut.
  have hposReader : ∀ i j, m.keepIn i j = true →
      0 < biasNet.outWeight i * biasNet.inWeight i j → i = 0 := by
    intro i j hk hw
    fin_cases i
    · rfl
    · fin_cases j <;> norm_num [biasNet] at hw
    · simp [hcut] at hk
  have hnegReader : ∀ i j, m.keepIn i j = true →
      biasNet.outWeight i * biasNet.inWeight i j < 0 → i = 1 := by
    intro i j hk hw
    fin_cases i
    · fin_cases j <;> norm_num [biasNet] at hw
    · rfl
    · simp [hcut] at hk
  have hpos : ∀ j, 0 ∈ m.keepOut ∧ m.keepIn 0 j = true := fun j ↦ by
    obtain ⟨i, hi, hk, hw⟩ := (hflip j).1
    obtain rfl := hposReader i j hk hw
    exact ⟨hi, hk⟩
  have hneg : ∀ j, 1 ∈ m.keepOut ∧ m.keepIn 1 j = true := fun j ↦ by
    obtain ⟨i, hi, hk, hw⟩ := (hflip j).2
    obtain rfl := hnegReader i j hk hw
    exact ⟨hi, hk⟩
  have h2 : 2 ∈ m.keepOut := by
    by_contra h2
    have hout : m.keepOut = {0, 1} := by
      ext k
      fin_cases k <;> simp [(hpos 0).1, (hneg 0).1, h2]
    exact biasMask_needs_neuron_two m.keepIn (by rw [← hout]; exact hp)
  ext k j
  · fin_cases k <;> simp [biasMask, (hpos j).2, (hneg j).2, hcut]
  · fin_cases k <;> simp [biasMask, (hpos 0).1, (hneg 0).1, h2]

end BooleanCircuits
