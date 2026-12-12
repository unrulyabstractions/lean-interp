import LeanInterp.BooleanCircuits.MinimalWidth

/-!
# The flip lemma: XOR needs neurons that push each input both ways

The **effective sign** of hidden neuron `i` on input `j` is the sign of `uᵢ aᵢⱼ`, the product of
the neuron's output weight and its weight from input `j`. For a monotone activation it gives the
direction in which the neuron moves the logit when bit `j` turns on. A neuron **reads** input `j`
when its weight from `j` is not `0`. We write `Function.update x j true` for the input `x` with bit
`j` set to `1`.

Turning bit `j` from `0` to `1` changes the logit by `∑ᵢ uᵢ (σ(pᵢ + aᵢⱼ) - σ(pᵢ))`, where `pᵢ` is
the old pre-activation. Each term is at least `0` when `uᵢ aᵢⱼ > 0` and at most `0` when
`uᵢ aᵢⱼ < 0`. So if the logit goes up, some kept neuron has `uᵢ aᵢⱼ > 0`. If it goes down, some
kept neuron has `uᵢ aᵢⱼ < 0` (`exists_pos_of_logit_lt`, `exists_neg_of_logit_gt`). XOR flips its
output whenever either bit flips. A perfect mask for XOR sees both directions:
`L(1,0) > L(0,0)` and `L(1,1) < L(0,1)`, and the same along the other input.

**The flip lemma** (`OneLayerNet.flip_lemma`). In a perfect mask for XOR or XNOR, for each input
`j`, some kept neuron has `uᵢ aᵢⱼ > 0` and another has `uᵢ aᵢⱼ < 0`.

Edge masks remove single connections. Removing the edge from input `j` to neuron `i` sets `aᵢⱼ`
to `0` and keeps the bias, as the toy study's `separate_subcircuit` does. Removing the edge from
neuron `i` to the output drops its contribution. The flip lemma then says which edges a perfect
edge mask must keep (`OneLayerNet.edge_flip_lemma`). In a two-neuron network both neurons must read
both inputs and reach the output. So every perfect edge mask for XOR or XNOR of a two-neuron
network is the full one (`OneLayerNet.edgePerfect_eq_full_of_width_two`). Its two neurons have
opposite effective signs on each input (`OneLayerNet.opposite_signs_of_width_two`). The same neuron
need not have a positive effective sign on both inputs: `zeroLogitNet` has a neuron that is
positive on one input and negative on the other.

## Main declarations

* `OneLayerNet.exists_pos_of_logit_lt`, `OneLayerNet.exists_neg_of_logit_gt`: a rising logit needs
  a neuron with positive effective sign, a falling one a neuron with negative effective sign.
* `OneLayerNet.exists_pos_of_rise`, `OneLayerNet.exists_neg_of_fall`: if `g` turns on (off) when
  bit `j` turns on, a perfect mask keeps a neuron with positive (negative) effective sign on `j`.
* `OneLayerNet.flip_lemma`: the flip lemma for node masks.
* `EdgeMask`, `OneLayerNet.EdgePerfect`, `OneLayerNet.edge_flip_lemma`: edge masks.
* `OneLayerNet.edgePerfect_eq_full_of_width_two`, `OneLayerNet.opposite_signs_of_width_two`.
-/

namespace BooleanCircuits

open Identifiability (relu)

namespace OneLayerNet

variable {w : ℕ}

/-! ## A rising logit needs a neuron with positive effective sign -/

/-- The network with its output weights and output bias negated. Its logit is the negated
logit. -/
def negOut (N : OneLayerNet w) : OneLayerNet w :=
  { N with outWeight := fun i ↦ -N.outWeight i, outBias := -N.outBias }

/-- Negating the output negates every masked logit. -/
theorem logit_negOut (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w)) (x : Input) :
    N.negOut.logit σ M x = -N.logit σ M x := by
  have hpre : N.negOut.preact = N.preact := rfl
  unfold logit contribution
  rw [hpre]
  simp only [negOut, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Turning bit `j` on adds `aᵢⱼ` to the pre-activation of neuron `i`. -/
theorem preact_update_true (N : OneLayerNet w) (i : Fin w) {x : Input} {j : Fin 2}
    (hx : x j = false) : N.preact i (Function.update x j true) = N.preact i x + N.inWeight i j := by
  simp only [preact, Fin.sum_univ_two]
  -- Check `j = 0` and `j = 1`.
  revert j
  rw [Fin.forall_fin_two]
  constructor <;> intro hx <;> simp [hx] <;> ring

/-- For a monotone `σ`, if `u a ≤ 0` then `u (σ(p + a) - σ(p)) ≤ 0`. -/
theorem mul_sub_nonpos_of_mul_nonpos {σ : ℝ → ℝ} (hσ : Monotone σ) {u a p : ℝ} (h : u * a ≤ 0) :
    u * (σ (p + a) - σ p) ≤ 0 := by
  -- Split on the sign of `u`.
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have ha : 0 ≤ a := by
      by_contra ha
      nlinarith [mul_pos_of_neg_of_neg hu (not_le.1 ha)]
    have hσa : σ p ≤ σ (p + a) := hσ (by linarith)
    nlinarith
  · simp
  · have ha : a ≤ 0 := by
      by_contra ha
      nlinarith [mul_pos hu (not_le.1 ha)]
    have hσa : σ (p + a) ≤ σ p := hσ (by linarith)
    nlinarith

/-- **A rising logit needs a neuron with positive effective sign.** If turning bit `j` on raises
the masked logit, then some kept neuron has `uᵢ aᵢⱼ > 0`. -/
theorem exists_pos_of_logit_lt {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet w)
    (M : Finset (Fin w)) {x : Input} {j : Fin 2} (hx : x j = false)
    (h : N.logit σ M x < N.logit σ M (Function.update x j true)) :
    ∃ i ∈ M, 0 < N.outWeight i * N.inWeight i j := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  have hdiff : N.logit σ M (Function.update x j true) - N.logit σ M x =
      ∑ i ∈ M, N.outWeight i * (σ (N.preact i x + N.inWeight i j) - σ (N.preact i x)) := by
    simp only [logit, contribution, N.preact_update_true _ hx, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, mul_sub]
  have hle : N.logit σ M (Function.update x j true) - N.logit σ M x ≤ 0 := by
    rw [hdiff]
    exact Finset.sum_nonpos fun i hi ↦ mul_sub_nonpos_of_mul_nonpos hσ (hne i hi)
  linarith

/-- A falling logit needs a negatively signed reader. We apply `exists_pos_of_logit_lt` to the
network with negated output. -/
theorem exists_neg_of_logit_gt {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet w)
    (M : Finset (Fin w)) {x : Input} {j : Fin 2} (hx : x j = false)
    (h : N.logit σ M (Function.update x j true) < N.logit σ M x) :
    ∃ i ∈ M, N.outWeight i * N.inWeight i j < 0 := by
  obtain ⟨i, hi, hpos⟩ := N.negOut.exists_pos_of_logit_lt hσ M hx
    (by rw [logit_negOut, logit_negOut]; linarith)
  exact ⟨i, hi, by simpa [negOut] using hpos⟩

/-- **A gate that rises in bit `j` needs a positively signed reader of `j`.** If a perfect mask
for `g` sees `g` go from `0` to `1` when bit `j` turns on, then some kept neuron has
`uᵢ aᵢⱼ > 0`. -/
theorem exists_pos_of_rise {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet w)
    {M : Finset (Fin w)} {g : Gate} (hp : N.Perfect σ M g) {x x' : Input} {j : Fin 2}
    (hx : x j = false) (hx' : Function.update x j true = x') (hg : g x = false)
    (hg' : g x' = true) : ∃ i ∈ M, 0 < N.outWeight i * N.inWeight i j := by
  have h0 := hp x
  have h1 := hp x'
  rw [hg, outputBit_eq_false_iff] at h0
  rw [hg', outputBit_eq_true_iff] at h1
  exact N.exists_pos_of_logit_lt hσ M hx (by rw [hx']; linarith)

/-- A gate that falls in bit `j` needs a negatively signed reader of `j`. -/
theorem exists_neg_of_fall {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet w)
    {M : Finset (Fin w)} {g : Gate} (hp : N.Perfect σ M g) {x x' : Input} {j : Fin 2}
    (hx : x j = false) (hx' : Function.update x j true = x') (hg : g x = true)
    (hg' : g x' = false) : ∃ i ∈ M, N.outWeight i * N.inWeight i j < 0 := by
  have h0 := hp x
  have h1 := hp x'
  rw [hg, outputBit_eq_true_iff] at h0
  rw [hg', outputBit_eq_false_iff] at h1
  exact N.exists_neg_of_logit_gt hσ M hx (by rw [hx']; linarith)

/-! ## The flip lemma -/

/-- **The flip lemma.** For a monotone activation, a perfect node mask for XOR or XNOR keeps, for
each input `j`, a neuron with `uᵢ aᵢⱼ > 0` and a neuron with `uᵢ aᵢⱼ < 0`. -/
theorem flip_lemma {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet w) {M : Finset (Fin w)}
    {g : Gate} (hg : IsXorLike g) (hp : N.Perfect σ M g) (j : Fin 2) :
    (∃ i ∈ M, 0 < N.outWeight i * N.inWeight i j) ∧
      (∃ i ∈ M, N.outWeight i * N.inWeight i j < 0) := by
  -- XOR, input 0: rises 00 → 10, falls 01 → 11. Input 1: rises 00 → 01, falls 10 → 11.
  -- XNOR, input 0: rises 01 → 11, falls 00 → 10. Input 1: rises 10 → 11, falls 00 → 01.
  revert j
  rw [Fin.forall_fin_two]
  rcases hg with rfl | rfl
  · exact ⟨⟨N.exists_pos_of_rise hσ hp (x := ![false, false]) (x' := ![true, false]) rfl
          (by decide) rfl rfl,
        N.exists_neg_of_fall hσ hp (x := ![false, true]) (x' := ![true, true]) rfl
          (by decide) rfl rfl⟩,
      ⟨N.exists_pos_of_rise hσ hp (x := ![false, false]) (x' := ![false, true]) rfl
          (by decide) rfl rfl,
        N.exists_neg_of_fall hσ hp (x := ![true, false]) (x' := ![true, true]) rfl
          (by decide) rfl rfl⟩⟩
  · exact ⟨⟨N.exists_pos_of_rise hσ hp (x := ![false, true]) (x' := ![true, true]) rfl
          (by decide) rfl rfl,
        N.exists_neg_of_fall hσ hp (x := ![false, false]) (x' := ![true, false]) rfl
          (by decide) rfl rfl⟩,
      ⟨N.exists_pos_of_rise hσ hp (x := ![true, false]) (x' := ![true, true]) rfl
          (by decide) rfl rfl,
        N.exists_neg_of_fall hσ hp (x := ![false, false]) (x' := ![false, true]) rfl
          (by decide) rfl rfl⟩⟩

end OneLayerNet

/-! ## Edge masks -/

/-- An **edge mask** of a network with one hidden layer. It keeps the edge from input `j` to
neuron `i` when `keepIn i j` is `true`, and the edge from neuron `i` to the output when `i` is in
`keepOut`. Biases are always kept. -/
@[ext] structure EdgeMask (w : ℕ) where
  /-- `keepIn i j` says whether the edge from input `j` to hidden neuron `i` is kept. -/
  keepIn : Fin w → Fin 2 → Bool
  /-- The hidden neurons whose edge to the output is kept. -/
  keepOut : Finset (Fin w)

/-- The edge mask that keeps every edge. -/
def EdgeMask.full (w : ℕ) : EdgeMask w := ⟨fun _ _ ↦ true, Finset.univ⟩

/-- The edge mask of a node mask: keep the output edges of the neurons in `M` and every input
edge. Input edges into a removed neuron do not matter, since nothing reads that neuron. -/
def EdgeMask.ofNodes {w : ℕ} (M : Finset (Fin w)) : EdgeMask w := ⟨fun _ _ ↦ true, M⟩

namespace OneLayerNet

variable {w : ℕ}

/-- The network with the input edges outside `keepIn` set to weight `0`, as the toy study's
`separate_subcircuit` multiplies the weights by the mask. -/
def restrict (N : OneLayerNet w) (keepIn : Fin w → Fin 2 → Bool) : OneLayerNet w :=
  { N with inWeight := fun i j ↦ if keepIn i j then N.inWeight i j else 0 }

/-- An edge mask is **perfect** for `g` when the restricted network, with only the neurons whose
output edge is kept, computes `g`. -/
def EdgePerfect (σ : ℝ → ℝ) (N : OneLayerNet w) (m : EdgeMask w) (g : Gate) : Prop :=
  (N.restrict m.keepIn).Perfect σ m.keepOut g

/-- Keeping every input edge changes nothing. -/
@[simp] theorem restrict_true (N : OneLayerNet w) : N.restrict (fun _ _ ↦ true) = N := by
  cases N
  simp [restrict]

/-- The edge mask of a node mask is perfect exactly when the node mask is. -/
theorem edgePerfect_ofNodes (σ : ℝ → ℝ) (N : OneLayerNet w) (M : Finset (Fin w)) (g : Gate) :
    N.EdgePerfect σ (EdgeMask.ofNodes M) g ↔ N.Perfect σ M g := by
  simp [EdgePerfect, EdgeMask.ofNodes]

/-- **The flip lemma for edge masks.** For a monotone activation, a perfect edge mask for XOR or
XNOR keeps, for each input `j`, a neuron that reaches the output, reads `j` through a kept edge and
has `uᵢ aᵢⱼ > 0`, and another such neuron with `uᵢ aᵢⱼ < 0`. -/
theorem edge_flip_lemma {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet w) {m : EdgeMask w}
    {g : Gate} (hg : IsXorLike g) (hp : N.EdgePerfect σ m g) (j : Fin 2) :
    (∃ i ∈ m.keepOut, m.keepIn i j = true ∧ 0 < N.outWeight i * N.inWeight i j) ∧
      (∃ i ∈ m.keepOut, m.keepIn i j = true ∧ N.outWeight i * N.inWeight i j < 0) := by
  obtain ⟨⟨i, hi, hpos⟩, ⟨i', hi', hneg⟩⟩ := (N.restrict m.keepIn).flip_lemma hσ hg hp j
  simp only [restrict] at hpos hneg
  refine ⟨⟨i, hi, ?_⟩, ⟨i', hi', ?_⟩⟩
  · by_cases hk : m.keepIn i j
    · simpa [hk] using hpos
    · simp [hk] at hpos
  · by_cases hk : m.keepIn i' j
    · simpa [hk] using hneg
    · simp [hk] at hneg

/-- Two distinct elements of `Fin 2` cover it. -/
private theorem fin_two_eq_or_eq {i i' : Fin 2} (h : i ≠ i') (k : Fin 2) : k = i ∨ k = i' := by
  fin_cases i <;> fin_cases i' <;> fin_cases k <;> simp_all

/-- **In a two-neuron network, every perfect edge mask for XOR or XNOR is the full mask.** For a
monotone activation, both neurons must reach the output and read both inputs. -/
theorem edgePerfect_eq_full_of_width_two {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet 2)
    {m : EdgeMask 2} {g : Gate} (hg : IsXorLike g) (hp : N.EdgePerfect σ m g) :
    m = EdgeMask.full 2 := by
  have hcover : ∀ j k, k ∈ m.keepOut ∧ m.keepIn k j = true := by
    intro j k
    obtain ⟨⟨i, hi, hki, hpos⟩, ⟨i', hi', hki', hneg⟩⟩ := N.edge_flip_lemma hσ hg hp j
    -- The two neurons have opposite signs, so they are distinct, so they are both neurons.
    have hne : i ≠ i' := by
      rintro rfl
      linarith
    rcases fin_two_eq_or_eq hne k with rfl | rfl
    exacts [⟨hi, hki⟩, ⟨hi', hki'⟩]
  -- Any input works to show that neuron `k` reaches the output; we use input `0`.
  ext k j
  · simp [EdgeMask.full, (hcover j k).2]
  · simp [EdgeMask.full, (hcover 0 k).1]

/-- **In a two-neuron XOR or XNOR network the neurons have opposite effective signs on each
input.** For a monotone activation and each input `j`, `(u₀ a₀ⱼ) (u₁ a₁ⱼ) < 0`. -/
theorem opposite_signs_of_width_two {σ : ℝ → ℝ} (hσ : Monotone σ) (N : OneLayerNet 2)
    {g : Gate} (hg : IsXorLike g) (hp : N.Perfect σ Finset.univ g) (j : Fin 2) :
    (N.outWeight 0 * N.inWeight 0 j) * (N.outWeight 1 * N.inWeight 1 j) < 0 := by
  obtain ⟨⟨i, -, hpos⟩, ⟨i', -, hneg⟩⟩ := N.flip_lemma hσ hg hp j
  -- `i = i'` is impossible, since one neuron cannot be both positive and negative.
  fin_cases i <;> fin_cases i'
  · simp at hpos hneg
    linarith
  · exact mul_neg_of_pos_of_neg hpos hneg
  · exact mul_neg_of_neg_of_pos hneg hpos
  · simp at hpos hneg
    linarith

end OneLayerNet

/-- **Sanity check: the hypotheses hold.** `xorReluNet`, the network
`relu(x₀ + x₁) - 2 relu(x₀ + x₁ - 1) - 1/2`, has two neurons and the monotone ReLU, and its full
edge mask computes XOR. So `edgePerfect_eq_full_of_width_two` has a non-vacuous instance. -/
theorem xorReluNet_edgePerfect_full :
    xorReluNet.EdgePerfect relu (EdgeMask.full 2) xorGate := by
  simpa [OneLayerNet.EdgePerfect, EdgeMask.full] using xorReluNet_perfect

/-- The same neuron need not have the same effective sign on both inputs. Neuron `0` of
`zeroLogitNet`, the perfect XOR network `relu(x₀ - x₁) + relu(x₁ - x₀)`, is positive on input `0`
and negative on input `1`. -/
theorem zeroLogitNet_mixed_signs :
    0 < zeroLogitNet.outWeight 0 * zeroLogitNet.inWeight 0 0 ∧
      zeroLogitNet.outWeight 0 * zeroLogitNet.inWeight 0 1 < 0 := by
  norm_num [zeroLogitNet]

end BooleanCircuits
