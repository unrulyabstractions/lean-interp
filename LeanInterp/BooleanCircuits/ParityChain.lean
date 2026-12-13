import LeanInterp.BooleanCircuits.ParityWidth

/-!
# A chain argument: `n` Heaviside neurons when every neuron reads with one sign

Walk up the **chain** `c₀, c₁, …, cₙ` of inputs, where `cₜ` has its first `t` bits on and the others
off. So `c₀` is all zeros, `cₙ` is all ones, and each step turns on one more bit. Parity flips at
every step. So every step changes the output bit, and some kept neuron must change its hidden bit at
that step.

Call a hidden neuron **sign consistent** when its input weights are all `≥ 0` or all `≤ 0`. Its
pre-activation is then monotone along the chain, so a Heaviside neuron changes its bit at most once.
Here `H(z)` is the Heaviside step: `1` for `z > 0` and `0` otherwise. A perfect mask for parity of
`n` bits therefore keeps at least `n` such neurons (`CubeNet.le_card_of_perfect_heaviside`). With
the staircase `stairNet`, whose weights are all `1`, this bound is sharp. So among sign-consistent
Heaviside networks the least width for parity is `n`, and every perfect sign-consistent network of
width `n` is node identifiable (`CubeNet.nodeIdentifiable_of_signConsistent`).

Without sign consistency, a neuron may change its bit several times along a chain, and the argument
breaks down. Whether `n` Heaviside neurons are still necessary is the open statement
`HeavisideParityWidth`. For `n ≤ 4` it is known (Fung and Li, "Minimal feedforward parity networks
using threshold gates", Neural Computation, 2001). We prove it in Lean for `n ≤ 3`
(`ParityThree.lean`, `ParityLower.lean`). For the ReLU the question is `ReluParityWidth`.

## Main declarations

* `chainInput`, `CubeNet.SignConsistent`.
* `CubeNet.le_card_of_perfect_heaviside`: the chain bound.
* `CubeNet.nodeIdentifiable_of_signConsistent`: identifiability at width `n`.
* `HeavisideParityWidth`, `ReluParityWidth`: open.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## The chain -/

/-- The input `cₜ` of the **chain**: the first `t` bits are on and the others are off. -/
def chainInput (n t : ℕ) : CubeInput n := fun j ↦ decide ((j : ℕ) < t)

/-- The chain input `cₜ` has `t` bits on, for `t ≤ n`. -/
theorem bitCount_chainInput {n t : ℕ} (ht : t ≤ n) : bitCount (chainInput n t) = t := by
  have h := sum_fin_ite_lt (n := n) ht (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hcast : (bitCount (chainInput n t) : ℝ) = t := by
    rw [← h, bitCount, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < t <;> simp [chainInput, hj]
  exact_mod_cast hcast

/-- Parity changes between `cₜ` and `cₜ₊₁`, for `t < n`. -/
theorem parityGate_chainInput_succ {n t : ℕ} (ht : t < n) :
    parityGate n (chainInput n t) ≠ parityGate n (chainInput n (t + 1)) := by
  rw [parityGate, parityGate, bitCount_chainInput ht.le, bitCount_chainInput ht]
  simp only [ne_eq, decide_eq_decide]
  omega

namespace CubeNet

variable {n w : ℕ}

/-- A hidden neuron is **sign consistent** when its input weights are all `≥ 0` or all `≤ 0`.
Symmetric neurons, such as those of `stairNet`, are sign consistent. -/
def SignConsistent (N : CubeNet n w) (i : Fin w) : Prop :=
  (∀ j, 0 ≤ N.inWeight i j) ∨ ∀ j, N.inWeight i j ≤ 0

/-- Along the chain, the pre-activation of a sign-consistent neuron is monotone or antitone. -/
theorem SignConsistent.monotone_or_antitone {N : CubeNet n w} {i : Fin w}
    (h : N.SignConsistent i) :
    Monotone (fun t ↦ N.preact i (chainInput n t)) ∨
      Antitone (fun t ↦ N.preact i (chainInput n t)) := by
  have hbit : ∀ (j : Fin n) {t t' : ℕ}, t ≤ t' →
      bitValue (chainInput n t j) ≤ bitValue (chainInput n t' j) := by
    intro j t t' htt'
    by_cases h1 : (j : ℕ) < t
    · simp [chainInput, h1, show (j : ℕ) < t' by omega]
    · by_cases h2 : (j : ℕ) < t' <;> simp [chainInput, h1, h2]
  rcases h with h | h
  · refine Or.inl fun t t' htt' ↦ add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (hbit j htt') (h j)
  · refine Or.inr fun t t' htt' ↦ add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    exact mul_le_mul_of_nonpos_left (hbit j htt') (h j)

end CubeNet

/-! ## A Heaviside neuron changes at most once along a monotone path -/

/-- The Heaviside step takes only the values `0` and `1`. -/
theorem heaviside_eq_zero_or_one (z : ℝ) : heaviside z = 0 ∨ heaviside z = 1 := by
  unfold heaviside
  split_ifs <;> simp

/-- **A monotone `0/1` sequence changes value at most once.** If `f` is monotone with values in
`{0, 1}` and changes value at steps `t < t'`, we get a contradiction: after the first change `f` is
`1`, and it stays `1`. -/
theorem not_two_changes_of_monotone {f : ℕ → ℝ} (hf : Monotone f) (h01 : ∀ s, f s = 0 ∨ f s = 1)
    {t t' : ℕ} (hlt : t < t') (h : f t ≠ f (t + 1)) (h' : f t' ≠ f (t' + 1)) : False := by
  have h1 : f t < f (t + 1) := lt_of_le_of_ne (hf (Nat.le_succ t)) h
  -- So `f (t + 1) = 1`, and then `f t' = f (t' + 1) = 1`.
  have hone : f (t + 1) = 1 := by rcases h01 (t + 1) with e | e <;> rcases h01 t with e' | e' <;>
    linarith
  have h2 : 1 ≤ f t' := hone ▸ hf hlt
  have h3 : 1 ≤ f (t' + 1) := h2.trans (hf (Nat.le_succ t'))
  have hle : ∀ s, f s ≤ 1 := fun s ↦ by rcases h01 s with e | e <;> linarith
  exact h' (by linarith [hle t', hle (t' + 1)])

/-- If `p` is monotone or antitone, then `t ↦ H(p t)` changes value at most once: two steps where
it changes are the same step. In the antitone case we apply the monotone case to `1 - H(p t)`. -/
theorem heaviside_changes_once {p : ℕ → ℝ} (hp : Monotone p ∨ Antitone p) {t t' : ℕ}
    (h : heaviside (p t) ≠ heaviside (p (t + 1)))
    (h' : heaviside (p t') ≠ heaviside (p (t' + 1))) : t = t' := by
  -- The two changes play symmetric roles, so we may take `t ≤ t'`, and then rule out `t < t'`.
  wlog hle : t ≤ t' generalizing t t'
  · exact (this h' h (le_of_not_ge hle)).symm
  refine le_antisymm hle (not_lt.1 fun hlt ↦ ?_)
  rcases hp with hp | hp
  · exact not_two_changes_of_monotone (heaviside_monotone.comp hp)
      (fun s ↦ heaviside_eq_zero_or_one (p s)) hlt h h'
  · refine not_two_changes_of_monotone (f := fun s ↦ 1 - heaviside (p s))
      (fun a b hab ↦ sub_le_sub_left (heaviside_monotone.comp_antitone hp hab) 1)
      (fun s ↦ ?_) hlt (fun e ↦ h (by linarith)) (fun e ↦ h' (by linarith))
    rcases heaviside_eq_zero_or_one (p s) with e | e <;> simp [e]

/-! ## The chain bound -/

namespace CubeNet

variable {n w : ℕ} (N : CubeNet n w)

/-- At every step of the chain, a perfect parity mask has a kept neuron whose Heaviside bit
changes. Otherwise the two logits would be equal, and so would the output bits. -/
theorem exists_change_of_perfect {M : Finset (Fin w)}
    (h : N.Perfect heaviside M (parityGate n)) {t : ℕ} (ht : t < n) :
    ∃ i ∈ M, heaviside (N.preact i (chainInput n t)) ≠
      heaviside (N.preact i (chainInput n (t + 1))) := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hlog : N.logit heaviside M (chainInput n t) =
      N.logit heaviside M (chainInput n (t + 1)) := by
    simp only [logit, contribution]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hne i hi]
  exact parityGate_chainInput_succ ht (by rw [← h, hlog, h])

/-- **The chain bound.** For the Heaviside step, a perfect mask for parity of `n` bits whose kept
neurons are all sign consistent has at least `n` neurons. Each of the `n` steps of the chain needs
a kept neuron that changes there, and a sign-consistent neuron changes at most once. -/
theorem le_card_of_perfect_heaviside {M : Finset (Fin w)} (hM : ∀ i ∈ M, N.SignConsistent i)
    (h : N.Perfect heaviside M (parityGate n)) : n ≤ M.card := by
  choose f hfM hf using fun t : Fin n ↦ N.exists_change_of_perfect h t.isLt
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin n)) := by
    intro t _ t' _ htt'
    have hc := (hM _ (hfM t)).monotone_or_antitone
    have h' := hf t'
    rw [← htt'] at h'
    exact Fin.ext (heaviside_changes_once hc (hf t) h')
  simpa using Finset.card_le_card_of_injOn f (fun t _ ↦ hfM t) hinj

/-- **Sign-consistent Heaviside networks of width `n` are node identifiable.** If every neuron of a
width-`n` Heaviside network is sign consistent and the full mask computes parity of `n` bits, then
the full mask is the only perfect mask and the only minimal perfect mask. -/
theorem nodeIdentifiable_of_signConsistent (N : CubeNet n n) (hN : ∀ i, N.SignConsistent i)
    (h : N.Perfect heaviside Finset.univ (parityGate n)) :
    N.NodeIdentifiable heaviside (parityGate n) ∧
      N.UniqueMinimalPerfect heaviside (parityGate n) :=
  N.nodeIdentifiable_of_le_card heaviside
    (fun _ hM ↦ N.le_card_of_perfect_heaviside (fun i _ ↦ hN i) hM) h

end CubeNet

/-- Every neuron of the staircase is sign consistent: all its input weights are `1`. -/
theorem stairNet_signConsistent (n : ℕ) (i : Fin n) : (stairNet n).SignConsistent i :=
  Or.inl fun _ ↦ zero_le_one

/-- **Sanity check: the hypotheses hold.** The staircase on `n` bits is sign consistent, computes
parity, and so is node identifiable. For `n = 3` it is
`H(|x| - 1/2) - H(|x| - 3/2) + H(|x| - 5/2) - 1/2`
with `|x| = x₀ + x₁ + x₂`. -/
theorem stairNet_nodeIdentifiable (n : ℕ) :
    (stairNet n).NodeIdentifiable heaviside (parityGate n) :=
  ((stairNet n).nodeIdentifiable_of_signConsistent (stairNet_signConsistent n)
    (stairNet_perfect n)).1

/-! ## Open: the least width without sign consistency -/

/-- **Open.** The statement that, with the Heaviside step and no restriction on the weights, the
least width of a network computing parity of `n` bits is `n`. The staircase gives the upper bound
(`stairNet_perfect`). The lower bound holds for sign-consistent networks
(`CubeNet.le_card_of_perfect_heaviside`), in general for `n ≤ 3` in Lean (`parity_isLeast_zero`,
`heaviside_parity_isLeast_one`, `parityGate_two_isLeast`, `heaviside_parity_isLeast_three`), and
in general for `n ≤ 4` in the literature (Fung and Li, "Minimal feedforward parity networks using
threshold gates", Neural Computation, 2001). For `n = 5` it follows from a computer proof that
four hyperplanes never slice all edges of the 5-cube (Sohler and Ziegler, "Computing cut numbers",
CCCG 2000). `heavisideParityWidth_iff` reduces the statement to `n ≥ 4`. -/
def HeavisideParityWidth : Prop :=
  ∀ n, IsLeast (cubeWidths heaviside (parityGate n)) n

/-- **Open conjecture.** The statement that the least width of a ReLU network computing parity of
`n` bits is `n` for `n ≤ 3` and `n - 1` for `n ≥ 4`. We prove in Lean the upper bounds
(`reluStairNet_perfect`, `reluShortNet_perfect`) and every case `n ≤ 4`: `parity_isLeast_zero`,
`relu_parity_isLeast_one`, `parityGate_two_isLeast`, `relu_parity_isLeast_three` and
`relu_parity_isLeast_four`. We also prove the lower bound `3` for `n ≥ 3`
(`three_mem_lowerBounds_relu`) and the bound `n - 1` for symmetric networks
(`CubeNet.le_card_of_perfect_relu_symmetric`).
`reluParityWidth_iff` reduces the statement to `n ≥ 5`. For general weights we know no lower bound
that grows with `n`. -/
def ReluParityWidth : Prop :=
  ∀ n, IsLeast (cubeWidths relu (parityGate n)) (if n ≤ 3 then n else n - 1)

end BooleanCircuits
