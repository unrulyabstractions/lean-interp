import LeanInterp.BooleanCircuits.ParityChain

/-!
# Symmetric ReLU networks need `n - 1` neurons for parity

A hidden neuron is **symmetric** when it gives the same weight to every input. It then reads only
the bit count. We show that a perfect parity mask of symmetric ReLU neurons has at least `n - 1`
neurons (`CubeNet.le_card_of_perfect_relu_symmetric`). The network `reluShortNet` is symmetric and
has `n - 1` neurons for `n ≥ 4`, so among symmetric ReLU networks the least width for parity is
`n - 1` from four bits on. This is the ReLU analogue of the chain bound for sign-consistent
Heaviside neurons (`ParityChain.lean`).

**The idea.** Walk up the chain `c₀, …, cₙ` and write `f(t)` for the logit at `cₜ`. A symmetric
neuron contributes `u relu(a t + b)`. Take the **second difference** `f(t + 1) - 2 f(t) + f(t - 1)`
at the inner points `t = 1, …, n - 1`.

* Parity makes the second difference negative at odd `t` and positive at even `t`.
* The second difference of `relu(a t + b)` is `≥ 0`, because the ReLU is convex. It is nonzero only
  when `a s + b` changes sign strictly between `s = t - 1` and `s = t + 1` (`reluSecond_ne_zero`).
  An affine function changes sign once, so this happens at no two points `t < t'` with
  `t' ≥ t + 2` (`not_two_sign_changes`).

So each inner point needs a neuron with a nonzero second difference there and an output weight of
the sign the point asks for: negative at odd points, positive at even points. A neuron has a nonzero
second difference at two neighbouring points at most, and neighbouring points ask for opposite
signs. So a neuron serves at most one point, and there are `n - 1` points.

## Main declarations

* `CubeNet.IsSymmetric`, `reluSecond`, `reluSecond_nonneg`, `reluSecond_ne_zero`.
* `CubeNet.le_card_of_perfect_relu_symmetric`: the bound.
* `reluShortNet_isSymmetric`, `relu_symmetric_isLeast`: the bound is sharp from four bits on.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-- A hidden neuron is **symmetric** when all its input weights are equal. -/
def CubeNet.IsSymmetric {n w : ℕ} (N : CubeNet n w) (i : Fin w) : Prop :=
  ∃ a, ∀ j, N.inWeight i j = a

/-! ## Second differences of the ReLU -/

/-- The **second difference** `relu(z + a) - 2 relu(z) + relu(z - a)` of the ReLU around `z` with
step `a`. -/
noncomputable def reluSecond (z a : ℝ) : ℝ := relu (z + a) - 2 * relu z + relu (z - a)

/-- **Convexity.** The second difference of the ReLU is nonnegative. -/
theorem reluSecond_nonneg (z a : ℝ) : 0 ≤ reluSecond z a := by
  simp only [reluSecond, relu, max_def]
  split_ifs <;> linarith

/-- The second difference of the ReLU is nonzero only when `z - a` and `z + a` have strictly
opposite signs. Otherwise the ReLU is linear on the three points. -/
theorem reluSecond_ne_zero {z a : ℝ} (h : reluSecond z a ≠ 0) : (z - a) * (z + a) < 0 := by
  by_contra hc
  refine h ?_
  rcases mul_nonneg_iff.1 (not_lt.1 hc) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [reluSecond, relu, max_def]
    split_ifs <;> linarith
  · simp only [reluSecond, relu, max_def]
    split_ifs <;> linarith

/-- **An affine function changes sign once.** If `g(s) = b + a s` changes sign strictly between
`s` and `s + 2` and between `s'` and `s' + 2`, then `s' < s + 2`. -/
theorem not_two_sign_changes {a b : ℝ} {s s' : ℕ}
    (h : (b + a * s) * (b + a * (s + 2)) < 0) (h' : (b + a * s') * (b + a * (s' + 2)) < 0) :
    s' < s + 2 := by
  by_contra hle
  have hss : (s : ℝ) + 2 ≤ s' := by exact_mod_cast not_lt.1 hle
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · -- `g` decreases: from `g(s) > 0 > g(s + 2)` we get `g(s') < 0`, so no sign change after `s'`.
    have h1 : b + a * (s + 2) < 0 := by nlinarith
    have h2 : b + a * s' ≤ b + a * (s + 2) := by nlinarith
    nlinarith
  · simp only [zero_mul, add_zero] at h
    nlinarith [mul_self_nonneg b]
  · have h1 : 0 < b + a * (s + 2) := by nlinarith
    have h2 : b + a * (s + 2) ≤ b + a * s' := by nlinarith
    nlinarith

/-! ## The bound -/

/-- The logit of a mask of symmetric ReLU neurons at the chain input `cₜ`, `t ≤ n`. -/
theorem CubeNet.logit_chainInput_symmetric {n w : ℕ} (N : CubeNet n w) {M : Finset (Fin w)}
    {a : Fin w → ℝ} (ha : ∀ i ∈ M, ∀ j, N.inWeight i j = a i) {t : ℕ} (ht : t ≤ n) :
    N.logit relu M (chainInput n t) =
      N.outBias + ∑ i ∈ M, N.outWeight i * relu (N.inBias i + a i * t) := by
  simp only [CubeNet.logit, CubeNet.contribution]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [N.preact_of_forall_eq (ha i hi), bitCount_chainInput ht]

/-- At an inner point of the chain, a perfect parity mask of symmetric ReLU neurons has a neuron
whose second difference there is nonzero, with an output weight that is negative at odd points
and positive at even points. -/
theorem CubeNet.exists_serving_neuron {n w : ℕ} (N : CubeNet n w) {M : Finset (Fin w)}
    {a : Fin w → ℝ} (ha : ∀ i ∈ M, ∀ j, N.inWeight i j = a i)
    (h : N.Perfect relu M (parityGate n)) {s : ℕ} (hs : s + 2 ≤ n) :
    ∃ i ∈ M, reluSecond (N.inBias i + a i * (s + 1)) (a i) ≠ 0 ∧
      (s % 2 = 0 → N.outWeight i < 0) ∧ (s % 2 = 1 → 0 < N.outWeight i) := by
  -- The logit at `cₜ` and its sign.
  have hf : ∀ t ≤ n, outputBit (N.outBias + ∑ i ∈ M, N.outWeight i *
      relu (N.inBias i + a i * t)) = decide (t % 2 = 1) := by
    intro t ht
    rw [← N.logit_chainInput_symmetric ha ht, h, parityGate, bitCount_chainInput ht]
  have h₀ := hf s (by omega)
  have h₁ := hf (s + 1) (by omega)
  have h₂ := hf (s + 2) (by omega)
  -- The second difference of the logit is a sum over the mask.
  have hsum : ∀ i ∈ M, N.outWeight i * relu (N.inBias i + a i * ((s + 2 : ℕ) : ℝ)) -
      2 * (N.outWeight i * relu (N.inBias i + a i * ((s + 1 : ℕ) : ℝ))) +
      N.outWeight i * relu (N.inBias i + a i * (s : ℝ)) =
      N.outWeight i * reluSecond (N.inBias i + a i * (s + 1)) (a i) := by
    intro i _
    simp only [reluSecond]
    push_cast
    ring_nf
  rcases Nat.mod_two_eq_zero_or_one s with hs2 | hs2
  · -- At an odd point the second difference is negative, so some term is negative.
    have hodd : (s + 1) % 2 = 1 := by omega
    have heven : (s + 2) % 2 = 0 := by omega
    simp only [hodd, heven, hs2, decide_true, outputBit_eq_true_iff, zero_ne_one,
      decide_false, outputBit_eq_false_iff] at h₀ h₁ h₂
    have hneg : ∑ i ∈ M, N.outWeight i * reluSecond (N.inBias i + a i * (s + 1)) (a i) < 0 := by
      rw [← Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      linarith
    obtain ⟨i, hi, hlt⟩ : ∃ i ∈ M,
        N.outWeight i * reluSecond (N.inBias i + a i * (s + 1)) (a i) < 0 := by
      by_contra hc
      push Not at hc
      exact absurd hneg (not_lt.2 (Finset.sum_nonneg hc))
    have hsec := reluSecond_nonneg (N.inBias i + a i * (s + 1)) (a i)
    refine ⟨i, hi, fun e ↦ by simp [e] at hlt, fun _ ↦ ?_, fun e ↦ by omega⟩
    by_contra hu
    linarith [mul_nonneg (not_lt.1 hu) hsec]
  · -- At an even point the second difference is positive, so some term is positive.
    have hodd : (s + 2) % 2 = 1 := by omega
    have heven : (s + 1) % 2 = 0 := by omega
    simp only [hodd, heven, hs2, decide_true, outputBit_eq_true_iff, zero_ne_one,
      decide_false, outputBit_eq_false_iff] at h₀ h₁ h₂
    have hpos : 0 < ∑ i ∈ M, N.outWeight i * reluSecond (N.inBias i + a i * (s + 1)) (a i) := by
      rw [← Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      linarith
    obtain ⟨i, hi, hlt⟩ : ∃ i ∈ M,
        0 < N.outWeight i * reluSecond (N.inBias i + a i * (s + 1)) (a i) := by
      by_contra hc
      push Not at hc
      exact absurd hpos (not_lt.2 (Finset.sum_nonpos hc))
    have hsec := reluSecond_nonneg (N.inBias i + a i * (s + 1)) (a i)
    refine ⟨i, hi, fun e ↦ by simp [e] at hlt, fun e ↦ by omega, fun _ ↦ ?_⟩
    by_contra hu
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hu) hsec]

/-- **Symmetric ReLU networks need `n - 1` neurons.** A perfect mask for parity of `n` bits whose
kept neurons are all symmetric has at least `n - 1` neurons. Each inner point of the chain needs
its own neuron (`CubeNet.exists_serving_neuron`, `not_two_sign_changes`). -/
theorem CubeNet.le_card_of_perfect_relu_symmetric {n w : ℕ} (N : CubeNet n w)
    {M : Finset (Fin w)} (hM : ∀ i ∈ M, N.IsSymmetric i) (h : N.Perfect relu M (parityGate n)) :
    n - 1 ≤ M.card := by
  -- Pick the common weight of each kept neuron.
  have hex : ∀ i, ∃ a : ℝ, i ∈ M → ∀ j, N.inWeight i j = a := fun i ↦ by
    by_cases hi : i ∈ M
    · obtain ⟨a, ha⟩ := hM i hi
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose a ha using hex
  -- Each inner point `s + 1`, `s < n - 1`, gets a serving neuron.
  choose f hfM hf using fun s : Fin (n - 1) ↦
    N.exists_serving_neuron (fun i hi ↦ ha i hi) h (s := s) (by omega)
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin (n - 1))) := by
    intro s _ s' _ hss
    -- A neuron serves two points only if they are neighbours, and neighbours need opposite signs.
    have key : ∀ {s s' : Fin (n - 1)}, f s = f s' → (s : ℕ) < s' → False := by
      intro s s' hss hlt
      obtain ⟨h1, hs1, hs1'⟩ := hf s
      obtain ⟨h2, hs2, hs2'⟩ := hf s'
      rw [← hss] at h2 hs2 hs2'
      have e₁ := reluSecond_ne_zero h1
      have e₂ := reluSecond_ne_zero h2
      have hnear : (s' : ℕ) < s + 2 := not_two_sign_changes (a := a (f s)) (b := N.inBias (f s))
        (by convert e₁ using 2 <;> ring) (by convert e₂ using 2 <;> ring)
      have hnext : (s' : ℕ) = s + 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one s with hp | hp
      · exact absurd (hs1 hp) (not_lt.2 (hs2' (by omega)).le)
      · exact absurd (hs1' hp) (not_lt.2 (hs2 (by omega)).le)
    rcases lt_trichotomy (s : ℕ) s' with hlt | heq | hgt
    · exact (key hss hlt).elim
    · exact Fin.ext heq
    · exact (key hss.symm hgt).elim
  simpa using Finset.card_le_card_of_injOn f (fun s _ ↦ hfM s) hinj

/-- **Sanity check: the bound is sharp.** Every neuron of `reluShortNet` is symmetric, and the
network computes parity of `m + 4` bits with `m + 3` neurons. -/
theorem reluShortNet_isSymmetric (m : ℕ) (i : Fin (m + 3)) : (reluShortNet m).IsSymmetric i :=
  ⟨_, fun _ ↦ rfl⟩

/-- The widths at which some network of symmetric neurons with activation `σ` computes the gate `g`
on `n` bits with all its neurons. -/
def symmetricCubeWidths (σ : ℝ → ℝ) {n : ℕ} (g : CubeGate n) : Set ℕ :=
  {w | ∃ N : CubeNet n w, (∀ i, N.IsSymmetric i) ∧ N.Perfect σ Finset.univ g}

/-- **Among symmetric ReLU networks the least width for parity is `n - 1`**, for `n ≥ 4`. -/
theorem relu_symmetric_isLeast {n : ℕ} (hn : 4 ≤ n) :
    IsLeast (symmetricCubeWidths relu (parityGate n)) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨⟨reluShortNet m, reluShortNet_isSymmetric m, reluShortNet_perfect m⟩, ?_⟩
  rintro w ⟨N, hsym, hN⟩
  simpa using N.le_card_of_perfect_relu_symmetric (fun i _ ↦ hsym i) hN

end BooleanCircuits
