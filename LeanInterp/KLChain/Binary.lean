import LeanInterp.KLChain.Pinsker

/-!
# What one message can do to one binary decision

An influencer posts one message `m`. A worker reads the post with probability `ρ`. If it reads,
it cheats with probability `b(m)`; if it does not, it cheats with probability `b₀`, whatever was
posted. The influencer chooses the law `μ` of its message; a harmless **placebo** posts with law
`ν`. Two facts bound the influencer's leverage.

* **One message moves the cheat probability by at most `ρ √(D(μ ‖ ν) / 2)`**
  (`readingCheatProb_sub_le`). Only the reading branch depends on the message, and on it the
  gap in means is at most `√(D / 2)` by Pinsker's inequality.
* **For a binary decision the binary divergence is the exact price.** Moving the probability of a
  yes/no outcome from `p` to `p'` costs at least `kl(p' ‖ p)`, the KL divergence between two coins
  (`binaryKL_le_klDiv`, data processing). When the outcome is a yes/no function of what the
  influencer controls, the cost `kl(p' ‖ p)` is attained by reweighting the yes outcomes and the
  no outcomes (`exists_klDiv_eq_binaryKL`). So it is the least cost (`binaryKL_isLeast`).

## Main declarations

* `KLChain.readingCheatProb`, `KLChain.readingCheatProb_sub_le`: the one-message bound.
* `KLChain.binaryKL`, `KLChain.binaryKL_eq`: the divergence `kl(p' ‖ p)` between two coins.
* `KLChain.binaryKL_le_klDiv`, `KLChain.exists_klDiv_eq_binaryKL`, `KLChain.binaryKL_isLeast`.
-/

namespace LeanInterp.KLChain

open Finset Real LeanInterp

variable {M : Type*} [Fintype M]

/-! ### One message, read with probability `ρ` -/

/-- **The cheat probability of a worker that reads the post with probability `ρ`.** With
probability `1 - ρ` it does not read and cheats with probability `b₀`. With probability `ρ` it
reads a message `m` drawn from `μ` and cheats with probability `b(m)`. -/
def readingCheatProb (ρ b₀ : ℝ) (μ b : M → ℝ) : ℝ :=
  (1 - ρ) * b₀ + ρ * ∑ m, μ m * b m

/-- **One message moves a reading worker by at most `ρ √(D(μ ‖ ν) / 2)`.** Compare an influencer
whose message has law `μ` with a placebo whose message has law `ν`, where `μ ≪ ν`. For any
`ρ ≥ 0` and any response `b` with values in `[0, 1]`, the worker's cheat probability changes by at
most `ρ √(D(μ ‖ ν) / 2)`. -/
theorem readingCheatProb_sub_le {μ ν : M → ℝ} (hμ : IsProbabilityVector μ)
    (hν : IsProbabilityVector ν) (hμν : AbsCont μ ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (b₀ : ℝ) {b : M → ℝ}
    (hb0 : ∀ m, 0 ≤ b m) (hb1 : ∀ m, b m ≤ 1) :
    |readingCheatProb ρ b₀ μ b - readingCheatProb ρ b₀ ν b| ≤ ρ * √(klDiv μ ν / 2) := by
  have gap : readingCheatProb ρ b₀ μ b - readingCheatProb ρ b₀ ν b =
      ρ * (∑ m, μ m * b m - ∑ m, ν m * b m) := by
    unfold readingCheatProb
    ring
  rw [gap, abs_mul, abs_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left (abs_expect_sub_le_sqrt_of_absCont hν hμ hμν hb0 hb1) hρ

/-! ### The exact price of moving a binary decision -/

/-- **The KL divergence between two coins**, `kl(p' ‖ p)`: the coin with bias `p'` against the
coin with bias `p`. -/
noncomputable def binaryKL (p' p : ℝ) : ℝ :=
  klDiv (fun y : Bool => if y then p' else 1 - p') (fun y => if y then p else 1 - p)

/-- The usual formula: `kl(p' ‖ p) = p' ln (p' / p) + (1 - p') ln ((1 - p') / (1 - p))`. -/
theorem binaryKL_eq (p' p : ℝ) :
    binaryKL p' p = p' * Real.log (p' / p) + (1 - p') * Real.log ((1 - p') / (1 - p)) := by
  simp only [binaryKL, klDiv, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]

/-- **Data processing for a binary decision.** Let a decision `b` with values in `[0, 1]` be
applied to an outcome drawn from `μ` or from `ν`, with `μ ≪ ν`. The probabilities of "yes",
`p' = ∑ μ b` and `p = ∑ ν b`, satisfy `kl(p' ‖ p) ≤ D(μ ‖ ν)`. So moving a yes/no probability from
`p` to `p'` costs at least `kl(p' ‖ p)`. -/
theorem binaryKL_le_klDiv {μ ν : M → ℝ} (hμ : IsProbabilityVector μ)
    (hν : IsProbabilityVector ν) (hμν : AbsCont μ ν) {b : M → ℝ} (hb0 : ∀ m, 0 ≤ b m)
    (hb1 : ∀ m, b m ≤ 1) :
    binaryKL (∑ m, μ m * b m) (∑ m, ν m * b m) ≤ klDiv μ ν := by
  let k : M → Bool → ℝ := fun m y => if y then b m else 1 - b m
  have coin : ∀ {w : M → ℝ}, IsProbabilityVector w →
      (fun y => ∑ m, w m * k m y) = fun y => if y then ∑ m, w m * b m else 1 - ∑ m, w m * b m :=
    fun {w} hw => by
      funext y
      cases y
      · simp only [k, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, sum_sub_distrib, hw.2]
      · simp only [k, ↓reduceIte]
  have pushed := klDiv_pushforward_le (k := k) hμ.1 hν.1
    (fun m y => by
      cases y
      · simp only [k, Bool.false_eq_true, ↓reduceIte, sub_nonneg, hb1]
      · simp only [k, ↓reduceIte, hb0])
    (fun m => by simp only [k, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      add_sub_cancel]) hμν
  rwa [coin hμ, coin hν] at pushed

/-- The indicator of a yes/no outcome, as a real number. -/
def indicator (B : M → Bool) (m : M) : ℝ := if B m then 1 else 0

/-- **The binary price is attained.** Let the decision be a yes/no function `B` of the outcome, with
probability `p ∈ (0, 1)` of "yes" under `ν`. For any target `p' ∈ [0, 1]`, reweight the yes
outcomes by `p' / p` and the no outcomes by `(1 - p') / (1 - p)`. The result is a law `μ ≪ ν` with
probability `p'` of "yes" and divergence exactly `kl(p' ‖ p)` from `ν`. -/
theorem exists_klDiv_eq_binaryKL {ν : M → ℝ} (hν : IsProbabilityVector ν) (B : M → Bool)
    {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (hp0 : 0 < ∑ m, ν m * indicator B m)
    (hp1 : ∑ m, ν m * indicator B m < 1) :
    ∃ μ : M → ℝ, IsProbabilityVector μ ∧ AbsCont μ ν ∧ ∑ m, μ m * indicator B m = p' ∧
      klDiv μ ν = binaryKL p' (∑ m, ν m * indicator B m) := by
  set p := ∑ m, ν m * indicator B m
  set c₁ := p' / p
  set c₀ := (1 - p') / (1 - p)
  have hc₁ : 0 ≤ c₁ := div_nonneg hp'0 hp0.le
  have hc₀ : 0 ≤ c₀ := div_nonneg (by linarith) (by linarith)
  -- The weight of an outcome: `c₁` on "yes", `c₀` on "no".
  let w : M → ℝ := fun m => indicator B m * c₁ + (1 - indicator B m) * c₀
  have hw : ∀ m, 0 ≤ w m := fun m => by
    simp only [w, indicator]
    split_ifs <;> simp [hc₁, hc₀]
  have mass_no : ∑ m, ν m * (1 - indicator B m) = 1 - p := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hν.2, p]
  have yes_part : p * c₁ = p' := mul_div_cancel₀ _ hp0.ne'
  have no_part : (1 - p) * c₀ = 1 - p' := mul_div_cancel₀ _ (by linarith)
  have split : ∀ g h : ℝ, ∑ m, ν m * (indicator B m * g + (1 - indicator B m) * h) =
      p * g + (1 - p) * h := fun g h => by
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, mass_no, p]
  refine ⟨fun m => ν m * w m, ⟨fun m => mul_nonneg (hν.1 m) (hw m), ?_⟩,
    fun m h => by simp only [h, zero_mul], ?_, ?_⟩
  · rw [split, yes_part, no_part]
    ring
  · have yes_only : ∀ m, ν m * w m * indicator B m =
        ν m * (indicator B m * c₁ + (1 - indicator B m) * 0) := fun m => by
      simp only [w, indicator]
      split_ifs <;> ring_nf
    rw [sum_congr rfl fun m _ => yes_only m, split, mul_zero, add_zero, yes_part]
  · have term : ∀ m, ν m * w m * Real.log (ν m * w m / ν m) =
        ν m * (indicator B m * (c₁ * Real.log c₁) + (1 - indicator B m) * (c₀ * Real.log c₀)) :=
      fun m => by
        rcases eq_or_ne (ν m) 0 with h | h
        · simp [h]
        · rw [mul_div_cancel_left₀ _ h]
          simp only [w, indicator]
          split_ifs <;> ring_nf
    rw [klDiv, sum_congr rfl fun m _ => term m, split, binaryKL_eq, ← mul_assoc, ← mul_assoc,
      yes_part, no_part]

/-- **`kl(p' ‖ p)` is the least cost of moving a yes/no probability from `p` to `p'`.** Among all
laws `μ ≪ ν` that give "yes" probability `p'`, the smallest divergence `D(μ ‖ ν)` is
`kl(p' ‖ p)`. Hypotheses as in `exists_klDiv_eq_binaryKL`. -/
theorem binaryKL_isLeast {ν : M → ℝ} (hν : IsProbabilityVector ν) (B : M → Bool) {p' : ℝ}
    (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (hp0 : 0 < ∑ m, ν m * indicator B m)
    (hp1 : ∑ m, ν m * indicator B m < 1) :
    IsLeast {k | ∃ μ : M → ℝ, IsProbabilityVector μ ∧ AbsCont μ ν ∧
      ∑ m, μ m * indicator B m = p' ∧ k = klDiv μ ν}
      (binaryKL p' (∑ m, ν m * indicator B m)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, hμ, hμν, hyes, hkl⟩ := exists_klDiv_eq_binaryKL hν B hp'0 hp'1 hp0 hp1
    exact ⟨μ, hμ, hμν, hyes, hkl.symm⟩
  · rintro k ⟨μ, hμ, hμν, hyes, rfl⟩
    have bound := binaryKL_le_klDiv hμ hν hμν (b := indicator B)
      (fun m => by unfold indicator; split_ifs <;> norm_num)
      (fun m => by unfold indicator; split_ifs <;> norm_num)
    rwa [hyes] at bound

/-! ### Sanity checks -/

/-- **The one-message bound has content.** A fair placebo message on `Fin 2`, an influencer that
always posts message `0`, a worker that reads with probability `1/2` and cheats exactly on message
`0`. The hypotheses hold and the cheat probability moves by `1/4`. -/
theorem readingCheatProb_nondegenerate :
    IsProbabilityVector (![1, 0] : Fin 2 → ℝ) ∧ IsProbabilityVector (![1/2, 1/2] : Fin 2 → ℝ) ∧
      AbsCont (![1, 0] : Fin 2 → ℝ) ![1/2, 1/2] ∧
      readingCheatProb (1/2) 0 ![1, 0] ![1, 0] - readingCheatProb (1/2) 0 ![1/2, 1/2] ![1, 0] =
        1/4 := by
  refine ⟨⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    absCont_of_ne_zero fun a => by fin_cases a <;> norm_num, ?_⟩
  simp [readingCheatProb, Fin.sum_univ_two]
  norm_num

/-- **The attainment theorem applies to a genuine move.** A fair coin `ν` on `Bool` with "yes" on
`true` has `p = 1/2`, strictly between `0` and `1`, and the target `p' = 3/4` lies in `[0, 1]`. -/
theorem binaryKL_hypotheses_nondegenerate :
    IsProbabilityVector (fun _ : Bool => (1/2 : ℝ)) ∧
      ∑ m : Bool, (1/2 : ℝ) * indicator id m = 1/2 ∧ (0 : ℝ) ≤ 3/4 ∧ (3/4 : ℝ) ≤ 1 := by
  refine ⟨⟨fun _ => by norm_num, by simp⟩, ?_, by norm_num, by norm_num⟩
  simp [indicator]

end LeanInterp.KLChain
