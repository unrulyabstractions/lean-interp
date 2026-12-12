import LeanInterp.Bridges.HomogenizationTakeoverExamples
import LeanInterp.BehaviorDynamics.OptionalStoppingExample

/-!
# Takeover from a stopping time (Rios-Sialer, Appendix B.7)

A behavior characterization `B` scores each finished text on `n` axes, each in `[0, 1]`. The
**pull** at time `t` is the `P`-weighted mean score over the texts that share the prefix of length
`t` (`Homogenization.pullProcess`). Its coordinate `j` is the **share** of axis `j`. Axis `j` is
**dominant** when its share is the largest (ties count). The `n` axes **partition a category**
when the scores of every text add up to `1`.

`HomogenizationTakeover.lean` bounds how likely a minority axis is to become dominant in a window
`[t₀, N]` with a fixed start `t₀`. Here the start is a **stopping time** `τ`: a moment chosen by a
rule that looks only at the text so far, such as "the first token after which the minority's share
falls below `a`". "Dominant in `[τ, N]`" means dominant at some time `t` with `τ y ≤ t ≤ N`; the
window includes `τ` itself.

We write `E[f]` for `∑ y, P y * f y` and `P(A)` for `E[1_A]`, the mass of the event `A`. They are
an expectation and a probability when `P` is a probability vector.

* `dominant_takeover_le_stopping`: let `n` axes partition a category. For every weight `g ≥ 0`
  known at `τ`, `E[g · 1{j dominant in [τ, N]}] ≤ n E[g · share of j at τ]`.
* `two_axes_takeover_le_stopping`: the case of two axes, with `2` in place of `n`.
* `dominant_takeover_le_stopping_avg`, `two_axes_takeover_le_stopping_avg`: the averaged bounds,
  `P(j dominant in [τ, N]) ≤ n E[share at τ]` and `≤ 2 E[share at τ]`.
* `dominant_takeover_le_stopping_prompt`: if `P` is a probability vector and all texts share the
  prompt, optional stopping makes `E[share at τ]` the share at the prompt. So the averaged bound
  is `n p` for every stopping time.
* `takeover_given_low_share_le`: **the informative form.** For a level `a`,
  `P(share at τ ≤ a and j dominant in [τ, N]) ≤ n a P(share at τ ≤ a)`. For `a < 1/n`, a minority
  whose share is low at the moment we stop rarely takes over afterwards.
* `twoFlips_takeover_stopping`: two fair coin flips, one-hot axes "both heads" and "not both
  heads", `τ = firstHeads`. Every hypothesis holds, and the two-axis bound `1/2` is attained.

The proofs apply `maximal_inequality_stopping` of `BehaviorDynamics.OptionalStopping` to the
nonnegative martingale `t ↦ share of j at t`.
-/

namespace LeanInterp.Bridges

open Finset LeanInterp.BehaviorDynamics LeanInterp.Homogenization PrefixFiltration

variable {Ω S : Type*} [Fintype Ω] {n : ℕ}
variable {F : PrefixFiltration Ω S} {P : Ω → ℝ} {B : BehaviorCharacterization Ω n}
variable {τ : Ω → ℕ} {N : ℕ}

/-- **The takeover bound from a stopping time, weighted.** Let the `n` axes partition a category
(the scores of every text add up to `1`), let every text have positive weight, and let `τ ≤ N`
be a stopping time. For every weight `g ≥ 0` known at `τ`,
`E[g · 1{j dominant in [τ, N]}] ≤ n E[g · share of j at τ]`. -/
theorem dominant_takeover_le_stopping (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1)
    (j : Fin n) (hτ : F.IsStoppingTime τ N) {g : Ω → ℝ} (hg : F.KnownAt τ g)
    (hg0 : ∀ y, 0 ≤ g y) :
    ∑ y, P y * g y * everDominant F P B j (τ y) N y
      ≤ n * ∑ y, P y * g y * pullProcess F P B (τ y) y j := by
  have hP0 : ∀ y, 0 ≤ P y := fun y => (hP y).le
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  -- A dominant axis has share at least `1/n`, so dominance after `τ` is reaching `1/n`.
  have hle : ∀ y, everDominant F P B j (τ y) N y ≤
      reaches (fun t y => pullProcess F P B t y j) (1 / n) (τ y) N y := fun y =>
    indicator_le_reaches _ fun t _ _ ht =>
      one_div_le_of_mem_dominantAxes (pullProcess_sum_eq_one hP hsum t y) ht
  have hmax := maximal_inequality_stopping (pullProcess_isMartingale (B := B) hP0 j) hP0
    (fun t y => pullProcess_nonneg hP0 t y j) (lam := 1 / n) hτ hg hg0
  have hmono : ∑ y, P y * g y * everDominant F P B j (τ y) N y
      ≤ ∑ y, P y * g y * reaches (fun t y => pullProcess F P B t y j) (1 / n) (τ y) N y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hle y) (mul_nonneg (hP0 y) (hg0 y))
  have hscale : ∑ y, P y * g y * reaches (fun t y => pullProcess F P B t y j) (1 / n) (τ y) N y
      ≤ n * ∑ y, P y * g y * pullProcess F P B (τ y) y j :=
    calc ∑ y, P y * g y * reaches (fun t y => pullProcess F P B t y j) (1 / n) (τ y) N y
        = n * (1 / n * ∑ y, P y * g y *
            reaches (fun t y => pullProcess F P B t y j) (1 / n) (τ y) N y) := by
          field_simp
      _ ≤ n * ∑ y, P y * g y * pullProcess F P B (τ y) y j :=
          mul_le_mul_of_nonneg_left hmax hn.le
  exact hmono.trans hscale

/-- **The two-axis takeover bound from a stopping time, weighted.** Two axes partition a category.
For every weight `g ≥ 0` known at the stopping time `τ`,
`E[g · 1{j dominant in [τ, N]}] ≤ 2 E[g · share of j at τ]`. -/
theorem two_axes_takeover_le_stopping (hP : ∀ y, 0 < P y) {B : BehaviorCharacterization Ω 2}
    (hsum : ∀ y, B.score y 0 + B.score y 1 = 1) (j : Fin 2) (hτ : F.IsStoppingTime τ N)
    {g : Ω → ℝ} (hg : F.KnownAt τ g) (hg0 : ∀ y, 0 ≤ g y) :
    ∑ y, P y * g y * everDominant F P B j (τ y) N y
      ≤ 2 * ∑ y, P y * g y * pullProcess F P B (τ y) y j := by
  have h := dominant_takeover_le_stopping (F := F) hP (fun y => by rw [Fin.sum_univ_two, hsum]) j
    hτ hg hg0
  simpa using h

/-- **The averaged takeover bound from a stopping time.** The `P`-mass of the texts on which axis
`j` is dominant at some time in `[τ, N]` is at most `n` times its expected share at `τ`. -/
theorem dominant_takeover_le_stopping_avg (hP : ∀ y, 0 < P y)
    (hsum : ∀ y, ∑ i, B.score y i = 1) (j : Fin n) (hτ : F.IsStoppingTime τ N) :
    ∑ y, P y * everDominant F P B j (τ y) N y ≤ n * ∑ y, P y * pullProcess F P B (τ y) y j := by
  have h := dominant_takeover_le_stopping hP hsum j hτ (knownAt_const 1) fun _ => zero_le_one
  simpa only [mul_one] using h

/-- **The averaged two-axis bound from a stopping time.** The `P`-mass of the texts on which axis
`j` is dominant at some time in `[τ, N]` is at most twice its expected share at `τ`. -/
theorem two_axes_takeover_le_stopping_avg (hP : ∀ y, 0 < P y)
    {B : BehaviorCharacterization Ω 2} (hsum : ∀ y, B.score y 0 + B.score y 1 = 1) (j : Fin 2)
    (hτ : F.IsStoppingTime τ N) :
    ∑ y, P y * everDominant F P B j (τ y) N y ≤ 2 * ∑ y, P y * pullProcess F P B (τ y) y j := by
  have h := two_axes_takeover_le_stopping hP hsum j hτ (knownAt_const 1) fun _ => zero_le_one
  simpa only [mul_one] using h

/-- **The averaged bound is the prompt bound.** Let `P` be a probability vector and every text
share the prompt. By optional stopping the expected share at `τ` is `p = E[score of j]`, the share
of `j` at the prompt (`promptDefault`). So the probability that `j` is dominant at some time in
`[τ, N]` is at most `n p`, whatever the stopping time. Starting later only shrinks the event. The
stopping time adds information through the weighted form `takeover_given_low_share_le`. -/
theorem dominant_takeover_le_stopping_prompt (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hsum : ∀ y, ∑ i, B.score y i = 1) (j : Fin n)
    (hτ : F.IsStoppingTime τ N) :
    ∑ y, P y * everDominant F P B j (τ y) N y ≤ n * promptDefault P B j := by
  have hopt := (pullProcess_isMartingale (F := F) (B := B) (fun y => (hP y).le) j).optional_stopping
    hτ
  simp only [pullProcess_zero hroot hP1] at hopt
  have h := dominant_takeover_le_stopping_avg hP hsum j hτ
  rwa [hopt, ← sum_mul, hP1, one_mul] at h

/-- **A low share at the stopping time rarely turns into a takeover.** Let the `n` axes partition
a category and every text have positive weight. For a level `a`,
`P(share of j at τ ≤ a and j dominant in [τ, N]) ≤ n a P(share of j at τ ≤ a)`. The bound is
informative when `a < 1/n`. The event "share at `τ` is at most `a`" is known at `τ`, so it serves
as the weight `g`. -/
theorem takeover_given_low_share_le (hP : ∀ y, 0 < P y) (hsum : ∀ y, ∑ i, B.score y i = 1)
    (j : Fin n) (hτ : F.IsStoppingTime τ N) (a : ℝ) :
    ∑ y, P y * (if pullProcess F P B (τ y) y j ≤ a then 1 else 0) * everDominant F P B j (τ y) N y
      ≤ n * a * ∑ y, P y * (if pullProcess F P B (τ y) y j ≤ a then 1 else 0) := by
  classical
  have hP0 : ∀ y, 0 ≤ P y := fun y => (hP y).le
  have hg : F.KnownAt τ (fun y => if pullProcess F P B (τ y) y j ≤ a then 1 else 0) :=
    (knownAt_stopped hτ fun t => (pullProcess_isMartingale (B := B) hP0 j).adapted t).comp
      fun v => if v ≤ a then 1 else 0
  have h := dominant_takeover_le_stopping hP hsum j hτ hg fun y => by
    split_ifs <;> norm_num
  -- On the event the share at `τ` is at most `a`; off it the weight vanishes.
  have hpt : ∑ y, P y * (if pullProcess F P B (τ y) y j ≤ a then 1 else 0) *
        pullProcess F P B (τ y) y j
      ≤ a * ∑ y, P y * (if pullProcess F P B (τ y) y j ≤ a then 1 else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : pullProcess F P B (τ y) y j ≤ a
    · simp only [hy, ite_true, mul_one]
      nlinarith [hP0 y]
    · simp [hy]
  calc _ ≤ _ := h
    _ ≤ n * (a * ∑ y, P y * (if pullProcess F P B (τ y) y j ≤ a then 1 else 0)) :=
        mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg n)
    _ = _ := by ring

/-! ### Sanity: two coin flips stopped at the first head -/

/-- The share of "both heads" at the first head: `1/2` after a first head, `0` after a first
tail. -/
theorem twoFlips_share_firstHeads (y : TwoFlips) :
    pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes (firstHeads y) y 0
      = if y.1 = true then 1 / 2 else 0 := by
  have hpull : pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes (firstHeads y) y 0
      = twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads (firstHeads y) y := by
    simp only [pullProcess, bothHeadsAxes_score_zero]
  rw [hpull]
  exact twoFlips_condExp_firstHeads y

/-- With one-hot axes the scores of "both heads" and "not both heads" add up to `1`. -/
theorem bothHeadsAxes_sum (y : TwoFlips) :
    bothHeadsAxes.score y 0 + bothHeadsAxes.score y 1 = 1 := by
  simp only [bothHeadsAxes]
  generalize flipsWinner y = w
  fin_cases w <;> simp

/-- **Dominance in `[τ, 2]` at the first head.** "Both heads" is dominant at some time in
`[firstHeads y, 2]` exactly when the first flip is heads. After a first head its share is `1/2`
at once. After a first tail the window is the last time only, where its share is `0`. -/
theorem twoFlips_everDominant_firstHeads (y : TwoFlips) :
    everDominant twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 (firstHeads y) 2 y
      = if y.1 = true then 1 else 0 := by
  rw [everDominant_two_eq_reaches (fun _ => by norm_num) bothHeadsAxes_sum]
  obtain ⟨a, c⟩ := y
  cases a
  · have hnot : ¬ ∃ t, firstHeads (false, c) ≤ t ∧ t ≤ 2 ∧ (1 / 2 : ℝ) ≤
        pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes t (false, c) 0 := by
      rintro ⟨t, ht1, ht2, hle⟩
      have ht : t = 2 := by simp only [firstHeads, Bool.false_eq_true, ite_false] at ht1; omega
      subst ht
      have h2 := twoFlips_share_firstHeads (false, c)
      simp only [firstHeads, Bool.false_eq_true, ite_false] at h2
      rw [h2] at hle
      norm_num at hle
    simp only [reaches, eq_false hnot, ite_false]
    simp
  · have hyes : ∃ t, firstHeads (true, c) ≤ t ∧ t ≤ 2 ∧ (1 / 2 : ℝ) ≤
        pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes t (true, c) 0 :=
      ⟨firstHeads (true, c), le_rfl, by simp [firstHeads], by
        rw [twoFlips_share_firstHeads]; simp⟩
    simp only [reaches, eq_true hyes, ite_true]

/-- **Sanity for the takeover bounds from a stopping time.** Two fair coin flips with the one-hot
axes "both heads" and "not both heads", stopped at the first head (`firstHeads`, not constant).
Every hypothesis holds: positive weights, scores adding up to `1`, a stopping time. The share of
"both heads" at `τ` has mean `1/4`, so the two-axis bound is `2 · 1/4 = 1/2`. The axis is
dominant at some time in `[τ, 2]` exactly after a first head, with probability `1/2`. The bound is
attained. -/
theorem twoFlips_takeover_stopping :
    (∀ _y : TwoFlips, (0 : ℝ) < 1 / 4) ∧
      (∀ y, bothHeadsAxes.score y 0 + bothHeadsAxes.score y 1 = 1) ∧
      twoFlipsFiltration.IsStoppingTime firstHeads 2 ∧
      ∑ y, (1 / 4 : ℝ) *
        pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes (firstHeads y) y 0 = 1 / 4 ∧
      ∑ y, (1 / 4 : ℝ) *
        everDominant twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 (firstHeads y) 2 y
          = 1 / 2 := by
  refine ⟨fun _ => by norm_num, bothHeadsAxes_sum, firstHeads_isStoppingTime, ?_, ?_⟩
  · simp only [twoFlips_share_firstHeads]
    simp [Fintype.sum_prod_type]
    norm_num
  · simp only [twoFlips_everDominant_firstHeads]
    simp [Fintype.sum_prod_type]
    norm_num

end LeanInterp.Bridges
