import LeanInterp.Homogenization.Measurement
import LeanInterp.Homogenization.PlugIn

/-!
# The plug-in deviance on a binary axis, for every sample size (Section 4.2.2)

`PlugIn.lean` shows that the plug-in estimate of the expected deviance `E[∂]` is biased for a
binary axis and `N = 2` draws. Its mean is half of the truth. This file proves the factor
`1 − 1/N` for every `N ≥ 1`.

The route goes through the mean squared deviance. On a binary axis the score `x` is `0` or `1`.
For any reference `m` in `[0, 1]` we have `|x − m| = 2 (x − m)² + (2m − 1)(x − m)`. The last term
averages to `0` whenever `m` is the mean, both in the population and in the sample. So on a
binary axis the mean deviance is twice the mean squared deviance, and the same holds for the
plug-in estimates. The bias factor `1 − 1/N` of the squared estimate (`Measurement.lean`) carries
over.

## Main declarations

* `plugInMeanDeviance`: the plug-in estimate of `E[∂]` for `N` draws.
* `expectedDeviance_eq_two_meanSqDeviance`: `E[∂] = 2 E[∂²]` on a binary axis.
* `plugInMeanDeviance_eq_two_mul`: the same identity for the plug-in estimates.
* `expectation_plugInMeanDeviance_binary`: the plug-in mean is `(1 − 1/N) E[∂]`.
* `plugIn_bernoulli_general`: `(1 − 1/N) 2 μ (1 − μ)` for a coin with mean `μ`.
* `plugInDeviance_eq_plugInMeanDeviance`, `plugIn_two_draws_agree`: the two-draw estimate of
  `PlugIn.lean` is the case `N = 2`, and the two theorems agree there.
* `twoDraw_example`: a two-response instance with `N = 2`, computed exactly.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Ω : Type*} {n : ℕ}

/-- **The plug-in estimate of the expected deviance** `E[∂]`. Measure each of the `N` draws from
the sample mean and average the deviances. -/
noncomputable def plugInMeanDeviance (s : Ω → Fin n → ℝ) (N : ℕ) (ys : Fin N → Ω) : ℝ :=
  (∑ k, rms (fun a => s (ys k) a - sampleMeanScore s N ys a)) / N

/-- **Distance from a reference on a binary score.** For `x ∈ {0, 1}` and `m ∈ [0, 1]`,
`|x − m| = 2 (x − m)² + (2m − 1)(x − m)`. -/
theorem abs_sub_eq_of_binary {x m : ℝ} (hx : x = 0 ∨ x = 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    |x - m| = 2 * (x - m) ^ 2 + (2 * m - 1) * (x - m) := by
  rcases hx with rfl | rfl
  · rw [zero_sub, abs_neg, abs_of_nonneg hm0]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

variable {Y : Type*}

/-- **On a binary axis `E[∂] = 2 E[∂²]`.** Both equal a multiple of `μ (1 − μ)`. -/
theorem expectedDeviance_eq_two_meanSqDeviance [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B) :
    expectedDeviance P B = 2 * meanSqDeviance P B := by
  set μ := defaultBehavior P B 0 with hμ
  have hμI := defaultBehavior_mem_Icc P B 0
  have hpt : ∀ y, localDeviance P B y =
      2 * localDeviance P B y ^ 2 + (2 * μ - 1) * (B.score y 0 - μ) := fun y => by
    rw [localDeviance, deviance_one_axis, sq_abs]
    exact abs_sub_eq_of_binary (hB y) hμI.1 hμI.2
  have hcenter : expectation P (fun y => B.score y 0 - μ) = 0 := by
    rw [expectation_sub_const, hμ, defaultBehavior, sub_self]
  unfold expectedDeviance meanSqDeviance
  rw [show expectation P (localDeviance P B) = expectation P (fun y =>
      2 * localDeviance P B y ^ 2 + (2 * μ - 1) * (B.score y 0 - μ)) from
      congrArg (expectation P) (funext hpt),
    expectation_add', expectation_const_mul, expectation_const_mul, hcenter, mul_zero, add_zero]

/-- **On a binary axis the plug-in `E[∂]` is twice the plug-in `E[∂²]`**, on every sample. -/
theorem plugInMeanDeviance_eq_two_mul (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B)
    (N : ℕ) (ys : Fin N → Y) :
    plugInMeanDeviance B.score N ys = 2 * plugInMeanSqDeviance B.score N ys := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [plugInMeanDeviance, plugInMeanSqDeviance]
  set m := sampleMeanScore B.score N ys 0 with hm
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum0 : 0 ≤ ∑ k, B.score (ys k) 0 := sum_nonneg fun k _ => (B.score_mem _ 0).1
  have hsum1 : ∑ k, B.score (ys k) 0 ≤ N := by
    calc ∑ k, B.score (ys k) 0 ≤ ∑ _k : Fin N, (1 : ℝ) :=
          sum_le_sum fun k _ => (B.score_mem _ 0).2
      _ = N := by simp
  have hm0 : 0 ≤ m := div_nonneg hsum0 hNR.le
  have hm1 : m ≤ 1 := (div_le_one hNR).2 hsum1
  have hcenter : ∑ k, (B.score (ys k) 0 - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm,
      sampleMeanScore]
    field_simp
    ring
  have hpt : ∀ k, rms (fun a => B.score (ys k) a - sampleMeanScore B.score N ys a) =
      2 * rms (fun a => B.score (ys k) a - sampleMeanScore B.score N ys a) ^ 2 +
        (2 * m - 1) * (B.score (ys k) 0 - m) := fun k => by
    rw [rms_one_axis, sq_abs]
    exact abs_sub_eq_of_binary (hB _) hm0 hm1
  unfold plugInMeanDeviance plugInMeanSqDeviance
  rw [sum_congr rfl fun k _ => hpt k, sum_add_distrib, ← mul_sum, ← mul_sum, hcenter]
  ring

/-- **The plug-in `E[∂]` is biased by `1 − 1/N` on a binary axis** (Section 4.2.2, gap 6). For
`N ≥ 1` independent draws its mean is `(1 − 1/N) E[∂]`. -/
theorem expectation_plugInMeanDeviance_binary [Fintype Y] (P : PMF Y)
    (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B) {N : ℕ} (hN : 1 ≤ N) :
    expectation (iidPMF P N) (plugInMeanDeviance B.score N) =
      (1 - 1 / N) * expectedDeviance P B := by
  have hfun : plugInMeanDeviance B.score N = fun ys => 2 * plugInMeanSqDeviance B.score N ys :=
    funext (plugInMeanDeviance_eq_two_mul B hB N)
  rw [hfun, expectation_const_mul, expectation_plugInMeanSqDeviance_score P B hN,
    expectedDeviance_eq_two_meanSqDeviance P B hB]
  ring

/-- **The plug-in bias for a coin, every `N`.** Draw `N ≥ 1` independent responses from a coin
with `P(1) = μ` and score them with the binary axis `evenSplit`. The plug-in estimate of `E[∂]`
has mean `(1 − 1/N) · 2 μ (1 − μ)`. This settles the general case left open in `PlugIn.lean`. -/
theorem plugIn_bernoulli_general {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    expectation (iidPMF (bernoulliPMF h0 h1) N) (plugInMeanDeviance evenSplit.score N) =
      (1 - 1 / N) * (2 * μ * (1 - μ)) := by
  rw [expectation_plugInMeanDeviance_binary _ _ evenSplit_binary hN,
    expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]

/-- **The two-draw estimate of `PlugIn.lean` is the case `N = 2`.** -/
theorem plugInDeviance_eq_plugInMeanDeviance (a b : Bool) :
    plugInDeviance a b = plugInMeanDeviance evenSplit.score 2 ![a, b] := by
  have horient : ∀ c : Bool, orientation evenSplit
      (fun _ => (evenSplit.score a 0 + evenSplit.score b 0) / 2) c =
      fun i => evenSplit.score c i - (evenSplit.score a i + evenSplit.score b i) / 2 :=
    fun c => funext fun i => by fin_cases i; rfl
  simp only [plugInDeviance, plugInMeanDeviance, sampleMeanScore, deviance, horient,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **The general theorem agrees with `PlugIn.lean` at `N = 2`.** The mean of the plug-in
estimate under two independent coin draws is the explicit four-term sum of `PlugIn.lean`. Both
`plugIn_bernoulli_general` and `plugInDeviance_expectation` then give `μ (1 − μ)`. -/
theorem plugIn_two_draws_agree {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    expectation (iidPMF (bernoulliPMF h0 h1) 2) (plugInMeanDeviance evenSplit.score 2) =
        ∑ a, ∑ b, bernoulliWeights μ a * bernoulliWeights μ b * plugInDeviance a b ∧
      expectation (iidPMF (bernoulliPMF h0 h1) 2) (plugInMeanDeviance evenSplit.score 2) =
        μ * (1 - μ) := by
  have hfun : plugInMeanDeviance evenSplit.score 2 = fun ys => plugInDeviance (ys 0) (ys 1) := by
    funext ys
    rw [plugInDeviance_eq_plugInMeanDeviance]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hpair := expectation_iidPMF_pair (bernoulliPMF h0 h1) (by decide : (0 : Fin 2) ≠ 1)
    plugInDeviance
  refine ⟨?_, ?_⟩
  · rw [hfun, hpair]
    simp only [expectation_eq_sum, bernoulliPMF, IsProbabilityVector.toPMF_toReal, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · rw [plugIn_bernoulli_general h0 h1 (by norm_num)]
    norm_num
    ring

/-! ### A two-response instance with `N = 2` -/

/-- With two draws the U-statistic is half the squared gap between the two scores. -/
theorem pairUStatistic_evenSplit_two (a b : Bool) :
    pairUStatistic evenSplit.score 2 ![a, b] =
      (evenSplit.score a 0 - evenSplit.score b 0) ^ 2 / 2 := by
  have herase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [pairUStatistic, Fin.sum_univ_two, herase0, herase1, sum_singleton, rms_one_axis,
    sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- **Sanity check: a coin with `P(1) = 1/3`, scored `0` or `1`, and `N = 2` draws.** Computed
directly over the four samples, the U-statistic has mean `2/9`. The mean squared deviance is
`2/9`, so the estimate is unbiased. The plug-in estimate has mean `1/9`, half of the truth, as
`1 − 1/N` predicts. -/
theorem twoDraw_example :
    expectation (iidPMF (bernoulliPMF (μ := 1 / 3) (by norm_num) (by norm_num)) 2)
        (pairUStatistic evenSplit.score 2) = 2 / 9 ∧
      meanSqDeviance (bernoulliPMF (μ := 1 / 3) (by norm_num) (by norm_num)) evenSplit = 2 / 9 ∧
      expectation (iidPMF (bernoulliPMF (μ := 1 / 3) (by norm_num) (by norm_num)) 2)
        (plugInMeanSqDeviance evenSplit.score 2) = 1 / 9 := by
  set P := bernoulliPMF (μ := 1 / 3) (by norm_num) (by norm_num)
  have hU : pairUStatistic evenSplit.score 2 = fun ys =>
      (evenSplit.score (ys 0) 0 - evenSplit.score (ys 1) 0) ^ 2 / 2 := by
    funext ys
    rw [← pairUStatistic_evenSplit_two]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hpair := expectation_iidPMF_pair P (by decide : (0 : Fin 2) ≠ 1)
    fun a b => (evenSplit.score a 0 - evenSplit.score b 0) ^ 2 / 2
  have hdirect : expectation (iidPMF P 2) (pairUStatistic evenSplit.score 2) = 2 / 9 := by
    rw [hU, hpair]
    simp only [P, expectation_eq_sum, bernoulliPMF, IsProbabilityVector.toPMF_toReal,
      Fintype.sum_bool, bernoulliWeights, evenSplit]
    norm_num
  have hmean : meanSqDeviance P evenSplit = 2 / 9 := by
    have h := expectedDeviance_eq_two_meanSqDeviance P evenSplit evenSplit_binary
    rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default] at h
    linarith
  refine ⟨hdirect, hmean, ?_⟩
  rw [expectation_plugInMeanSqDeviance_score P evenSplit (by norm_num), hmean]
  norm_num

end LeanInterp.Homogenization
