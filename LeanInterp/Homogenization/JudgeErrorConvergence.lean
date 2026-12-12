import LeanInterp.Homogenization.JudgeError

/-!
# Many responses, several judgments each: what converges and what does not (Section 4.2.2)

An evaluation draws `N` responses and asks the judge `k` times about each one. We follow the
error of two estimates through this design. The judge has mean `m(y) = B(y) + b(y)` and variance
`v(y)` at the response `y` (`JudgeError.lean`).

* **The default.** Average the `k` judgments of each response, then average over the `N`
  responses. The estimate has mean `μ + E[b]` (`expectation_judgedDefaultEstimate`) and variance
  `(Var[m] + E[v]/k)/N` (`covariance_judgedDefaultEstimate`). Its mean squared error is
  `E[b]² + Var[m]/N + E[v]/(N k)` (`meanSqError_judgedDefaultEstimate`):
  **error = (mean judge bias)² + sampling error + judge variance / k**, the last two shrinking
  with `N`.
  The bias term does not shrink: the error tends to `E[b]²` as `N` grows
  (`tendsto_meanSqError_judgedDefaultEstimate`) and never falls below it
  (`bias_sq_le_meanSqError`).
* **The mean squared deviance.** The **pairwise U-statistic** of `Measurement.lean` averages,
  over the ordered pairs of distinct draws, half their squared root mean square distance. The
  pairwise U-statistic of the averaged judgments, minus `1/k`
  times the mean within-response U-statistic, is an exactly unbiased estimate of the spread of the
  judge means, for `N ≥ 2` and `k ≥ 2` (`expectation_correctedMeanSqDeviance`). For an unbiased
  judge this is `E[∂²]` (`expectation_correctedMeanSqDeviance_of_unbiased`). Otherwise it is
  `E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ])`, and no number of samples or judgments removes the
  bias term. The estimate is a sample version of the two-judgment correction of
  `MeasurementNoise.lean`, which is stated for expectations.

The variance of the corrected deviance estimate is not computed here. It needs the fourth moments
of the judge scores over overlapping pairs of responses.

## Main declarations

* `expectation_iidPMF_single`, `sampleAverage`, `expectation_sampleAverage`,
  `covariance_sampleAverage`.
* `judgmentLaw`, `averagedJudgment`, `expectation_averagedJudgment`,
  `covariance_averagedJudgment`.
* `judgedDefaultEstimate`, `expectation_judgedDefaultEstimate`,
  `covariance_judgedDefaultEstimate`, `meanSqError_judgedDefaultEstimate`,
  `bias_sq_le_meanSqError`, `tendsto_meanSqError_judgedDefaultEstimate`.
* `averagedJudgmentVec`, `correctedMeanSqDeviance`, `expectation_correctedMeanSqDeviance`,
  `expectation_correctedMeanSqDeviance_of_unbiased`, `correction_example`.
-/

namespace LeanInterp.Homogenization

open Finset Filter Topology

universe u

/-! ### The sample average of independent draws -/

section SampleAverage

variable {Ω : Type*} [Fintype Ω]

/-- **One draw of an independent sample has the law `P`.** -/
theorem expectation_iidPMF_single (P : PMF Ω) {N : ℕ} (r : Fin N) (f : Ω → ℝ) :
    expectation (iidPMF P N) (fun ys => f (ys r)) = expectation P f := by
  classical
  let h : Fin N → Ω → ℝ := fun j y => if j = r then f y else 1
  have hprod : ∀ ys : Fin N → Ω, ∏ j, h j (ys j) = f (ys r) := fun ys => by
    simp only [h, Fintype.prod_ite_eq']
  have hmean : ∀ j, expectation P (h j) = if j = r then expectation P f else 1 := fun j => by
    by_cases hj : j = r
    · simp [h, hj]
    · simp [h, hj, expectation_const]
  simp only [← hprod]
  rw [expectation_iidPMF_prod, prod_congr rfl fun j _ => hmean j, Fintype.prod_ite_eq']

/-- **The sample average** `(1/N) ∑ⱼ f(yⱼ)` of a real function over a sample of size `N`. -/
noncomputable def sampleAverage (f : Ω → ℝ) (N : ℕ) (ys : Fin N → Ω) : ℝ :=
  (∑ k, f (ys k)) / N

/-- **The sample average is unbiased**: for `N ≥ 1` independent draws its mean is `E[f]`. -/
theorem expectation_sampleAverage (P : PMF Ω) (f : Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    expectation (iidPMF P N) (sampleAverage f N) = expectation P f := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold sampleAverage
  simp only [div_eq_mul_inv _ (N : ℝ), mul_comm _ (N : ℝ)⁻¹, expectation_const_mul,
    expectation_finset_sum, expectation_iidPMF_single, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- The mean of the product of two draws: `E[f²]` for the same draw, `E[f]²` for two different
draws. -/
theorem expectation_iidPMF_mul_self (P : PMF Ω) {N : ℕ} (k l : Fin N) (f : Ω → ℝ) :
    expectation (iidPMF P N) (fun ys => f (ys k) * f (ys l)) =
      if k = l then expectation P (fun y => f y ^ 2) else expectation P f ^ 2 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, ← sq]
    exact expectation_iidPMF_single P k fun y => f y ^ 2
  · simp only [hkl, ↓reduceIte]
    rw [expectation_iidPMF_mul P hkl, sq]

/-- **The variance of the sample average is `Var[f]/N`** for `N ≥ 1` independent draws. -/
theorem covariance_sampleAverage (P : PMF Ω) (f : Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    covariance (iidPMF P N) (sampleAverage f N) (sampleAverage f N) = covariance P f f / N := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hrow : ∀ k : Fin N, ∑ l : Fin N, (if k = l then expectation P (fun y => f y ^ 2)
      else expectation P f ^ 2) =
        expectation P (fun y => f y ^ 2) + (N - 1) * expectation P f ^ 2 := fun k => by
    have hsplit : ∀ l : Fin N, (if k = l then expectation P (fun y => f y ^ 2)
        else expectation P f ^ 2) = expectation P f ^ 2 +
          (if k = l then expectation P (fun y => f y ^ 2) - expectation P f ^ 2 else 0) :=
      fun l => by split_ifs <;> ring
    rw [sum_congr rfl fun l _ => hsplit l, sum_add_distrib, Fintype.sum_ite_eq, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsq : expectation (iidPMF P N) (fun ys => sampleAverage f N ys ^ 2) =
      (expectation P (fun y => f y ^ 2) + (N - 1) * expectation P f ^ 2) / N := by
    have hexp : (fun ys => sampleAverage f N ys ^ 2) =
        fun ys => (N : ℝ)⁻¹ ^ 2 * ∑ k, ∑ l, f (ys k) * f (ys l) := funext fun ys => by
      rw [sampleAverage, div_eq_mul_inv, mul_pow, sq (∑ k, f (ys k)), sum_mul_sum, mul_comm]
    rw [hexp, expectation_const_mul, expectation_finset_sum]
    simp only [expectation_finset_sum, expectation_iidPMF_mul_self]
    simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [covariance_self_eq, hsq, expectation_sampleAverage P f hN, covariance_self_eq]
  field_simp
  ring

end SampleAverage

/-! ### Several judgments of one response -/

variable {Y S : Type*} [Finite Y] [Fintype S] {n : ℕ}

/-- **The law of `k` judgments of one response.** Draw a response from `P`, then ask the judge
`k` times independently. -/
noncomputable def judgmentLaw (P : PMF Y) (J : Judge Y S n) (k : ℕ) : PMF (Fin k → S) :=
  P.bind fun y => iidPMF (J.kernel y) k

/-- **The averaged judgment** on axis `i`: the mean of the `k` judge scores of one response. -/
noncomputable def averagedJudgment (J : Judge Y S n) (k : ℕ) (i : Fin n) (ss : Fin k → S) : ℝ :=
  sampleAverage (fun s => J.value s i) k ss

/-- **The averaged judgment has mean `E[m]`** for `k ≥ 1`. -/
theorem expectation_averagedJudgment (P : PMF Y) (J : Judge Y S n) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin n) :
    expectation (judgmentLaw P J k) (averagedJudgment J k i) =
      expectation P (fun y => judgeMean J y i) := by
  have hmean : ∀ y, expectation (iidPMF (J.kernel y) k) (averagedJudgment J k i) =
      judgeMean J y i := fun y => expectation_sampleAverage _ _ hk
  rw [judgmentLaw, expectation_bind]
  simp only [hmean]

/-- **The variance of the averaged judgment** is `Var[m] + E[v]/k` for `k ≥ 1`: the spread of the
judge means plus the judge variance shrunk by the `k` judgments. -/
theorem covariance_averagedJudgment (P : PMF Y) (J : Judge Y S n) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin n) :
    covariance (judgmentLaw P J k) (averagedJudgment J k i) (averagedJudgment J k i) =
      covariance P (fun y => judgeMean J y i) (fun y => judgeMean J y i) +
        expectation P (fun y => judgeVariance J y i) / k := by
  have hvar : ∀ y, covariance (iidPMF (J.kernel y) k) (averagedJudgment J k i)
      (averagedJudgment J k i) = judgeVariance J y i / k := fun y =>
    covariance_sampleAverage _ _ hk
  have hmean : ∀ y, expectation (iidPMF (J.kernel y) k) (averagedJudgment J k i) =
      judgeMean J y i := fun y => expectation_sampleAverage _ _ hk
  rw [judgmentLaw, covariance_bind_self]
  simp only [hvar, hmean, div_eq_mul_inv _ (k : ℝ), mul_comm _ (k : ℝ)⁻¹, expectation_const_mul]
  ring

/-! ### The default from `N` responses and `k` judgments each -/

/-- **The judged estimate of the default** on axis `i`: average the `k` judgments of each of the
`N` responses, then average over the responses. -/
noncomputable def judgedDefaultEstimate (J : Judge Y S n) (N k : ℕ) (i : Fin n) :
    (Fin N → Fin k → S) → ℝ :=
  sampleAverage (averagedJudgment J k i) N

/-- **The judged estimate is centered on `μ + E[b]`**, the true default plus the mean bias. -/
theorem expectation_judgedDefaultEstimate (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (i : Fin n) :
    expectation (iidPMF (judgmentLaw P J k) N) (judgedDefaultEstimate J N k i) =
      defaultBehavior P B i + expectation P (fun y => judgeBias B J y i) := by
  rw [judgedDefaultEstimate, expectation_sampleAverage _ _ hN, expectation_averagedJudgment P J hk,
    funext fun y => judgeMean_eq_add B J y i, expectation_add']
  rfl

/-- **The variance of the judged estimate** is `(Var[m] + E[v]/k)/N`. -/
theorem covariance_judgedDefaultEstimate (P : PMF Y) (J : Judge Y S n) {N k : ℕ} (hN : 1 ≤ N)
    (hk : 1 ≤ k) (i : Fin n) :
    covariance (iidPMF (judgmentLaw P J k) N) (judgedDefaultEstimate J N k i)
        (judgedDefaultEstimate J N k i) =
      (covariance P (fun y => judgeMean J y i) (fun y => judgeMean J y i) +
        expectation P (fun y => judgeVariance J y i) / k) / N := by
  rw [judgedDefaultEstimate, covariance_sampleAverage _ _ hN, covariance_averagedJudgment P J hk]

/-- **Error = (mean judge bias)² + sampling error + judge variance / k** (our addition to
Section 4.2.2). The mean squared error of the judged estimate of the default is
`E[b]² + Var[m]/N + E[v]/(N k)`. -/
theorem meanSqError_judgedDefaultEstimate (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (i : Fin n) :
    expectation (iidPMF (judgmentLaw P J k) N)
        (fun sample => (judgedDefaultEstimate J N k i sample - defaultBehavior P B i) ^ 2) =
      expectation P (fun y => judgeBias B J y i) ^ 2 +
        covariance P (fun y => judgeMean J y i) (fun y => judgeMean J y i) / N +
        expectation P (fun y => judgeVariance J y i) / (N * k) := by
  have hvar := covariance_judgedDefaultEstimate P J hN hk i
  have hmean := expectation_judgedDefaultEstimate P B J hN hk i
  rw [covariance_self_eq, hmean] at hvar
  rw [expectation_sq_sub, hmean]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp at hvar ⊢
  linarith

/-- **The judge bias is an error floor.** For every `N ≥ 1` and `k ≥ 1` the mean squared error of
the judged estimate is at least `E[b]²`. -/
theorem bias_sq_le_meanSqError (P : PMF Y) (B : BehaviorCharacterization Y n) (J : Judge Y S n)
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (i : Fin n) :
    expectation P (fun y => judgeBias B J y i) ^ 2 ≤
      expectation (iidPMF (judgmentLaw P J k) N)
        (fun sample => (judgedDefaultEstimate J N k i sample - defaultBehavior P B i) ^ 2) := by
  rw [meanSqError_judgedDefaultEstimate P B J hN hk i]
  have hm : 0 ≤ covariance P (fun y => judgeMean J y i) (fun y => judgeMean J y i) :=
    expectation_nonneg' P fun y => mul_self_nonneg _
  have hv : 0 ≤ expectation P (fun y => judgeVariance J y i) :=
    expectation_nonneg' P fun y => expectation_nonneg' _ fun s => mul_self_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 := div_nonneg hm hN0
  have h2 := div_nonneg hv (mul_nonneg hN0 hk0)
  linarith

/-- **More responses do not remove the judge bias.** For fixed `k ≥ 1`, the mean squared error of
the judged estimate tends to `E[b]²` as the number of responses `N` grows. -/
theorem tendsto_meanSqError_judgedDefaultEstimate (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    Tendsto (fun N : ℕ => expectation (iidPMF (judgmentLaw P J k) N)
        (fun sample => (judgedDefaultEstimate J N k i sample - defaultBehavior P B i) ^ 2))
      atTop (𝓝 (expectation P (fun y => judgeBias B J y i) ^ 2)) := by
  set c := covariance P (fun y => judgeMean J y i) (fun y => judgeMean J y i) +
    expectation P (fun y => judgeVariance J y i) / k
  have hform : ∀ᶠ N : ℕ in atTop, expectation P (fun y => judgeBias B J y i) ^ 2 + c / N =
      expectation (iidPMF (judgmentLaw P J k) N)
        (fun sample => (judgedDefaultEstimate J N k i sample - defaultBehavior P B i) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [meanSqError_judgedDefaultEstimate P B J hN hk i]
    simp only [c]
    ring
  have hlim : Tendsto (fun N : ℕ => expectation P (fun y => judgeBias B J y i) ^ 2 + c / N)
      atTop (𝓝 (expectation P (fun y => judgeBias B J y i) ^ 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [add_zero] at hlim
  exact hlim.congr' hform

/-! ### A corrected estimate of the mean squared deviance -/

/-- **The vector of averaged judgments** of one response, all axes at once. -/
noncomputable def averagedJudgmentVec (J : Judge Y S n) (k : ℕ) (ss : Fin k → S) : Fin n → ℝ :=
  fun i => averagedJudgment J k i ss

/-- **The corrected estimate of the mean squared deviance.** Take the pairwise U-statistic of
the averaged judgments over the `N` responses. Subtract `1/k` times the average, over responses,
of the U-statistic of each response's own `k` judgments. The subtracted term estimates the judge
variance left in an average of `k` judgments. -/
noncomputable def correctedMeanSqDeviance (J : Judge Y S n) (N k : ℕ) :
    (Fin N → Fin k → S) → ℝ :=
  fun sample => pairUStatistic (averagedJudgmentVec J k) N sample -
    (1 / k) * sampleAverage (pairUStatistic J.value k) N sample

/-- The spread of the averaged judgments is the spread of the judge means plus the mean judge
variance over `k`. -/
theorem meanSqDevianceOf_averagedJudgmentVec (P : PMF Y) (J : Judge Y S n) {k : ℕ}
    (hk : 1 ≤ k) :
    meanSqDevianceOf (judgmentLaw P J k) (averagedJudgmentVec J k) =
      meanSqDevianceOf P (judgeMean J) +
        (∑ i, expectation P (fun y => judgeVariance J y i)) / n / k := by
  rw [meanSqDevianceOf_eq_sum_covariance, meanSqDevianceOf_eq_sum_covariance]
  simp only [averagedJudgmentVec, covariance_averagedJudgment P J hk]
  rw [sum_add_distrib, add_div, ← sum_div]
  ring

/-- **The corrected estimate is unbiased for the spread of the judge means** (our addition to
Section 4.2.2). For `N ≥ 2` responses and `k ≥ 2` judgments each, its mean is the mean squared
deviance of the judge means, `E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ])`. The judge variance is
removed exactly. The bias term remains. -/
theorem expectation_correctedMeanSqDeviance (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) {N k : ℕ} (hN : 2 ≤ N) (hk : 2 ≤ k) :
    expectation (iidPMF (judgmentLaw P J k) N) (correctedMeanSqDeviance J N k) =
        meanSqDevianceOf P (judgeMean J) ∧
      meanSqDevianceOf P (judgeMean J) = meanSqDeviance P B +
        (∑ i, (covariance P (fun y => judgeBias B J y i) (fun y => judgeBias B J y i) +
          2 * covariance P (fun y => B.score y i) (fun y => judgeBias B J y i))) / n := by
  refine ⟨?_, meanSqDevianceOf_judgeMean_eq P B J⟩
  have hwithin : expectation (iidPMF (judgmentLaw P J k) N)
      (sampleAverage (pairUStatistic J.value k) N) =
        (∑ i, expectation P (fun y => judgeVariance J y i)) / n := by
    rw [expectation_sampleAverage _ _ (by omega), judgmentLaw, expectation_bind]
    simp only [expectation_pairUStatistic _ _ hk, meanSqDevianceOf_eq_sum_covariance]
    have h : (fun y => (∑ i, covariance (J.kernel y) (fun s => J.value s i)
        (fun s => J.value s i)) / (n : ℝ)) = fun y => (n : ℝ)⁻¹ * ∑ i, judgeVariance J y i :=
      funext fun y => by rw [div_eq_inv_mul]; rfl
    rw [h, expectation_const_mul, expectation_sum_fin, inv_mul_eq_div]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold correctedMeanSqDeviance
  rw [expectation_sub', expectation_const_mul, hwithin,
    expectation_pairUStatistic _ _ hN, meanSqDevianceOf_averagedJudgmentVec P J (by omega)]
  field_simp
  ring

/-- **For an unbiased judge the corrected estimate is unbiased for `E[∂²]`.** -/
theorem expectation_correctedMeanSqDeviance_of_unbiased (P : PMF Y)
    (B : BehaviorCharacterization Y n) (J : Judge Y S n) (h0 : ∀ y i, judgeBias B J y i = 0)
    {N k : ℕ} (hN : 2 ≤ N) (hk : 2 ≤ k) :
    expectation (iidPMF (judgmentLaw P J k) N) (correctedMeanSqDeviance J N k) =
      meanSqDeviance P B := by
  obtain ⟨h1, h2⟩ := expectation_correctedMeanSqDeviance P B J hN hk
  have hb : ∀ i, (fun y => judgeBias B J y i) = fun _ => (0 : ℝ) := fun i =>
    funext fun y => h0 y i
  rw [h1, h2]
  simp only [hb, covariance_const_right, mul_zero, add_zero, sum_const_zero, zero_div]

/-- **Sanity check: the correction matters.** Judge the even split with the unbiased noise
`±1/2` (`halfNoise`), two responses and two judgments each. The naive U-statistic of the averaged
judgments has mean `1/4 + 1/8 = 3/8`. The corrected estimate has mean `1/4 = E[∂²]`. -/
theorem correction_example :
    expectation (iidPMF (judgmentLaw (uniformResponses Bool)
        (additiveJudge evenSplit 0 fun _ => halfNoise) 2) 2)
        (pairUStatistic (averagedJudgmentVec (additiveJudge evenSplit 0 fun _ => halfNoise) 2) 2) =
        3 / 8 ∧
      expectation (iidPMF (judgmentLaw (uniformResponses Bool)
        (additiveJudge evenSplit 0 fun _ => halfNoise) 2) 2)
        (correctedMeanSqDeviance (additiveJudge evenSplit 0 fun _ => halfNoise) 2 2) = 1 / 4 := by
  have hb : ∀ y i, judgeBias evenSplit (additiveJudge evenSplit 0 fun _ => halfNoise) y i = 0 :=
    fun y i => by rw [judgeBias_additiveJudge]; rfl
  have hmean : meanSqDevianceOf (uniformResponses Bool)
      (judgeMean (additiveJudge evenSplit 0 fun _ => halfNoise)) = 1 / 4 := by
    rw [meanSqDevianceOf_judgeMean_eq _ evenSplit, split_meanSqDeviance]
    simp only [hb, covariance_const_right, mul_zero, add_zero, sum_const_zero, zero_div]
  refine ⟨?_, ?_⟩
  · rw [expectation_pairUStatistic _ _ le_rfl, meanSqDevianceOf_averagedJudgmentVec _ _ one_le_two,
      hmean]
    simp only [judgeVariance_additiveJudge, halfNoise_variance, expectation_const,
      Fin.sum_univ_one, Fin.isValue]
    norm_num
  · rw [expectation_correctedMeanSqDeviance_of_unbiased _ evenSplit _ hb le_rfl le_rfl,
      split_meanSqDeviance]

end LeanInterp.Homogenization
