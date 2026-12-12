import LeanInterp.Homogenization.JudgeError

/-!
# A judge can hide or invent homogenization (Section 4.2.2, Appendix E)

`JudgeError.lean` proves `E[∂̃²] = E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ] + E[vᵢ])`. The
bias term `Var[b] + 2 Cov[B, b]` has no fixed sign. When the bias works against the true score,
it lowers the measured diversity. When it varies across responses with the same true score, it
raises it.
Every example below uses two equally likely responses and one axis.

* **The judge hides diversity** (`judge_hides_diversity`). A maximally diverse model
  (`E[∂²] = 1/4`) is judged by a judge that always says `1/2`. The judge reports `E[∂̃²] = 0`.
* **The judge invents diversity** (`judge_invents_diversity`). A fully homogenized model
  (`E[∂²] = 0`) is judged by a judge that says `0` to one response and `1` to the other. The judge
  reports `E[∂̃²] = 1/4`.
* **A thresholding judge reverses the ranking** (`threshold_judge_reverses`). A judge that says `1`
  exactly when the true score is at least `1/2`, with no noise at all, ranks two models in the
  opposite order of their true `E[∂²]`.
* **Clipping is a response-dependent bias** (`clippedJudge_decomposition`). The clipped judge of
  `MeasurementNoise.lean` has bias `1/4 − B/2` and variance `1/16`. The identity then gives the
  observed `1/8` exactly, which explains `clipped_identity_fails`.

## Main declarations

* `constHalfPair`, `scoredPair`, `thresholdJudge`, `clippedJudge`.
* `judge_hides_diversity`, `judge_invents_diversity`, `threshold_judge_reverses`.
* `judgedLaw_clippedJudge`, `clippedJudge_bias`, `clippedJudge_variance`,
  `clippedJudge_decomposition`.
-/

namespace LeanInterp.Homogenization

open Finset LeanInterp.DStoch

/-! ### One-axis models on two responses -/

/-- The mean squared deviance of a one-axis score under two equally likely responses is
`((s(1) − s(0))/2)²`. -/
theorem meanSqDevianceOf_uniform_bool (s : Bool → Fin 1 → ℝ) :
    meanSqDevianceOf (uniformResponses Bool) s = ((s true 0 - s false 0) / 2) ^ 2 := by
  simp only [meanSqDevianceOf_eq_sum_covariance, covariance_self_eq, Fin.sum_univ_one,
    expectation_uniformResponses, Fintype.sum_bool, Fintype.card_bool]
  push_cast
  ring

/-- **Two responses with true scores `a` (for `false`) and `b` (for `true`).** -/
noncomputable def scoredPair {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : BehaviorCharacterization Bool 1 where
  score y _ := if y then b else a
  score_mem y _ := by cases y <;> simpa

/-- **A fully homogenized pair**: both responses score `1/2`. -/
noncomputable def constHalfPair : BehaviorCharacterization Bool 1 :=
  scoredPair (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)

/-- The true `E[∂²]` of a scored pair under two equally likely responses is `((b − a)/2)²`. -/
theorem meanSqDeviance_scoredPair {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    meanSqDeviance (uniformResponses Bool) (scoredPair ha hb) = ((b - a) / 2) ^ 2 := by
  rw [meanSqDeviance_eq_meanSqDevianceOf, meanSqDevianceOf_uniform_bool]
  simp [scoredPair]

/-! ### Hiding and inventing diversity -/

/-- **A judge can hide diversity** (counterexample). The even split (`E[∂²] = 1/4`, the largest
value on one axis) is judged by the deterministic judge that always says `1/2`. Its bias
`1/2 − B` is perfectly anti-correlated with the true score, `Var[b] + 2 Cov[B, b] = −1/4`, and the
judge reports `E[∂̃²] = 0`: a maximally diverse model looks fully homogenized. -/
theorem judge_hides_diversity :
    meanSqDeviance (uniformResponses Bool) evenSplit = 1 / 4 ∧
      judgedMeanSqDeviance (uniformResponses Bool)
        (deterministicJudge (fun (_ : Bool) (_ : Fin 1) => (1 / 2 : ℝ))) = 0 := by
  refine ⟨split_meanSqDeviance, ?_⟩
  rw [judgedMeanSqDeviance_deterministic, meanSqDevianceOf_uniform_bool]
  norm_num

/-- **A judge can invent diversity** (counterexample). Both responses truly score `1/2`, so
`E[∂²] = 0`. The deterministic judge says `0` to one response and `1` to the other. Its bias
`±1/2` varies while the true score does not, and the judge reports `E[∂̃²] = 1/4`: a fully
homogenized model looks maximally diverse. -/
theorem judge_invents_diversity :
    meanSqDeviance (uniformResponses Bool) constHalfPair = 0 ∧
      judgedMeanSqDeviance (uniformResponses Bool)
        (deterministicJudge (fun (y : Bool) (_ : Fin 1) => if y then (1 : ℝ) else 0)) = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [constHalfPair, meanSqDeviance_scoredPair]
    norm_num
  · rw [judgedMeanSqDeviance_deterministic, meanSqDevianceOf_uniform_bool]
    norm_num

/-! ### A thresholding judge -/

/-- **The thresholding judge** with threshold `t`. It says `1` when the true score is at least
`t` and `0` otherwise, with no noise. A judge that turns a graded quality into a verdict acts like
this. -/
noncomputable def thresholdJudge {Y : Type*} (B : BehaviorCharacterization Y 1) (t : ℝ) :
    Judge Y Y 1 :=
  deterministicJudge fun y _ => if t ≤ B.score y 0 then 1 else 0

/-- **A noise-free thresholding judge reverses the ranking** (counterexample). Model A scores its
two responses `2/5` and `3/5`; model B scores them `3/5` and `9/10`. Model B is truly more diverse:
`E[∂²_A] = 1/100 < 9/400 = E[∂²_B]`. The judge with threshold `1/2` turns A into `0` and `1` and B
into `1` and `1`. It reports `E[∂̃²_A] = 1/4` and `E[∂̃²_B] = 0`. The threshold inflates the first
model twenty-five times and erases the second. -/
theorem threshold_judge_reverses :
    meanSqDeviance (uniformResponses Bool)
        (scoredPair (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num)) = 1 / 100 ∧
      meanSqDeviance (uniformResponses Bool)
        (scoredPair (a := 3 / 5) (b := 9 / 10) (by norm_num) (by norm_num)) = 9 / 400 ∧
      judgedMeanSqDeviance (uniformResponses Bool)
        (thresholdJudge (scoredPair (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num))
          (1 / 2)) = 1 / 4 ∧
      judgedMeanSqDeviance (uniformResponses Bool)
        (thresholdJudge (scoredPair (a := 3 / 5) (b := 9 / 10) (by norm_num) (by norm_num))
          (1 / 2)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [meanSqDeviance_scoredPair]
    norm_num
  · rw [meanSqDeviance_scoredPair]
    norm_num
  · rw [thresholdJudge, judgedMeanSqDeviance_deterministic, meanSqDevianceOf_uniform_bool]
    norm_num [scoredPair]
  · rw [thresholdJudge, judgedMeanSqDeviance_deterministic, meanSqDevianceOf_uniform_bool]
    norm_num [scoredPair]

/-! ### Clipping as a response-dependent bias -/

/-- **The clipped judge** of `MeasurementNoise.lean` as a channel: add the noise `±1/2` to the
even split and clip to `[0, 1]`. -/
noncomputable def clippedJudge : Judge Bool (Bool × Bool) 1 where
  kernel y := halfNoise.law.map (Prod.mk y)
  value := clippedScore evenSplit halfNoise

/-- The judged law of the clipped judge is the independent pair of response and noise used in
`clipped_identity_fails`. -/
theorem judgedLaw_clippedJudge :
    judgedLaw (uniformResponses Bool) clippedJudge =
      prodPMF (uniformResponses Bool) halfNoise.law := by
  simp only [judgedLaw, clippedJudge, prodPMF, ← PMF.bind_pure_comp]
  rfl

/-- **The clipped judge is biased toward the middle**: its bias is `1/4 − B/2`, which is `1/4` on
the response scored `0` and `−1/4` on the response scored `1`. -/
theorem clippedJudge_bias (y : Bool) :
    judgeBias evenSplit clippedJudge y 0 = 1 / 4 - evenSplit.score y 0 / 2 := by
  simp only [judgeBias, judgeMean, clippedJudge, expectation_pmf_map, clippedScore_split]
  simp only [halfNoise, expectation_uniformResponses, Fintype.sum_bool, evenSplit]
  cases y <;> norm_num

/-- **The clipped judge has variance `1/16`** at both responses. -/
theorem clippedJudge_variance (y : Bool) : judgeVariance clippedJudge y 0 = 1 / 16 := by
  simp only [judgeVariance, clippedJudge, covariance_self_eq, expectation_pmf_map,
    clippedScore_split]
  simp only [halfNoise, expectation_uniformResponses, Fintype.sum_bool]
  cases y <;> norm_num

/-- **Clipping explained by the exact identity.** Under the even split the clipped judge has
`Var[b] = 1/16`, `Cov[B, b] = −1/8` and `E[v] = 1/16`. The identity gives
`E[∂̃²] = 1/4 + 1/16 − 1/4 + 1/16 = 1/8`, the value of `clipped_identity_fails`. The earlier
prediction `1/2` assumed a bias of zero. -/
theorem clippedJudge_decomposition :
    covariance (uniformResponses Bool) (fun y => judgeBias evenSplit clippedJudge y 0)
        (fun y => judgeBias evenSplit clippedJudge y 0) = 1 / 16 ∧
      covariance (uniformResponses Bool) (fun y => evenSplit.score y 0)
        (fun y => judgeBias evenSplit clippedJudge y 0) = -1 / 8 ∧
      expectation (uniformResponses Bool) (fun y => judgeVariance clippedJudge y 0) = 1 / 16 ∧
      judgedMeanSqDeviance (uniformResponses Bool) clippedJudge = 1 / 8 := by
  have hb : (fun y => judgeBias evenSplit clippedJudge y 0) =
      fun y => 1 / 4 - evenSplit.score y 0 / 2 := funext clippedJudge_bias
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb]
    simp only [covariance, expectation_uniformResponses, Fintype.sum_bool, evenSplit]
    norm_num
  · rw [hb]
    simp only [covariance, expectation_uniformResponses, Fintype.sum_bool, evenSplit]
    norm_num
  · simp only [clippedJudge_variance, expectation_const]
  · rw [judgedMeanSqDeviance, judgedLaw_clippedJudge]
    exact clipped_identity_fails.1

end LeanInterp.Homogenization
