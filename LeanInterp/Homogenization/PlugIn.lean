import LeanInterp.Homogenization.Examples

/-!
# The plug-in estimate of the expected deviance is biased (Section 4.2.2)

Section 4.2.2 says "the expected deviance and its variance are estimated analogously over the same
`N` trajectories". The deviance `∂(y | x_p)` is measured from the default behavior `⟨B⟩(x_p)`,
which the sampler does not know. The natural estimate measures each sampled response from the
**sample mean** instead, and averages. That estimate is biased.

We prove it for a binary axis with default `μ` and `N = 2` independent draws. The plug-in
estimate has mean `μ (1 − μ)`. The true expected deviance is `2 μ (1 − μ)` (Appendix B.3.1). So
the plug-in estimate is half of the truth, which is the factor `1 − 1/N` at `N = 2`. At the fair
coin `μ = 1/2` the plug-in mean is `1/4` and the truth is `1/2`.

The paper's unbiasedness claim is about the default behavior (Eq. 9), and that is correct
(`Bridges/HomogenizationEstimator.lean`). Our reading of the sentence on the deviance is that it
needs a correction such as Bessel's, or a split sample: one half estimates the default and the
other half scores deviance from it.

The general factor `1 − 1/N` for every `N` is not proved here.

## Main declarations

* `bernoulliWeights`, `bernoulliPMF`: a coin with `P(1) = μ`.
* `plugInDeviance`: the plug-in estimate on two draws.
* `plugInDeviance_expectation`: its mean is `μ (1 − μ)`.
* `plugIn_biased`: the plug-in mean is half of `expectedDeviance`, strictly smaller when
  `0 < μ < 1`.
* `plugIn_fair_coin`: `1/4` against `1/2`.
-/

namespace LeanInterp.Homogenization

open Finset

/-- The weights of a coin that shows `1` with probability `μ`. -/
def bernoulliWeights (μ : ℝ) (b : Bool) : ℝ := if b then μ else 1 - μ

/-- The Bernoulli weights form a probability vector when `0 ≤ μ ≤ 1`. -/
theorem bernoulliWeights_isProbabilityVector {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    IsProbabilityVector (bernoulliWeights μ) :=
  ⟨fun b => by cases b <;> simp [bernoulliWeights, h0, h1], by
    simp [bernoulliWeights]⟩

/-- The coin with `P(1) = μ` as a `PMF` on `Bool`. -/
noncomputable def bernoulliPMF {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : PMF Bool :=
  (bernoulliWeights_isProbabilityVector h0 h1).toPMF

/-- The default behavior of the binary axis `evenSplit` under the coin `P(1) = μ` is `μ`. -/
theorem bernoulliPMF_default {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    defaultBehavior (bernoulliPMF h0 h1) evenSplit 0 = μ := by
  simp [defaultBehavior, expectation_eq_sum, bernoulliPMF,
    IsProbabilityVector.toPMF_toReal, bernoulliWeights, evenSplit]

/-- **The plug-in deviance of two draws.** Measure each draw from the sample mean of the two
draws, and average the two deviances. -/
noncomputable def plugInDeviance (a b : Bool) : ℝ :=
  (deviance evenSplit (fun _ => (evenSplit.score a 0 + evenSplit.score b 0) / 2) a +
    deviance evenSplit (fun _ => (evenSplit.score a 0 + evenSplit.score b 0) / 2) b) / 2

/-- **The mean of the plug-in estimate** over two independent draws of the coin: `μ (1 − μ)`. -/
theorem plugInDeviance_expectation (μ : ℝ) :
    ∑ a, ∑ b, bernoulliWeights μ a * bernoulliWeights μ b * plugInDeviance a b =
      μ * (1 - μ) := by
  simp only [Fintype.sum_bool, plugInDeviance, deviance_one_axis, bernoulliWeights, evenSplit]
  norm_num [abs_of_nonneg, abs_of_nonpos]
  ring

/-- **The plug-in estimate is biased** (Section 4.2.2). Its mean is half of the true expected
deviance `2 μ (1 − μ)`, so it is strictly too small whenever `0 < μ < 1`. -/
theorem plugIn_biased {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    ∑ a, ∑ b, bernoulliWeights μ a * bernoulliWeights μ b * plugInDeviance a b =
        expectedDeviance (bernoulliPMF h0.le h1.le) evenSplit / 2 ∧
      ∑ a, ∑ b, bernoulliWeights μ a * bernoulliWeights μ b * plugInDeviance a b <
        expectedDeviance (bernoulliPMF h0.le h1.le) evenSplit := by
  have hE : expectedDeviance (bernoulliPMF h0.le h1.le) evenSplit = 2 * μ * (1 - μ) := by
    rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
  rw [plugInDeviance_expectation, hE]
  have : 0 < μ * (1 - μ) := mul_pos h0 (by linarith)
  constructor <;> nlinarith

/-- **The fair coin** `μ = 1/2`: the plug-in estimate has mean `1/4`, the true expected deviance is
`1/2`. -/
theorem plugIn_fair_coin :
    ∑ a, ∑ b, bernoulliWeights (1 / 2) a * bernoulliWeights (1 / 2) b * plugInDeviance a b =
        1 / 4 ∧
      expectedDeviance (bernoulliPMF (μ := 1 / 2) (by norm_num) (by norm_num)) evenSplit =
        1 / 2 := by
  refine ⟨by rw [plugInDeviance_expectation]; norm_num, ?_⟩
  rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]; norm_num

end LeanInterp.Homogenization
