import LeanInterp.Homogenization.MeasurementNoiseMean

/-!
# A judge as a channel: bias, noise and the measured deviance (Section 4.2.2, Appendix E)

The paper scores every response with LLM judges (Appendix E). On most axes each judge answers
with a verdict `0` or `1`, and the score of a response is the share of judges that said yes. So a
judge is a random map from responses to scores. We model it as a **channel** (a Markov kernel):
each response `y` gives a finite distribution `kernel y` over judge outputs `s`, and each output
carries a score vector `value s`.

Notation. `P` is the model's law over a finite set of responses `y`. `B(y) ∈ [0, 1]ⁿ` is the true
score of `y` on `n` axes. The **default behavior** `μ = E[B]` is the mean score. The **deviance**
`∂(y)` is the root mean square distance from `B(y)` to `μ` over the `n` axes, so the mean squared
deviance is `E[∂²] = (1/n) ∑ᵢ Var[Bᵢ]` (`meanSqDeviance`). `meanSqDevianceOf` is the same
quantity for any real score function, and `meanVec` its mean. `Var[f]` is written
`covariance P f f`. A tilde marks a quantity computed from judge scores instead of true scores.

Three summaries of a judge describe its error at a response `y` on axis `i`.

* The **judge mean** `m_i(y)`: the mean score the judge gives `y`.
* The **judge bias** `b_i(y) = m_i(y) − B_i(y)`: how far that mean lies from the true score. It
  may depend on the response. A bias that is the same for every response is **constant**.
* The **judge variance** `v_i(y)`: the variance of the judge's score around its mean at `y`.

The **judged law** is the law of the judge's output when the response is drawn from `P`. The
**judged default** and the **judged mean squared deviance** are the default behavior and `E[∂²]`
computed from judge outputs. We prove the following.

* **The default shifts by the mean bias:** `μ̃ = μ + E[b]` (`judgedDefault_eq`).
* **An exact identity for `E[∂̃²]`** (`judgedMeanSqDeviance_eq`):
  `E[∂̃²] = E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ] + E[vᵢ])`.
  It rests on the law of total variance for a channel (`covariance_bind_self`).
* **A constant bias cancels in the deviance** (`judgedMeanSqDeviance_of_constBias`). Only the
  judge variance remains. The default still moves by the bias.
* **Additive noise with response-dependent bias and variance** is one kind of judge
  (`additiveJudge`). Its bias is `b` and its variance is the noise variance at each response.
  With no bias and the same noise at every response it is the model of `MeasurementNoise.lean`
  (`additiveJudge_recovers_observed`).
* A **deterministic judge** gives each response `y` its own fixed score `g y`
  (`deterministicJudge`). It has
  no variance, and its `E[∂̃²]` is the mean squared deviance of the scores it gives.

`JudgeErrorExamples.lean` shows that the bias term `Var[b] + 2 Cov[B, b]` takes both signs, so a
judge can hide homogenization or invent it.

## Main declarations

* `Judge`, `judgedLaw`, `judgeMean`, `judgeBias`, `judgeVariance`, `judgedDefault`,
  `judgedMeanSqDeviance`.
* `covariance_bind_self`, `covariance_add_self`, `covariance_const_right`.
* `judgedDefault_eq`, `judgedMeanSqDeviance_eq_total`, `meanSqDevianceOf_judgeMean_eq`,
  `judgedMeanSqDeviance_eq`,
  `judgedMeanSqDeviance_of_constBias`, `judgedMeanSqDeviance_of_unbiased`.
* `deterministicJudge`, `judgedMeanSqDeviance_deterministic`.
* `additiveJudge`, `judgeBias_additiveJudge`, `judgeVariance_additiveJudge`,
  `judgedMeanSqDeviance_additiveJudge`, `additiveJudge_recovers_observed`.
-/

namespace LeanInterp.Homogenization

open Finset LeanInterp.DStoch

universe u

/-! ### Laws of variance -/

section Variance

/-- **The law of total variance for a channel.** Draw `x` from `p`, then `s` from `k x`. The
variance of `f b` is the mean of the variances given `a`, plus the variance of the means given
`a`. -/
theorem covariance_bind_self {α β : Type*} [Finite α] [Finite β] (p : PMF α) (k : α → PMF β)
    (f : β → ℝ) :
    covariance (p.bind k) f f =
      expectation p (fun x => covariance (k x) f f) +
        covariance p (fun x => expectation (k x) f) (fun x => expectation (k x) f) := by
  simp only [covariance_self_eq, expectation_bind]
  rw [expectation_sub']
  ring

variable {Y : Type*} [Finite Y]

/-- **The variance of a sum.** `Var[f + g] = Var[f] + 2 Cov[f, g] + Var[g]`. -/
theorem covariance_add_self (P : PMF Y) (f g : Y → ℝ) :
    covariance P (fun y => f y + g y) (fun y => f y + g y) =
      covariance P f f + 2 * covariance P f g + covariance P g g := by
  have hsq : (fun y => (f y + g y) * (f y + g y)) =
      fun y => (f y * f y + 2 * (f y * g y)) + g y * g y := funext fun y => by ring
  simp only [covariance_eq_sub]
  rw [hsq, expectation_add', expectation_add', expectation_const_mul, expectation_add']
  ring

omit [Finite Y] in
/-- **A constant is uncorrelated with everything.** -/
theorem covariance_const_right (P : PMF Y) (f : Y → ℝ) (c : ℝ) :
    covariance P f (fun _ => c) = 0 := by
  simp [covariance, expectation_const]

end Variance

/-! ### Judges -/

/-- **A judge** on `n` axes, as a channel. Each response `y` gives a distribution `kernel y` over
judge outputs, and the output `s` scores the response with the vector `value s`. Appendix E's
judges answer each axis with a verdict `0` or `1`. The scores here are any real vectors, so the
same structure covers noisy, clipped and thresholded judges. -/
structure Judge (Y S : Type*) (n : ℕ) where
  /-- The distribution of the judge's output for the response `y`. -/
  kernel : Y → PMF S
  /-- The score vector the judge reports with the output `s`. -/
  value : S → Fin n → ℝ

variable {Y S : Type*} {n : ℕ}

/-- **The judged law**: the law of the judge's output when the response is drawn from `P`. -/
noncomputable def judgedLaw (P : PMF Y) (J : Judge Y S n) : PMF S :=
  P.bind J.kernel

/-- **The judge mean** `m_i(y)`: the mean score the judge gives the response `y` on axis `i`. -/
noncomputable def judgeMean (J : Judge Y S n) (y : Y) (i : Fin n) : ℝ :=
  expectation (J.kernel y) fun s => J.value s i

/-- **The judge bias** `b_i(y) = m_i(y) − B_i(y)`: how far the judge's mean score of `y` lies
from the true score. It may depend on the response. -/
noncomputable def judgeBias (B : BehaviorCharacterization Y n) (J : Judge Y S n) (y : Y)
    (i : Fin n) : ℝ :=
  judgeMean J y i - B.score y i

/-- **The judge variance** `v_i(y)`: the variance of the judge's score of `y` on axis `i`. -/
noncomputable def judgeVariance (J : Judge Y S n) (y : Y) (i : Fin n) : ℝ :=
  covariance (J.kernel y) (fun s => J.value s i) (fun s => J.value s i)

/-- **The judged default** `μ̃`: the mean judge score when the response is drawn from `P`. -/
noncomputable def judgedDefault (P : PMF Y) (J : Judge Y S n) : Fin n → ℝ :=
  meanVec (judgedLaw P J) J.value

/-- **The judged mean squared deviance** `E[∂̃²]`: the mean squared deviance of the judge scores,
each measured from the judged default. This is what an evaluation that trusts the judge reports
as `E[∂²]`. -/
noncomputable def judgedMeanSqDeviance (P : PMF Y) (J : Judge Y S n) : ℝ :=
  meanSqDevianceOf (judgedLaw P J) J.value

/-- The judge mean is the true score plus the judge bias. -/
theorem judgeMean_eq_add (B : BehaviorCharacterization Y n) (J : Judge Y S n) (y : Y)
    (i : Fin n) : judgeMean J y i = B.score y i + judgeBias B J y i := by
  rw [judgeBias]
  ring

/-! ### Deterministic judges -/

/-- **A deterministic judge** gives the response `y` the fixed score `g y`. A judge at
temperature `0` that reads the response the same way every time is of this kind. -/
noncomputable def deterministicJudge (g : Y → Fin n → ℝ) : Judge Y Y n where
  kernel := PMF.pure
  value := g

/-- A deterministic judge has no variance and its mean is its score. -/
theorem deterministicJudge_mean_variance (g : Y → Fin n → ℝ) (y : Y) (i : Fin n) :
    judgeMean (deterministicJudge g) y i = g y i ∧
      judgeVariance (deterministicJudge g) y i = 0 :=
  ⟨expectation_pure y _, covariance_pure y _ _⟩

/-- **The judged `E[∂̃²]` of a deterministic judge** is the mean squared deviance of the scores
it gives. -/
theorem judgedMeanSqDeviance_deterministic (P : PMF Y) (g : Y → Fin n → ℝ) :
    judgedMeanSqDeviance P (deterministicJudge g) = meanSqDevianceOf P g := by
  simp only [judgedMeanSqDeviance, judgedLaw, deterministicJudge, PMF.bind_pure]

variable [Finite Y] [Finite S]

/-- **The judged default is the true default plus the mean bias**: `μ̃ᵢ = μᵢ + E[bᵢ]`. -/
theorem judgedDefault_eq (P : PMF Y) (B : BehaviorCharacterization Y n) (J : Judge Y S n)
    (i : Fin n) :
    judgedDefault P J i = defaultBehavior P B i + expectation P (fun y => judgeBias B J y i) := by
  have hmean : (fun y => expectation (J.kernel y) fun s => J.value s i) =
      fun y => B.score y i + judgeBias B J y i := funext fun y => judgeMean_eq_add B J y i
  simp only [judgedDefault, meanVec, judgedLaw, expectation_bind]
  rw [hmean, expectation_add']
  rfl

/-- **The judged `E[∂̃²]` splits into the spread of the judge means and the judge variance.** It is
the mean squared deviance of the judge means plus the mean judge variance `(1/n) ∑ᵢ E[vᵢ]`. -/
theorem judgedMeanSqDeviance_eq_total (P : PMF Y) (J : Judge Y S n) :
    judgedMeanSqDeviance P J = meanSqDevianceOf P (judgeMean J) +
      (∑ i, expectation P (fun y => judgeVariance J y i)) / n := by
  simp only [judgedMeanSqDeviance, judgedLaw, meanSqDevianceOf_eq_sum_covariance,
    covariance_bind_self]
  rw [sum_add_distrib, add_div, add_comm]
  rfl

omit [Finite S] in
/-- **The spread of the judge means.** The mean squared deviance of the judge means is
`E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ])`. A corrected estimator that removes the judge
variance (`JudgeErrorConvergence.lean`) has this value as its mean. -/
theorem meanSqDevianceOf_judgeMean_eq (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) :
    meanSqDevianceOf P (judgeMean J) = meanSqDeviance P B +
      (∑ i, (covariance P (fun y => judgeBias B J y i) (fun y => judgeBias B J y i) +
        2 * covariance P (fun y => B.score y i) (fun y => judgeBias B J y i))) / n := by
  have hm : ∀ i, covariance P (fun y => judgeMean J y i) (fun y => judgeMean J y i) =
      covariance P (fun y => B.score y i) (fun y => B.score y i) +
        2 * covariance P (fun y => B.score y i) (fun y => judgeBias B J y i) +
        covariance P (fun y => judgeBias B J y i) (fun y => judgeBias B J y i) := fun i => by
    simp only [judgeMean_eq_add B J _ i]
    exact covariance_add_self P _ _
  rw [meanSqDeviance_eq_meanSqDevianceOf, meanSqDevianceOf_eq_sum_covariance,
    meanSqDevianceOf_eq_sum_covariance, ← add_div, ← sum_add_distrib]
  refine congrArg (· / (n : ℝ)) (sum_congr rfl fun i _ => ?_)
  rw [hm]
  ring

/-- **The exact effect of a judge on `E[∂²]`** (our addition to Section 4.2.2).
`E[∂̃²] = E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ] + E[vᵢ])`. The response-dependent bias adds
`Var[b] + 2 Cov[B, b]`. `JudgeErrorExamples.lean` shows that this term takes both signs. The judge
variance adds its mean `E[v]`, which is nonnegative. -/
theorem judgedMeanSqDeviance_eq (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) :
    judgedMeanSqDeviance P J = meanSqDeviance P B +
      (∑ i, (covariance P (fun y => judgeBias B J y i) (fun y => judgeBias B J y i) +
        2 * covariance P (fun y => B.score y i) (fun y => judgeBias B J y i) +
        expectation P (fun y => judgeVariance J y i))) / n := by
  rw [judgedMeanSqDeviance_eq_total, meanSqDevianceOf_judgeMean_eq P B J, add_assoc, ← add_div,
    ← sum_add_distrib]

/-- **A constant bias cancels in the deviance.** If the bias on axis `i` is `cᵢ` for every
response, then `E[∂̃²] = E[∂²] + (1/n) ∑ᵢ E[vᵢ]` and the judged default is `μ + c`. -/
theorem judgedMeanSqDeviance_of_constBias (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) (c : Fin n → ℝ) (hc : ∀ y i, judgeBias B J y i = c i) :
    judgedMeanSqDeviance P J = meanSqDeviance P B +
        (∑ i, expectation P (fun y => judgeVariance J y i)) / n ∧
      judgedDefault P J = fun i => defaultBehavior P B i + c i := by
  have hb : ∀ i, (fun y => judgeBias B J y i) = fun _ => c i := fun i => funext fun y => hc y i
  refine ⟨?_, funext fun i => ?_⟩
  · rw [judgedMeanSqDeviance_eq P B J]
    simp only [hb, covariance_const_right, mul_zero, zero_add]
  · rw [judgedDefault_eq P B J, hb, expectation_const]

/-- **An unbiased judge only adds its variance**: `E[∂̃²] = E[∂²] + (1/n) ∑ᵢ E[vᵢ]`. -/
theorem judgedMeanSqDeviance_of_unbiased (P : PMF Y) (B : BehaviorCharacterization Y n)
    (J : Judge Y S n) (h0 : ∀ y i, judgeBias B J y i = 0) :
    judgedMeanSqDeviance P J = meanSqDeviance P B +
      (∑ i, expectation P (fun y => judgeVariance J y i)) / n :=
  (judgedMeanSqDeviance_of_constBias P B J 0 h0).1

/-! ### Additive noise with a response-dependent bias -/

section Additive

variable {Y E : Type u} [Finite Y] [Finite E]

/-- The expectation under a pushforward is the expectation of the composite. -/
theorem expectation_pmf_map {α β : Type*} [Finite α] [Finite β] (p : PMF α) (f : α → β)
    (g : β → ℝ) : expectation (p.map f) g = expectation p (fun a => g (f a)) := by
  rw [← PMF.bind_pure_comp, expectation_bind]
  simp only [Function.comp_apply, expectation_pure]

omit [Finite Y] [Finite E] in
/-- **The additive judge**. At the response `y` it reports
`B(y) + b(y) + ε_y`, where `b(y)` is a systematic bias and the noise `ε_y` has mean zero. Both the
bias and the noise law may depend on the response. -/
noncomputable def additiveJudge (B : BehaviorCharacterization Y n) (b : Y → Fin n → ℝ)
    (ε : Y → JudgeNoise E n) : Judge Y (Y × E) n where
  kernel y := (ε y).law.map (Prod.mk y)
  value p i := B.score p.1 i + b p.1 i + (ε p.1).noise p.2 i

/-- **The additive judge has bias `b`.** Its mean at `y` is `B(y) + b(y)`. -/
theorem judgeBias_additiveJudge (B : BehaviorCharacterization Y n) (b : Y → Fin n → ℝ)
    (ε : Y → JudgeNoise E n) (y : Y) (i : Fin n) :
    judgeBias B (additiveJudge B b ε) y i = b y i := by
  simp only [judgeBias, judgeMean, additiveJudge, expectation_pmf_map, expectation_const_add,
    (ε y).mean_zero]
  ring

/-- **The additive judge has variance `σᵢ²(y)`**, the noise variance at the response `y`. -/
theorem judgeVariance_additiveJudge (B : BehaviorCharacterization Y n) (b : Y → Fin n → ℝ)
    (ε : Y → JudgeNoise E n) (y : Y) (i : Fin n) :
    judgeVariance (additiveJudge B b ε) y i = noiseVariance (ε y) i := by
  simp only [judgeVariance, additiveJudge, covariance_self_eq, expectation_pmf_map,
    expectation_const_add, expectation_const_add_sq, (ε y).mean_zero, noiseVariance]
  ring

/-- **The exact identity for additive noise**. With bias `b(y)` and noise variance
`σᵢ²(y)`, `E[∂̃²] = E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ] + E[σᵢ²])`. -/
theorem judgedMeanSqDeviance_additiveJudge (P : PMF Y) (B : BehaviorCharacterization Y n)
    (b : Y → Fin n → ℝ) (ε : Y → JudgeNoise E n) :
    judgedMeanSqDeviance P (additiveJudge B b ε) = meanSqDeviance P B +
      (∑ i, (covariance P (fun y => b y i) (fun y => b y i) +
        2 * covariance P (fun y => B.score y i) (fun y => b y i) +
        expectation P (fun y => noiseVariance (ε y) i))) / n := by
  rw [judgedMeanSqDeviance_eq P B]
  simp only [judgeBias_additiveJudge, judgeVariance_additiveJudge]

/-- **The noise model of `MeasurementNoise.lean` is the unbiased additive judge with the same
noise at every response.** Its judged `E[∂̃²]` is `observedMeanSqDeviance`, which
`observedMeanSqDeviance_eq` evaluates to `E[∂²] + (1/n) ∑ᵢ σᵢ²`. -/
theorem additiveJudge_recovers_observed (P : PMF Y) (B : BehaviorCharacterization Y n)
    (ε : JudgeNoise E n) :
    judgedMeanSqDeviance P (additiveJudge B 0 fun _ => ε) = observedMeanSqDeviance P B ε := by
  rw [judgedMeanSqDeviance_additiveJudge, observedMeanSqDeviance_eq]
  simp only [Pi.zero_apply, covariance_const_right, mul_zero, zero_add, expectation_const]

end Additive

end LeanInterp.Homogenization
