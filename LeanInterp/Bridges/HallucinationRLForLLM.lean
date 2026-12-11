import LeanInterp.Hallucination.ConfidenceTarget
import LeanInterp.RLForLLM.Gibbs

/-!
# Bridge: the KL-regularized optimum under the confidence-target reward

RLHF fine-tunes a reference policy `π_ref` to earn reward while staying close in KL divergence.
Its optimum is the Gibbs policy `π*(y) ∝ π_ref(y) exp(R(y) / β)` (`RLForLLM.Gibbs`). Here the
responses are `Option R`, an answer `some r` or the abstention `none`, and the reward is the
confidence-target score of Kalai et al. (`Hallucination.actionScore t q`), where `q r` is the
probability that `r` is correct. Abstaining scores `0`.

Two statements follow.

1. The Gibbs policy is the unique maximizer of the KL-regularized objective for this reward
   (`confidenceTarget_gibbs_optimum`, from the Gibbs variational principle).
2. Compared with the reference, the Gibbs policy shifts weight toward an answer `r` and away
   from abstaining exactly when `q r > t` (`gibbs_shifts_toward_answer_iff`). With `t = 0`, binary
   grading, it shifts toward every answer of positive confidence, so the optimum under binary
   grading never learns to abstain more than the reference does
   (`gibbs_binary_shifts_toward_answer`).

This is a statement about the optimum of the regularized objective, not about a training run.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Real (exp)
open RLForLLM

variable {R : Type*} [Fintype R]

/-- **The optimum under a confidence target.** For a positive reference policy on `Option R`
and `β > 0`, the Gibbs policy for the reward `actionScore t q` is a distribution, reaches the
best KL-regularized value `β ln Z`, and is the only distribution that does. -/
theorem confidenceTarget_gibbs_optimum (t : ℝ) (q : R → ℝ) {ref : Option R → ℝ}
    (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityVector (gibbsPolicy ref (actionScore t q) β) ∧
    (∀ π, IsProbabilityVector π →
      klRegularizedObjective ref (actionScore t q) β π ≤
        klRegularizedObjective ref (actionScore t q) β (gibbsPolicy ref (actionScore t q) β)) ∧
    (∀ π, IsProbabilityVector π →
      klRegularizedObjective ref (actionScore t q) β π =
        klRegularizedObjective ref (actionScore t q) β (gibbsPolicy ref (actionScore t q) β) →
        π = gibbsPolicy ref (actionScore t q) β) := by
  obtain ⟨h1, h2, h3, h4⟩ := gibbs_variational_principle (r := actionScore t q) href hpos hβ
  refine ⟨h1, fun π hπ => ?_, fun π hπ h => h4 π hπ ?_⟩
  · rw [h2]; exact h3 π hπ
  · rw [h]; exact h2

/-- **Cross-multiplied odds.** The Gibbs policy multiplies the odds of answering `r` over
abstaining by `exp(answerScore / β)` relative to the reference. -/
theorem gibbs_odds (t : ℝ) (q : R → ℝ) {ref : Option R → ℝ} (β : ℝ) (r : R) :
    gibbsPolicy ref (actionScore t q) β (some r) * ref none =
      gibbsPolicy ref (actionScore t q) β none * ref (some r) *
        exp (answerScore t (q r) / β) := by
  unfold gibbsPolicy
  simp only [actionScore, zero_div, Real.exp_zero, mul_one]
  ring

/-- **The optimum answers more than the reference exactly above the target.** For `0 ≤ t < 1`,
a positive reference and `β > 0`, the Gibbs policy puts relatively more weight on answering `r`
than on abstaining, compared with the reference, exactly when `q r > t`. -/
theorem gibbs_shifts_toward_answer_iff {t : ℝ} (ht : t < 1) (q : R → ℝ) {ref : Option R → ℝ}
    (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y) {β : ℝ} (hβ : 0 < β) (r : R) :
    gibbsPolicy ref (actionScore t q) β none * ref (some r) <
        gibbsPolicy ref (actionScore t q) β (some r) * ref none ↔ t < q r := by
  have hg : 0 < gibbsPolicy ref (actionScore t q) β none :=
    gibbsPolicy_pos _ _ href hpos none
  have hp : 0 < gibbsPolicy ref (actionScore t q) β none * ref (some r) := mul_pos hg (hpos _)
  rw [gibbs_odds t q β r]
  constructor
  · intro h
    have h1 : 1 < exp (answerScore t (q r) / β) := by
      by_contra hle
      push Not at hle
      nlinarith
    rw [Real.one_lt_exp_iff, div_pos_iff_of_pos_right hβ] at h1
    exact (answerScore_pos_iff ht _).1 h1
  · intro h
    have h1 : 0 < answerScore t (q r) := (answerScore_pos_iff ht _).2 h
    have : 1 < exp (answerScore t (q r) / β) := Real.one_lt_exp_iff.2 (div_pos h1 hβ)
    nlinarith

/-- **Under binary grading, every positive-confidence answer gains weight over abstaining.**
With target `t = 0`, the Gibbs optimum shifts toward answering `r` whenever `q r > 0`. -/
theorem gibbs_binary_shifts_toward_answer (q : R → ℝ) {ref : Option R → ℝ}
    (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y) {β : ℝ} (hβ : 0 < β) (r : R)
    (hq : 0 < q r) :
    gibbsPolicy ref (actionScore 0 q) β none * ref (some r) <
        gibbsPolicy ref (actionScore 0 q) β (some r) * ref none :=
  (gibbs_shifts_toward_answer_iff (by norm_num) q href hpos hβ r).2 hq

end LeanInterp.Hallucination

end
