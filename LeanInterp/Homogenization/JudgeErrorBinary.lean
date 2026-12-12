import LeanInterp.Homogenization.JudgeError
import LeanInterp.Homogenization.MeasurementBinary

/-!
# A binary judge with misclassification rates (Section 4.2.2, Appendix E)

Appendix E's judges answer each axis question with a verdict `0` or `1`. On a binary axis the
true score is `0` or `1` too, and a judge errs in two ways. It says `1` when the truth is `0` with
probability `e₀` (a **false positive**), and says `0` when the truth is `1` with probability `e₁`
(a **false negative**). The rates depend only on the true score.

Write `p` for the true prevalence (the default behavior, the share of responses scoring `1`),
`p̃` for the observed prevalence (the share of yes verdicts, the judged default) and
`d = 1 − e₀ − e₁` for the **signal** of the judge. The expected deviance `E[∂]` is the mean
distance of a score from the default; on a binary axis it is `2 p (1 − p)`. We prove the
following.

* **The observed prevalence** is `p̃ = e₀ + d p` (`judgedDefault_binaryJudge`).
* **The observed expected deviance** is `E[∂̃] = 2 p̃ (1 − p̃)`
  (`judgedExpectedDeviance_binaryJudge`). On a binary axis the true value is `E[∂] = 2 p (1 − p)`,
  and the gap is `E[∂̃] − E[∂] = 2 (p̃ − p)(1 − p̃ − p)` (`judgedExpectedDeviance_sub_binary`).
* **A symmetric judge** (`e₀ = e₁ = e`) gives `E[∂̃] = d² E[∂] + (1 − d²)/2`
  (`judgedExpectedDeviance_symmetric`). Every model's `E[∂̃]` lies no farther from `1/2`, the
  largest possible `E[∂]` on a binary axis, than its `E[∂]`.
* **Correction (Rogan and Gladen, 1978, the epidemiological correction for misclassified
  prevalence).** If `d ≠ 0`, the corrected prevalence `p̂ = (p̃ − e₀)/d` equals `p`, and
  `2 p̂ (1 − p̂)` is the true `E[∂]` (`roganGladen_judgedDefault`, `corrected_expectedDeviance`).
* **An uninformative judge** (`e₀ + e₁ = 1`) gives the same verdict law for every model
  (`judgedLaw_uninformative`). A homogenized and a maximally diverse model then look the same
  (`uninformative_not_identifiable`).
* **A bound.** `|p̃ − p| ≤ max(e₀, e₁)`, and on a binary axis
  `|E[∂̃] − E[∂]| ≤ 2 max(e₀, e₁) ≤ 2 (e₀ + e₁)`
  (`abs_judgedExpectedDeviance_sub_le`). A homogenized model (`p = 0`) shows
  `E[∂̃] = 2 e₀ (1 − e₀)` (`judgedExpectedDeviance_homogenized`). When `e₀ ≥ e₁` and `e₀` is
  small this is close to the bound `2 e₀`.

## Main declarations

* `ErrorRates`, `verdictProb`, `binaryJudge`, `binaryJudge_errors`, `judgedExpectedDeviance`.
* `judgedDefault_binaryJudge`, `judgedExpectedDeviance_binaryJudge`,
  `judgedExpectedDeviance_sub_binary`, `judgedExpectedDeviance_symmetric`.
* `roganGladen`, `roganGladen_judgedDefault`, `corrected_expectedDeviance`.
* `judgedLaw_uninformative`, `uninformative_not_identifiable`.
* `abs_judgedDefault_sub_le`, `abs_judgedExpectedDeviance_sub_le`,
  `judgedExpectedDeviance_homogenized`.
* `exampleRates`, `exampleRates_sanity`: a non-degenerate pair of rates.
-/

namespace LeanInterp.Homogenization

open Finset

/-! ### Coins -/

/-- The expectation under a coin with `P(1) = μ` is `μ f(1) + (1 − μ) f(0)`. -/
theorem expectation_bernoulliPMF {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (f : Bool → ℝ) :
    expectation (bernoulliPMF h0 h1) f = μ * f true + (1 - μ) * f false := by
  simp [expectation_eq_sum, bernoulliPMF, IsProbabilityVector.toPMF_toReal, bernoulliWeights]

/-- Two coins with the same mean are the same distribution, whatever the proofs of the bounds. -/
theorem bernoulliPMF_congr {μ ν : ℝ} (h : μ = ν) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (h0' : 0 ≤ ν)
    (h1' : ν ≤ 1) : bernoulliPMF h0 h1 = bernoulliPMF h0' h1' := by
  subst h
  rfl

/-- The default behavior of the binary axis `evenSplit` under any law on `Bool` is the
probability of `true`, read off as an expectation. -/
theorem defaultBehavior_evenSplit (Q : PMF Bool) :
    defaultBehavior Q evenSplit 0 = expectation Q (fun b => if b then 1 else 0) :=
  rfl

/-! ### Error rates and the binary judge -/

/-- **The error rates of a binary judge.** `e₀ = P(say 1 | true 0)` is the false-positive rate
and `e₁ = P(say 0 | true 1)` is the false-negative rate. Both are probabilities. -/
structure ErrorRates where
  /-- The false-positive rate `P(say 1 | true 0)`. -/
  e₀ : ℝ
  /-- The false-negative rate `P(say 0 | true 1)`. -/
  e₁ : ℝ
  /-- The false-positive rate is nonnegative. -/
  e₀_nonneg : 0 ≤ e₀
  /-- The false-positive rate is at most `1`. -/
  e₀_le_one : e₀ ≤ 1
  /-- The false-negative rate is nonnegative. -/
  e₁_nonneg : 0 ≤ e₁
  /-- The false-negative rate is at most `1`. -/
  e₁_le_one : e₁ ≤ 1

/-- **The probability that the judge says `1`** on a response with true score `x`:
`e₀ + (1 − e₀ − e₁) x`. It is `e₀` at `x = 0` and `1 − e₁` at `x = 1`. -/
def verdictProb (r : ErrorRates) (x : ℝ) : ℝ :=
  r.e₀ + (1 - r.e₀ - r.e₁) * x

/-- The verdict probability of a score in `[0, 1]` is nonnegative. -/
theorem verdictProb_nonneg (r : ErrorRates) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ verdictProb r x := by
  have h : verdictProb r x = r.e₀ * (1 - x) + (1 - r.e₁) * x := by
    rw [verdictProb]
    ring
  rw [h]
  exact add_nonneg (mul_nonneg r.e₀_nonneg (by linarith [hx.2]))
    (mul_nonneg (by linarith [r.e₁_le_one]) hx.1)

/-- The verdict probability of a score in `[0, 1]` is at most `1`. -/
theorem verdictProb_le_one (r : ErrorRates) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    verdictProb r x ≤ 1 := by
  have h : 1 - verdictProb r x = (1 - r.e₀) * (1 - x) + r.e₁ * x := by
    rw [verdictProb]
    ring
  have h' : 0 ≤ (1 - r.e₀) * (1 - x) + r.e₁ * x :=
    add_nonneg (mul_nonneg (by linarith [r.e₀_le_one]) (by linarith [hx.2]))
      (mul_nonneg r.e₁_nonneg hx.1)
  linarith

variable {Y : Type*}

/-- **The binary judge** with error rates `r` on a one-axis characterization `B`. At the response
`y` it says `1` with probability `verdictProb r (B y)` and reports the verdict as the score. -/
noncomputable def binaryJudge (B : BehaviorCharacterization Y 1) (r : ErrorRates) :
    Judge Y Bool 1 where
  kernel y := bernoulliPMF (verdictProb_nonneg r (B.score_mem y 0))
    (verdictProb_le_one r (B.score_mem y 0))
  value := evenSplit.score

/-- **The binary judge misclassifies at the rates `e₀` and `e₁`.** On a response with true score
`0` it says `1` with probability `e₀`. On a response with true score `1` it says `0` with
probability `e₁`. -/
theorem binaryJudge_errors (B : BehaviorCharacterization Y 1) (r : ErrorRates) (y : Y) :
    (B.score y 0 = 0 → ((binaryJudge B r).kernel y true).toReal = r.e₀) ∧
      (B.score y 0 = 1 → ((binaryJudge B r).kernel y false).toReal = r.e₁) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [binaryJudge, bernoulliPMF, IsProbabilityVector.toPMF_toReal, bernoulliWeights,
      verdictProb, h]
    norm_num
  · simp only [binaryJudge, bernoulliPMF, IsProbabilityVector.toPMF_toReal, bernoulliWeights,
      verdictProb, h]
    norm_num
    ring

/-- **The judge mean of the binary judge** is its verdict probability. -/
theorem judgeMean_binaryJudge (B : BehaviorCharacterization Y 1) (r : ErrorRates) (y : Y) :
    judgeMean (binaryJudge B r) y 0 = verdictProb r (B.score y 0) := by
  simp only [judgeMean, binaryJudge, expectation_bernoulliPMF, evenSplit]
  norm_num

/-- **The judged expected deviance** `E[∂̃]`: the expected deviance of the judge scores, each
measured from the judged default. -/
noncomputable def judgedExpectedDeviance {S : Type*} {n : ℕ} (P : PMF Y) (J : Judge Y S n) : ℝ :=
  expectedDevianceOf (judgedLaw P J) J.value

/-- **Rogan and Gladen's correction** of an observed prevalence `q`: `(q − e₀)/(1 − e₀ − e₁)`. -/
noncomputable def roganGladen (r : ErrorRates) (q : ℝ) : ℝ :=
  (q - r.e₀) / (1 - r.e₀ - r.e₁)

variable [Finite Y]

/-- **The observed prevalence** is `p̃ = e₀ + (1 − e₀ − e₁) p`, where `p` is the true default. It
holds for every axis with scores in `[0, 1]`, binary or not. -/
theorem judgedDefault_binaryJudge (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (r : ErrorRates) :
    judgedDefault P (binaryJudge B r) 0 = verdictProb r (defaultBehavior P B 0) := by
  have hb : ∀ y, judgeBias B (binaryJudge B r) y 0 =
      r.e₀ + (-(r.e₀ + r.e₁)) * B.score y 0 := fun y => by
    rw [judgeBias, judgeMean_binaryJudge, verdictProb]
    ring
  rw [judgedDefault_eq P B, funext hb, expectation_add', expectation_const,
    expectation_const_mul, verdictProb]
  simp only [defaultBehavior]
  ring

/-- **The observed expected deviance of a binary judge** is `2 p̃ (1 − p̃)`. -/
theorem judgedExpectedDeviance_binaryJudge (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (r : ErrorRates) :
    judgedExpectedDeviance P (binaryJudge B r) =
      2 * verdictProb r (defaultBehavior P B 0) * (1 - verdictProb r (defaultBehavior P B 0)) := by
  have h := expectedDeviance_binary (judgedLaw P (binaryJudge B r)) evenSplit evenSplit_binary
  rw [← judgedDefault_binaryJudge P B r]
  exact h

/-- **The gap on a binary axis.** `E[∂̃] − E[∂] = 2 (p̃ − p)(1 − p̃ − p)`. -/
theorem judgedExpectedDeviance_sub_binary (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (r : ErrorRates) :
    judgedExpectedDeviance P (binaryJudge B r) - expectedDeviance P B =
      2 * (verdictProb r (defaultBehavior P B 0) - defaultBehavior P B 0) *
        (1 - verdictProb r (defaultBehavior P B 0) - defaultBehavior P B 0) := by
  rw [judgedExpectedDeviance_binaryJudge, expectedDeviance_binary P B hB]
  ring

/-- **A symmetric judge** with `e₀ = e₁ = e` gives `E[∂̃] = d² E[∂] + (1 − d²)/2`, where
`d = 1 − 2e`. It shrinks every model's distance from the maximum `1/2` by the factor `d²`. -/
theorem judgedExpectedDeviance_symmetric (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (r : ErrorRates) (hsym : r.e₀ = r.e₁) :
    judgedExpectedDeviance P (binaryJudge B r) =
      (1 - 2 * r.e₀) ^ 2 * expectedDeviance P B + (1 - (1 - 2 * r.e₀) ^ 2) / 2 := by
  rw [judgedExpectedDeviance_binaryJudge, expectedDeviance_binary P B hB, verdictProb, ← hsym]
  ring

/-- **Rogan and Gladen's correction recovers the prevalence.** If `e₀ + e₁ ≠ 1`, the corrected
observed prevalence is the true default `p`. -/
theorem roganGladen_judgedDefault (P : PMF Y) (B : BehaviorCharacterization Y 1) (r : ErrorRates)
    (hd : 1 - r.e₀ - r.e₁ ≠ 0) :
    roganGladen r (judgedDefault P (binaryJudge B r) 0) = defaultBehavior P B 0 := by
  rw [judgedDefault_binaryJudge, roganGladen, verdictProb, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hd]

/-- **The corrected expected deviance is exact.** With `p̂` the corrected prevalence,
`2 p̂ (1 − p̂)` is the true `E[∂]` on a binary axis whenever `e₀ + e₁ ≠ 1`. -/
theorem corrected_expectedDeviance (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (r : ErrorRates) (hd : 1 - r.e₀ - r.e₁ ≠ 0) :
    2 * roganGladen r (judgedDefault P (binaryJudge B r) 0) *
        (1 - roganGladen r (judgedDefault P (binaryJudge B r) 0)) = expectedDeviance P B := by
  rw [roganGladen_judgedDefault P B r hd, expectedDeviance_binary P B hB]

/-! ### The uninformative judge -/

omit [Finite Y] in
/-- **An uninformative judge sees nothing.** If `e₀ + e₁ = 1`, the verdict law is the coin with
mean `e₀` for every model and every axis. -/
theorem judgedLaw_uninformative (P : PMF Y) (B : BehaviorCharacterization Y 1) (r : ErrorRates)
    (h : r.e₀ + r.e₁ = 1) :
    judgedLaw P (binaryJudge B r) = bernoulliPMF r.e₀_nonneg r.e₀_le_one := by
  have hd : 1 - r.e₀ - r.e₁ = 0 := by linarith
  have hk : (binaryJudge B r).kernel = fun _ => bernoulliPMF r.e₀_nonneg r.e₀_le_one :=
    funext fun y => bernoulliPMF_congr (by rw [verdictProb, hd, zero_mul, add_zero])
      (verdictProb_nonneg r (B.score_mem y 0)) (verdictProb_le_one r (B.score_mem y 0)) _ _
  rw [judgedLaw, hk, PMF.bind_const]

/-- **`E[∂]` is not identifiable through an uninformative judge** (counterexample). Take the judge
with `e₀ = e₁ = 1/2`. A homogenized coin (`p = 0`, `E[∂] = 0`) and a fair coin (`p = 1/2`,
`E[∂] = 1/2`) give the same verdict law, so no statistic of the verdicts tells them apart. -/
theorem uninformative_not_identifiable :
    ∃ r : ErrorRates, r.e₀ + r.e₁ = 1 ∧
      judgedLaw (bernoulliPMF (μ := 0) le_rfl zero_le_one) (binaryJudge evenSplit r) =
        judgedLaw (bernoulliPMF (μ := 1 / 2) (by norm_num) (by norm_num))
          (binaryJudge evenSplit r) ∧
      expectedDeviance (bernoulliPMF (μ := 0) le_rfl zero_le_one) evenSplit = 0 ∧
      expectedDeviance (bernoulliPMF (μ := 1 / 2) (by norm_num) (by norm_num)) evenSplit =
        1 / 2 := by
  let r : ErrorRates := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hr : r.e₀ + r.e₁ = 1 := by norm_num [r]
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [judgedLaw_uninformative _ _ r hr, judgedLaw_uninformative _ _ r hr]
  · rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    norm_num
  · rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    norm_num

/-! ### A bound in the error rates -/

/-- **The prevalence moves by at most the larger error rate**: `|p̃ − p| ≤ max(e₀, e₁)`. -/
theorem abs_judgedDefault_sub_le (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (r : ErrorRates) :
    |judgedDefault P (binaryJudge B r) 0 - defaultBehavior P B 0| ≤ max r.e₀ r.e₁ := by
  have hp := defaultBehavior_mem_Icc P B 0
  have hgap : judgedDefault P (binaryJudge B r) 0 - defaultBehavior P B 0 =
      r.e₀ * (1 - defaultBehavior P B 0) - r.e₁ * defaultBehavior P B 0 := by
    rw [judgedDefault_binaryJudge, verdictProb]
    ring
  have h0 := r.e₀_nonneg
  have h1 := r.e₁_nonneg
  rw [hgap, abs_le]
  constructor
  · nlinarith [le_max_right r.e₀ r.e₁, hp.1, hp.2]
  · nlinarith [le_max_left r.e₀ r.e₁, hp.1, hp.2]

/-- **The bound on the observed expected deviance** on a binary axis:
`|E[∂̃] − E[∂]| ≤ 2 max(e₀, e₁) ≤ 2 (e₀ + e₁)`. -/
theorem abs_judgedExpectedDeviance_sub_le (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (r : ErrorRates) :
    |judgedExpectedDeviance P (binaryJudge B r) - expectedDeviance P B| ≤ 2 * max r.e₀ r.e₁ ∧
      2 * max r.e₀ r.e₁ ≤ 2 * (r.e₀ + r.e₁) := by
  have hp := defaultBehavior_mem_Icc P B 0
  have hq0 := verdictProb_nonneg r hp
  have hq1 := verdictProb_le_one r hp
  have hmove := abs_judgedDefault_sub_le P B r
  rw [judgedDefault_binaryJudge] at hmove
  have hrest : |1 - verdictProb r (defaultBehavior P B 0) - defaultBehavior P B 0| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2]
  refine ⟨?_, ?_⟩
  · rw [judgedExpectedDeviance_sub_binary P B hB, abs_mul, abs_mul, abs_two]
    have hm : 0 ≤ max r.e₀ r.e₁ := le_trans r.e₀_nonneg (le_max_left _ _)
    calc 2 * |verdictProb r (defaultBehavior P B 0) - defaultBehavior P B 0| *
          |1 - verdictProb r (defaultBehavior P B 0) - defaultBehavior P B 0|
        ≤ 2 * max r.e₀ r.e₁ * 1 :=
          mul_le_mul (by linarith) hrest (abs_nonneg _) (by linarith)
      _ = 2 * max r.e₀ r.e₁ := mul_one _
  · have := max_le_add_of_nonneg r.e₀_nonneg r.e₁_nonneg
    linarith

/-- **A homogenized model looks diverse through a binary judge.** If the model puts no mass on
responses scoring `1` (`p = 0`), then `E[∂] = 0` and `E[∂̃] = 2 e₀ (1 − e₀)`. When `e₀ ≥ e₁` and
`e₀` is small this is close to the bound `2 max(e₀, e₁) = 2 e₀`. -/
theorem judgedExpectedDeviance_homogenized (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (r : ErrorRates) (hp : defaultBehavior P B 0 = 0) :
    expectedDeviance P B = 0 ∧
      judgedExpectedDeviance P (binaryJudge B r) = 2 * r.e₀ * (1 - r.e₀) := by
  refine ⟨by rw [expectedDeviance_binary P B hB, hp]; ring, ?_⟩
  rw [judgedExpectedDeviance_binaryJudge, hp, verdictProb]
  ring

/-! ### A non-degenerate pair of rates -/

/-- **Example rates** `e₀ = 1/10`, `e₁ = 1/5`. -/
noncomputable def exampleRates : ErrorRates :=
  ⟨1 / 10, 1 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Sanity check for the hypotheses above.** The example rates are informative
(`1 − e₀ − e₁ = 7/10 ≠ 0`) and `evenSplit` (the binary axis on `Bool`) is a binary axis. Under a
fair coin (`p = 1/2`) the observed prevalence is `1/10 + (7/10)(1/2) = 9/20`. A homogenized coin
(`p = 0`) shows `E[∂̃] = 9/50`. -/
theorem exampleRates_sanity :
    1 - exampleRates.e₀ - exampleRates.e₁ ≠ 0 ∧ IsBinaryAxis evenSplit ∧
      judgedDefault (bernoulliPMF (μ := 1 / 2) (by norm_num) (by norm_num))
        (binaryJudge evenSplit exampleRates) 0 = 9 / 20 ∧
      judgedExpectedDeviance (bernoulliPMF (μ := 0) le_rfl zero_le_one)
        (binaryJudge evenSplit exampleRates) = 9 / 50 := by
  refine ⟨by norm_num [exampleRates], evenSplit_binary, ?_, ?_⟩
  · rw [judgedDefault_binaryJudge, bernoulliPMF_default, verdictProb]
    norm_num [exampleRates]
  · rw [(judgedExpectedDeviance_homogenized _ _ evenSplit_binary exampleRates
      (bernoulliPMF_default _ _)).2]
    norm_num [exampleRates]

end LeanInterp.Homogenization
