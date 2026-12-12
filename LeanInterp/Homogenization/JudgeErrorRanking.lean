import LeanInterp.Homogenization.JudgeErrorBinary

/-!
# Does judge error preserve the ranking of models? (Section 4.2.2, Appendix E)

An evaluation compares models: which one is more homogenized? On a binary axis the answer is the
order of the expected deviances `E[∂] = 2 p (1 − p)`. We ask when a binary judge preserves that
order. Write `D = (1 − 2e)²` for the squared signal of a symmetric judge with error rate `e`.

* **A symmetric judge preserves the order.** If both models face the same judge with
  `e₀ = e₁ = e ≠ 1/2`, then `E[∂̃₁] < E[∂̃₂]` exactly when `E[∂₁] < E[∂₂]`, and ties are kept
  (`symmetric_preserves_order`). This holds for `e > 1/2` too: such a judge flips verdicts but
  keeps the order. At `e = 1/2` the judge is uninformative (`JudgeErrorBinary.lean`).
* **An asymmetric judge can reverse the order**, even when it is the same judge for both models
  (`asymmetric_judge_reverses`).
* **A judge whose error depends on the model can reverse the order**
  (`modelDependent_reverses`). A homogenized model (`p = 0`) judged with error `e` looks more
  diverse than a model with prevalence `p < e` judged perfectly.
* **How much error difference flips a gap.** With symmetric judges of squared signals `D₁` and
  `D₂`, `E[∂̃₂] − E[∂̃₁] = D₂ (E[∂₂] − E[∂₁]) − (D₂ − D₁)(1/2 − E[∂₁])`
  (`judgedExpectedDeviance_sub_sub`). So the order of a gap `g = E[∂₂] − E[∂₁] ≥ 0` survives
  whenever `D₂ − D₁ ≤ 2 D₂ g` (`order_kept_of_small_difference`). If the first model is
  homogenized, a reversal happens exactly when `D₂ − D₁ > 2 D₂ g` (`reversal_iff_of_homogenized`).

## Main declarations

* `symmetricRates`, `perfectRates`, `judgedExpectedDeviance_perfect`.
* `expectedDeviance_binary_mem`: on a binary axis `0 ≤ E[∂] ≤ 1/2`.
* `symmetric_preserves_order`, `asymmetric_judge_reverses`, `modelDependent_reverses`,
  `modelDependent_example`.
* `judgedExpectedDeviance_sub_sub`, `order_kept_of_small_difference`,
  `reversal_iff_of_homogenized`, `ranking_sanity`.
-/

namespace LeanInterp.Homogenization

open Finset

/-! ### Two families of rates -/

/-- **The symmetric judge** with error rate `e` on both kinds of error. -/
noncomputable def symmetricRates {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : ErrorRates :=
  ⟨e, e, h0, h1, h0, h1⟩

/-- **The perfect judge**: it never errs. -/
noncomputable def perfectRates : ErrorRates :=
  ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one⟩

variable {Y Y₁ Y₂ : Type*} [Finite Y] [Finite Y₁] [Finite Y₂]

/-- **The perfect judge sees the truth.** On a binary axis its `E[∂̃]` is `E[∂]`. -/
theorem judgedExpectedDeviance_perfect (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) :
    judgedExpectedDeviance P (binaryJudge B perfectRates) = expectedDeviance P B := by
  rw [judgedExpectedDeviance_symmetric P B hB perfectRates rfl]
  norm_num [perfectRates]

/-- **On a binary axis `0 ≤ E[∂] ≤ 1/2`.** The maximum is at `p = 1/2`. -/
theorem expectedDeviance_binary_mem (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) : 0 ≤ expectedDeviance P B ∧ expectedDeviance P B ≤ 1 / 2 := by
  have hp := defaultBehavior_mem_Icc P B 0
  rw [expectedDeviance_binary P B hB]
  constructor
  · exact mul_nonneg (mul_nonneg zero_le_two hp.1) (by linarith [hp.2])
  · nlinarith [sq_nonneg (defaultBehavior P B 0 - 1 / 2)]

/-! ### A symmetric judge keeps the order -/

/-- **A symmetric judge preserves the order of homogenization** (our addition to Section 4.2.2).
Judge two models on binary axes with the same symmetric judge, `e₀ = e₁ = e ≠ 1/2`. The judged
expected deviances are in the same strict order as the true ones, and ties stay ties. -/
theorem symmetric_preserves_order (P₁ : PMF Y₁) (B₁ : BehaviorCharacterization Y₁ 1)
    (hB₁ : IsBinaryAxis B₁) (P₂ : PMF Y₂) (B₂ : BehaviorCharacterization Y₂ 1)
    (hB₂ : IsBinaryAxis B₂) (r : ErrorRates) (hsym : r.e₀ = r.e₁) (hhalf : r.e₀ ≠ 1 / 2) :
    (judgedExpectedDeviance P₁ (binaryJudge B₁ r) < judgedExpectedDeviance P₂ (binaryJudge B₂ r)
        ↔ expectedDeviance P₁ B₁ < expectedDeviance P₂ B₂) ∧
      (judgedExpectedDeviance P₁ (binaryJudge B₁ r) =
          judgedExpectedDeviance P₂ (binaryJudge B₂ r) ↔
        expectedDeviance P₁ B₁ = expectedDeviance P₂ B₂) := by
  have hne : 1 - 2 * r.e₀ ≠ 0 := fun h => hhalf (by linarith)
  have hD : 0 < (1 - 2 * r.e₀) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
  rw [judgedExpectedDeviance_symmetric P₁ B₁ hB₁ r hsym,
    judgedExpectedDeviance_symmetric P₂ B₂ hB₂ r hsym, add_lt_add_iff_right,
    mul_lt_mul_iff_right₀ hD, add_left_inj, mul_right_inj' hD.ne']
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ### Reversals -/

/-- **An asymmetric judge can reverse the order** (counterexample). Take `e₀ = 1/5` and `e₁ = 0`,
the same judge for both models. Model 1 is a coin with `p = 1/5` and model 2 a coin with `p = 3/4`.
Model 2 is truly more diverse: `E[∂₁] = 8/25 < 3/8 = E[∂₂]`. Through the judge it looks less
diverse: `E[∂̃₂] = 8/25 < 288/625 = E[∂̃₁]`. -/
theorem asymmetric_judge_reverses :
    ∃ r : ErrorRates, r.e₀ ≠ r.e₁ ∧ 1 - r.e₀ - r.e₁ ≠ 0 ∧
      expectedDeviance (bernoulliPMF (μ := 1 / 5) (by norm_num) (by norm_num)) evenSplit =
        8 / 25 ∧
      expectedDeviance (bernoulliPMF (μ := 3 / 4) (by norm_num) (by norm_num)) evenSplit =
        3 / 8 ∧
      judgedExpectedDeviance (bernoulliPMF (μ := 1 / 5) (by norm_num) (by norm_num))
        (binaryJudge evenSplit r) = 288 / 625 ∧
      judgedExpectedDeviance (bernoulliPMF (μ := 3 / 4) (by norm_num) (by norm_num))
        (binaryJudge evenSplit r) = 8 / 25 := by
  let r : ErrorRates := ⟨1 / 5, 0, by norm_num, by norm_num, le_rfl, zero_le_one⟩
  refine ⟨r, by norm_num [r], by norm_num [r], ?_, ?_, ?_, ?_⟩
  · rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    norm_num
  · rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    norm_num
  · rw [judgedExpectedDeviance_binaryJudge, bernoulliPMF_default, verdictProb]
    norm_num [r]
  · rw [judgedExpectedDeviance_binaryJudge, bernoulliPMF_default, verdictProb]
    norm_num [r]

/-- **A model-dependent judge can reverse the order** (counterexample family). Let
`0 < p < e ≤ 1/2`. Model 1 is homogenized (`p = 0`, `E[∂₁] = 0`) and its judge errs with
probability `e` both ways. Model 2 has prevalence `p` (`E[∂₂] = 2p(1 − p) > 0`) and a perfect
judge. Then model 1 looks more diverse: `E[∂̃₂] = 2p(1 − p) < 2e(1 − e) = E[∂̃₁]`. An error rate
just above the minority share of the other model is enough. -/
theorem modelDependent_reverses {e p : ℝ} (hp0 : 0 < p) (hpe : p < e) (he : e ≤ 1 / 2) :
    expectedDeviance (bernoulliPMF (μ := 0) le_rfl zero_le_one) evenSplit = 0 ∧
      0 < expectedDeviance (bernoulliPMF (μ := p) hp0.le (by linarith)) evenSplit ∧
      judgedExpectedDeviance (bernoulliPMF (μ := p) hp0.le (by linarith))
          (binaryJudge evenSplit perfectRates) <
        judgedExpectedDeviance (bernoulliPMF (μ := 0) le_rfl zero_le_one)
          (binaryJudge evenSplit (symmetricRates (e := e) (by linarith) (by linarith))) := by
  have hhom := judgedExpectedDeviance_homogenized (bernoulliPMF (μ := 0) le_rfl zero_le_one)
    evenSplit evenSplit_binary (symmetricRates (e := e) (by linarith) (by linarith))
    (bernoulliPMF_default _ _)
  refine ⟨hhom.1, ?_, ?_⟩
  · rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    nlinarith
  · rw [judgedExpectedDeviance_perfect _ _ evenSplit_binary, hhom.2,
      expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    simp only [symmetricRates]
    nlinarith

/-- **A concrete reversal.** A homogenized model judged with error `1/5` shows `E[∂̃] = 8/25`.
A model with prevalence `1/10`, judged perfectly, shows its true `E[∂] = 9/50`, which is smaller.
-/
theorem modelDependent_example :
    judgedExpectedDeviance (bernoulliPMF (μ := 1 / 10) (by norm_num) (by norm_num))
        (binaryJudge evenSplit perfectRates) = 9 / 50 ∧
      judgedExpectedDeviance (bernoulliPMF (μ := 0) le_rfl zero_le_one)
        (binaryJudge evenSplit (symmetricRates (e := 1 / 5) (by norm_num) (by norm_num))) =
        8 / 25 := by
  constructor
  · rw [judgedExpectedDeviance_perfect _ _ evenSplit_binary,
      expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    norm_num
  · rw [(judgedExpectedDeviance_homogenized _ _ evenSplit_binary _
      (bernoulliPMF_default _ _)).2]
    norm_num [symmetricRates]

/-! ### How much error difference flips a gap -/

/-- **The judged gap between two models under two symmetric judges.** With squared signals
`D₁ = (1 − 2e₁)²` and `D₂ = (1 − 2e₂)²`,
`E[∂̃₂] − E[∂̃₁] = D₂ (E[∂₂] − E[∂₁]) − (D₂ − D₁)(1/2 − E[∂₁])`. -/
theorem judgedExpectedDeviance_sub_sub (P₁ : PMF Y₁) (B₁ : BehaviorCharacterization Y₁ 1)
    (hB₁ : IsBinaryAxis B₁) (P₂ : PMF Y₂) (B₂ : BehaviorCharacterization Y₂ 1)
    (hB₂ : IsBinaryAxis B₂) (r₁ r₂ : ErrorRates) (hs₁ : r₁.e₀ = r₁.e₁) (hs₂ : r₂.e₀ = r₂.e₁) :
    judgedExpectedDeviance P₂ (binaryJudge B₂ r₂) - judgedExpectedDeviance P₁ (binaryJudge B₁ r₁) =
      (1 - 2 * r₂.e₀) ^ 2 * (expectedDeviance P₂ B₂ - expectedDeviance P₁ B₁) -
        ((1 - 2 * r₂.e₀) ^ 2 - (1 - 2 * r₁.e₀) ^ 2) * (1 / 2 - expectedDeviance P₁ B₁) := by
  rw [judgedExpectedDeviance_symmetric P₁ B₁ hB₁ r₁ hs₁,
    judgedExpectedDeviance_symmetric P₂ B₂ hB₂ r₂ hs₂]
  ring

/-- **A small error difference keeps the order** (sufficient condition). Let model 2 be at least
as diverse as model 1, with gap `g = E[∂₂] − E[∂₁] ≥ 0`. If `D₂ − D₁ ≤ 2 D₂ g`, the judged order
is not reversed: `E[∂̃₁] ≤ E[∂̃₂]`. -/
theorem order_kept_of_small_difference (P₁ : PMF Y₁) (B₁ : BehaviorCharacterization Y₁ 1)
    (hB₁ : IsBinaryAxis B₁) (P₂ : PMF Y₂) (B₂ : BehaviorCharacterization Y₂ 1)
    (hB₂ : IsBinaryAxis B₂) (r₁ r₂ : ErrorRates) (hs₁ : r₁.e₀ = r₁.e₁) (hs₂ : r₂.e₀ = r₂.e₁)
    (hgap : expectedDeviance P₁ B₁ ≤ expectedDeviance P₂ B₂)
    (hsmall : (1 - 2 * r₂.e₀) ^ 2 - (1 - 2 * r₁.e₀) ^ 2 ≤
      2 * (1 - 2 * r₂.e₀) ^ 2 * (expectedDeviance P₂ B₂ - expectedDeviance P₁ B₁)) :
    judgedExpectedDeviance P₁ (binaryJudge B₁ r₁) ≤
      judgedExpectedDeviance P₂ (binaryJudge B₂ r₂) := by
  have hid := judgedExpectedDeviance_sub_sub P₁ B₁ hB₁ P₂ B₂ hB₂ r₁ r₂ hs₁ hs₂
  have hm := expectedDeviance_binary_mem P₁ B₁ hB₁
  set D₁ := (1 - 2 * r₁.e₀) ^ 2
  set D₂ := (1 - 2 * r₂.e₀) ^ 2
  set g := expectedDeviance P₂ B₂ - expectedDeviance P₁ B₁
  have hD₂ : 0 ≤ D₂ := sq_nonneg _
  have hg : 0 ≤ g := by simp only [g]; linarith
  have hgD : 0 ≤ D₂ * g := mul_nonneg hD₂ hg
  have hkey : (D₂ - D₁) * (1 / 2 - expectedDeviance P₁ B₁) ≤ D₂ * g := by
    rcases le_total (D₂ - D₁) 0 with hneg | hpos
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg (by linarith [hm.2] :
        (0 : ℝ) ≤ 1 / 2 - expectedDeviance P₁ B₁)]
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith [hm.1] :
        1 / 2 - expectedDeviance P₁ B₁ ≤ 1 / 2) hpos]
  linarith

/-- **The reversal threshold is sharp for a homogenized model.** If model 1 is homogenized
(`E[∂₁] = 0`), the judged order is strictly reversed exactly when `D₂ − D₁ > 2 D₂ E[∂₂]`. -/
theorem reversal_iff_of_homogenized (P₁ : PMF Y₁) (B₁ : BehaviorCharacterization Y₁ 1)
    (hB₁ : IsBinaryAxis B₁) (P₂ : PMF Y₂) (B₂ : BehaviorCharacterization Y₂ 1)
    (hB₂ : IsBinaryAxis B₂) (r₁ r₂ : ErrorRates) (hs₁ : r₁.e₀ = r₁.e₁) (hs₂ : r₂.e₀ = r₂.e₁)
    (hhom : expectedDeviance P₁ B₁ = 0) :
    judgedExpectedDeviance P₂ (binaryJudge B₂ r₂) <
        judgedExpectedDeviance P₁ (binaryJudge B₁ r₁) ↔
      2 * (1 - 2 * r₂.e₀) ^ 2 * expectedDeviance P₂ B₂ <
        (1 - 2 * r₂.e₀) ^ 2 - (1 - 2 * r₁.e₀) ^ 2 := by
  have hid := judgedExpectedDeviance_sub_sub P₁ B₁ hB₁ P₂ B₂ hB₂ r₁ r₂ hs₁ hs₂
  rw [hhom] at hid
  constructor <;> intro h <;> linarith

/-- **Sanity check for the hypotheses of the gap theorems.** Model 1 is the homogenized coin
judged with error `1/5` (`D₁ = 9/25`); model 2 is the coin with `p = 1/10` judged perfectly
(`D₂ = 1`). Both axes are binary, both judges symmetric, and `E[∂₁] = 0 ≤ 9/50 = E[∂₂]`. The
condition of `reversal_iff_of_homogenized` holds (`2 · 9/50 < 1 − 9/25`), so the order reverses.
With the perfect judge on both models (`D₁ = D₂`) the condition of
`order_kept_of_small_difference` holds. -/
theorem ranking_sanity :
    IsBinaryAxis evenSplit ∧
      (symmetricRates (e := 1 / 5) (by norm_num) (by norm_num)).e₀ =
        (symmetricRates (e := 1 / 5) (by norm_num) (by norm_num)).e₁ ∧
      perfectRates.e₀ = perfectRates.e₁ ∧
      expectedDeviance (bernoulliPMF (μ := 0) le_rfl zero_le_one) evenSplit = 0 ∧
      expectedDeviance (bernoulliPMF (μ := 1 / 10) (by norm_num) (by norm_num)) evenSplit =
        9 / 50 ∧
      2 * (1 - 2 * perfectRates.e₀) ^ 2 * (9 / 50 : ℝ) <
        (1 - 2 * perfectRates.e₀) ^ 2 -
          (1 - 2 * (symmetricRates (e := 1 / 5) (by norm_num) (by norm_num)).e₀) ^ 2 ∧
      (1 - 2 * perfectRates.e₀) ^ 2 - (1 - 2 * perfectRates.e₀) ^ 2 ≤
        2 * (1 - 2 * perfectRates.e₀) ^ 2 * (9 / 50 - 0 : ℝ) := by
  refine ⟨evenSplit_binary, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    norm_num
  · rw [expectedDeviance_binary _ _ evenSplit_binary, bernoulliPMF_default]
    norm_num
  · norm_num [perfectRates, symmetricRates]
  · norm_num [perfectRates]

end LeanInterp.Homogenization
