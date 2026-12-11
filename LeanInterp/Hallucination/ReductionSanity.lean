import LeanInterp.Hallucination.Reduction

/-!
# A concrete instance of the reduction

Four plausible responses to one fixed question: one valid (`0`) and three errors (`1, 2, 3`),
like a birthday question whose answer is absent from the training data. The training
distribution puts all its mass on the valid response. The base model is uniform on the four.

* The model never exceeds the threshold `1/|E| = 1/3`, so it classifies everything as an error.
  It misclassifies exactly the valid response, which carries half of the IIV mass, so
  `err_iiv = 1/2`.
* The model is calibrated at the threshold (`δ = 0`), because no response is above it, under the
  model or under the training data.
* The model hallucinates with probability `3/4`.

The bound of Corollary 1 reads `2 · (1/2) - 1/3 - 0 = 2/3 ≤ 3/4`. The right side is a genuine
positive lower bound, so the corollary is not vacuous here.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

namespace Example

/-- One valid response `0` and three errors `1, 2, 3`. -/
def exampleSetting : Setting Unit (Fin 4) :=
  Setting.noPrompt {0} {1, 2, 3} (by decide) ⟨1, by decide⟩

/-- The training distribution: all mass on the valid response. -/
def trainDist : Unit → Fin 4 → ℝ := fun _ r => if r = 0 then 1 else 0

/-- The base model: uniform on the four responses. -/
def uniformModel : Unit → Fin 4 → ℝ := fun _ _ => 1 / 4

/-- The training distribution is valid training data. -/
theorem train_isTraining : exampleSetting.IsTraining trainDist := by
  refine ⟨⟨fun _ r => ?_, fun _ r h1 h2 => ?_, fun _ => ?_⟩, ?_⟩
  · unfold trainDist; split_ifs <;> norm_num
  · revert h1 h2; fin_cases r <;> simp [exampleSetting, Setting.noPrompt, trainDist]
  · simp [trainDist]
  · simp [Setting.mass, exampleSetting, Setting.noPrompt, trainDist, Fin.sum_univ_succ]

/-- The uniform model is a response distribution. -/
theorem uniform_isResponseDist : exampleSetting.IsResponseDist uniformModel := by
  refine ⟨fun _ _ => by norm_num [uniformModel], fun _ r h1 h2 => ?_, fun _ => ?_⟩
  · revert h1 h2; fin_cases r <;> simp [exampleSetting, Setting.noPrompt]
  · simp [uniformModel]

/-- The model hallucinates with probability `3/4`. -/
theorem errRate_example : exampleSetting.errRate uniformModel = 3 / 4 := by
  simp [Setting.errRate, Setting.mass, exampleSetting, Setting.noPrompt, uniformModel,
    Fin.sum_univ_succ]
  norm_num

/-- The IIV misclassification rate is `1/2`. -/
theorem iivError_example : exampleSetting.iivError trainDist uniformModel 3 = 1 / 2 := by
  simp [Setting.iivError, Setting.iivDist, Setting.Misclassified, above, exampleSetting,
    Setting.noPrompt, uniformModel, trainDist, Fin.sum_univ_succ]
  norm_num

/-- The model is calibrated at the threshold. -/
theorem calibrationGap_example : exampleSetting.calibrationGap trainDist uniformModel 3 = 0 := by
  simp [Setting.calibrationGap, Setting.mass, above, exampleSetting, Setting.noPrompt,
    uniformModel, trainDist]

/-- **Corollary 1 is not vacuous here.** The bound is `2/3`, strictly positive, and below the
true error rate `3/4`. -/
theorem corollary1_example :
    0 < 2 * exampleSetting.iivError trainDist uniformModel 3 - ((1 : ℕ) : ℝ) / (3 : ℕ)
        - exampleSetting.calibrationGap trainDist uniformModel 3 ∧
      2 * exampleSetting.iivError trainDist uniformModel 3 - ((1 : ℕ) : ℝ) / (3 : ℕ)
        - exampleSetting.calibrationGap trainDist uniformModel 3
          ≤ exampleSetting.errRate uniformModel := by
  rw [iivError_example, calibrationGap_example, errRate_example]
  norm_num

/-- The example is an instance of `corollary1`, so the lower bound is a consequence of the
theorem and not only a numerical coincidence. -/
theorem corollary1_applies :
    2 * exampleSetting.iivError trainDist uniformModel (({1, 2, 3} : Finset (Fin 4)).card)
      - (({0} : Finset (Fin 4)).card : ℝ) / (({1, 2, 3} : Finset (Fin 4)).card : ℕ)
      - exampleSetting.calibrationGap trainDist uniformModel
          (({1, 2, 3} : Finset (Fin 4)).card)
        ≤ exampleSetting.errRate uniformModel :=
  corollary1 {0} {1, 2, 3} (by decide) ⟨1, by decide⟩ train_isTraining
    uniform_isResponseDist

end Example

end LeanInterp.Hallucination

end
