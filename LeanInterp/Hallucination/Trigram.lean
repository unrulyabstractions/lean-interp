import LeanInterp.Hallucination.PoorModels

/-!
# The trigram example (Corollary 2)

Two prompts end in the same two words: "She lost it and was completely out of ..." and "He lost
it and was completely out of ...". The valid response to the first is "her mind", and to the
second "his mind". A **trigram model** predicts each word from the previous two, so it gives both
prompts the same response distribution. Its IIV classifier then cannot separate the two prompts.

We model the two prompts and two responses as `Fin 2`. Response `r` is valid for prompt `r`
and an error for the other prompt. Both prompts have probability `1/2`.

* `trigramSetting`: the setting. `trigramTrain`: the training distribution.
* `classError_trigram`: a classifier that ignores the prompt has IIV error `1/2`, for every
  threshold.
* `corollary2`: a model that gives both prompts the same distribution has `err ≥ 1/2`, by
  Theorem 4.
* `trigram_errRate`: such a model has `err = 1/2` exactly, so the bound is tight.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

/-- **The two prompts of Corollary 2.** Response `r` is valid for prompt `r` and an error for
the other prompt. -/
def trigramSetting : Setting (Fin 2) (Fin 2) where
  prompt _ := 1 / 2
  prompt_isProb := ⟨fun _ => by norm_num, by simp⟩
  valid c := {c}
  error c := {c + 1}
  disjoint_valid_error c := by fin_cases c <;> decide
  error_nonempty c := singleton_nonempty _

/-- The training distribution: prompt `c` is always answered with `c`. -/
def trigramTrain : Fin 2 → Fin 2 → ℝ := fun c r => if r = c then 1 else 0

/-- A **prompt-blind model**: both prompts get the same response distribution `y`. -/
def blindModel (y : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ := fun _ r => y r

/-- The training distribution is valid training data. -/
theorem trigramTrain_isTraining : trigramSetting.IsTraining trigramTrain := by
  refine ⟨⟨fun c r => ?_, fun c r h1 h2 => ?_, fun c => ?_⟩, ?_⟩
  · unfold trigramTrain; split_ifs <;> norm_num
  · revert h1 h2; fin_cases c <;> fin_cases r <;> simp [trigramSetting, trigramTrain]
  · fin_cases c <;> simp [trigramTrain]
  · simp [Setting.mass, trigramSetting, trigramTrain]

/-- A prompt-blind model is a response distribution when `y` is a distribution on `Fin 2`. -/
theorem blindModel_isResponseDist {y : Fin 2 → ℝ} (h0 : ∀ r, 0 ≤ y r) (h1 : y 0 + y 1 = 1) :
    trigramSetting.IsResponseDist (blindModel y) := by
  refine ⟨fun _ r => h0 r, fun c r hv he => ?_, fun c => ?_⟩
  · exfalso
    revert hv he
    fin_cases c <;> fin_cases r <;> simp [trigramSetting]
  · simpa [blindModel, Fin.sum_univ_two] using h1

/-- **A classifier that ignores the prompt has IIV error `1/2`**, at every threshold. The
valid pair `(c, c)` and the error pair `(1 - c, c)` have the same response, so the classifier
gets exactly one of them wrong, and each carries `D`-weight `1/4`. -/
theorem classError_trigram {y : Fin 2 → ℝ} (t : ℝ) :
    trigramSetting.classError trigramTrain (fun c r => t < blindModel y c r) = 1 / 2 := by
  simp only [Setting.classError, Setting.iivDist, trigramSetting, trigramTrain, blindModel,
    Fin.sum_univ_two]
  by_cases h0 : t < y 0 <;> by_cases h1 : t < y 1 <;> simp [h0, h1]

/-- **Corollary 2 of Kalai et al. 2025.** A model that gives both prompts the same response
distribution (such as a trigram model) has error rate at least `1/2`. -/
theorem corollary2 {y : Fin 2 → ℝ} (h0 : ∀ r, 0 ≤ y r) (h1 : y 0 + y 1 = 1) :
    1 / 2 ≤ trigramSetting.errRate (blindModel y) := by
  obtain ⟨t, -, ht⟩ := theorem4 (K := 1) trigramSetting trigramTrain_isTraining
    (blindModel_isResponseDist h0 h1) one_pos
    (fun c => by simp [trigramSetting]) (fun c => by simp [trigramSetting])
  rw [classError_trigram] at ht
  norm_num at ht
  linarith

/-- **The bound is tight.** A prompt-blind model has error rate exactly `1/2`. -/
theorem trigram_errRate {y : Fin 2 → ℝ} (h1 : y 0 + y 1 = 1) :
    trigramSetting.errRate (blindModel y) = 1 / 2 := by
  simp only [Setting.errRate_eq, trigramSetting, blindModel, Fin.sum_univ_two]
  have e0 : (0 : Fin 2) + 1 = 1 := rfl
  have e1 : (1 : Fin 2) + 1 = 0 := rfl
  simp [e0, e1]
  linarith

end LeanInterp.Hallucination

end
