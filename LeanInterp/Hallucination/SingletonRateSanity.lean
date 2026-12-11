import LeanInterp.Hallucination.SingletonRate

/-!
# A concrete arbitrary-facts example

Three prompts, each with three candidate answers, equally likely, and always answered
(`α = 1`). The training data are three samples. Prompt `0` appears twice, with the same
answer, and prompt `1` appears once. Prompt `2` never appears.

* The only singleton is prompt `1`, so `sr = 1/3`.
* The unseen prompt `2` has probability `1/3`, so `MM = 1/3`. Here Good and Turing's estimate is
  exact.
* The memorizing learner puts mass `1/3` on each candidate for prompt `2`. Two of the three
  candidates are wrong, so it hallucinates with probability `(1/3)(2/3) = 2/9`. This equals
  `L/(L+1) · MM` for `L = 2`, so the bound of `memorizer_errRate_le` is tight here.
* Without the data, no learner can do better on prompt `2` than the averaging lemma allows:
  `unseen_prompt_average` gives cost `µ α / 2 = 1/6` on average over the three possible answers.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

namespace SingletonExample

/-- Three prompts with three candidates each, all answered, with the uniform prompt law. -/
def params : AFParams (Fin 3) (Fin 3) where
  prompt _ := 1 / 3
  prompt_isProb := ⟨fun _ => by norm_num, by simp⟩
  answerProb _ := 1
  answerProb_mem _ := ⟨zero_le_one, le_rfl⟩
  candidates _ := univ
  two_le _ := by simp

/-- The correct answers: prompt `c` has answer `c`. -/
def key : Fin 3 → Fin 3 := id

/-- The training sample: `(0, 0)`, `(0, 0)`, `(1, 1)`. -/
def sample : Sample (Fin 3) (Fin 3) 3 := ![(0, some 0), (0, some 0), (1, some 1)]

/-- The sample only contains correct answers. -/
theorem sample_consistent : Consistent key sample := by
  intro i c x h
  fin_cases i <;> simp [sample] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- Prompt `0` is answered twice, prompt `1` once, and prompt `2` never. -/
theorem answerCount_sample :
    answerCount sample 0 = 2 ∧ answerCount sample 1 = 1 ∧ answerCount sample 2 = 0 := by
  decide

/-- The only singleton is prompt `1`. -/
theorem singletons_sample : singletons sample = {1} := by
  obtain ⟨h0, h1, h2⟩ := answerCount_sample
  ext c
  fin_cases c <;> simp [singletons, h0, h1, h2]

/-- The singleton rate of the sample is `1/3`. -/
theorem singletonRate_sample : singletonRate sample = 1 / 3 := by
  simp [singletonRate, singletons_sample]

/-- The missing mass is `1/3`: only prompt `2` is unanswered. Here `sr = MM`. -/
theorem missingMass_sample : missingMass params sample = 1 / 3 := by
  obtain ⟨h0, h1, h2⟩ := answerCount_sample
  simp [missingMass, Fin.sum_univ_succ, h0, h1, h2, params]

/-- The memorizing learner hallucinates with probability `2/9 = (L/(L+1)) · MM`, `L = 2`. -/
theorem memorizer_errRate_sample :
    (params.toSetting key (fun _ => mem_univ _)).errRate (memorizer params sample) = 2 / 9 := by
  obtain ⟨h0, h1, h2⟩ := answerCount_sample
  simp [Setting.errRate, Setting.mass, AFParams.toSetting, memorizer, h0, h1, h2, params, key,
    Fin.sum_univ_succ, Fintype.sum_option]
  simp [sample, Fin.exists_fin_succ]
  norm_num

/-- The upper bound of Theorem 2 applies and is tight: `2/9 ≤ (2/3)(1/3)`. -/
theorem memorizer_bound_example :
    (params.toSetting key (fun _ => mem_univ _)).errRate (memorizer params sample)
      ≤ ((2 : ℕ) : ℝ) / ((2 : ℕ) + 1) * missingMass params sample :=
  memorizer_errRate_le _ sample_consistent (L := 2) fun c => by simp [params]

/-- **The averaging lemma on the unseen prompt `2`.** A classifier that accepts only the
candidate `0` pays `1/2` in total over the three possible answers, which is exactly the lower
bound `3 · (µ α / 2) = 1/2`. -/
theorem unseen_example :
    ∑ a : Fin 3, unseenCost (1 / 3 : ℝ) 1 (univ : Finset (Fin 3)) (fun r => r = 0) a = 1 / 2 := by
  simp [unseenCost, Fin.sum_univ_succ, Finset.sum_erase_eq_sub]
  norm_num

/-- The lemma applies and gives the same bound. -/
theorem unseen_example_bound :
    ((univ : Finset (Fin 3)).card : ℝ) * (1 / 3 * 1 / 2) ≤
      ∑ a : Fin 3, unseenCost (1 / 3 : ℝ) 1 (univ : Finset (Fin 3)) (fun r => r = 0) a := by
  have := unseen_prompt_average (μ := 1 / 3) (α := 1) (by norm_num) le_rfl
    (univ : Finset (Fin 3)) (by simp) (fun r => r = 0)
  simpa using this

end SingletonExample

end LeanInterp.Hallucination

end
