import LeanInterp.Homogenization.Binary

/-!
# Worked examples (Section 5, Appendix B.13, Section 6)

* **Four modes against a split.** Section 5 compares a distribution with modes at `0.1, 0.3, 0.7,
  0.9` (default `0.5`) with an even split at `0` and `1`. We read the first as four equal point
  masses. Its expected deviance is `3/10`, lower than the split's `1/2`. Its variance of the
  deviance is `1/100`, higher than the split's `0`. So neither distribution beats the other on
  both symptoms, and the paper's "minimizing both rules that out" must be read as: neither
  reaches `(0, 0)`.
* **The toxicity scorer.** The even split is the paper's toxicity example: default `1/2`, no
  sample matches it.
* **The nurse case study** (Section 6, trunk prefix). The default behavior `[0.02, 0.90, 0.95,
  0.03]` meets the hypotheses of the entropy bounds.

## Main declarations

* `uniformResponses`: the uniform distribution on a finite set of responses.
* `fourMode_expectedDeviance`, `fourMode_devianceVariance`, `split_expectedDeviance`,
  `split_devianceVariance`, `four_mode_vs_split`.
* `split_no_response_scores_default`.
* `nurseTrunk_effectiveAxes_bounds`.
-/

namespace LeanInterp.Homogenization

open Finset

/-- The uniform distribution on a nonempty finite set of responses. -/
noncomputable def uniformResponses (Y : Type*) [Fintype Y] [Nonempty Y] : PMF Y :=
  uniformVector_isProbabilityVector.toPMF

/-- Under the uniform distribution an expectation is the plain average. -/
theorem expectation_uniformResponses {Y : Type*} [Fintype Y] [Nonempty Y] (f : Y → ℝ) :
    expectation (uniformResponses Y) f = (∑ y, f y) / Fintype.card Y := by
  rw [expectation_eq_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
  ring

/-! ### Four modes -/

/-- **Four modes** at `0.1, 0.3, 0.7, 0.9`, as a one-axis characterization on four responses. -/
noncomputable def fourMode : BehaviorCharacterization (Fin 4) 1 where
  score y _ := ![1 / 10, 3 / 10, 7 / 10, 9 / 10] y
  score_mem y _ := by fin_cases y <;> norm_num

/-- **The even split at `0` and `1`**, one response for each. -/
noncomputable def evenSplit : BehaviorCharacterization Bool 1 where
  score y _ := if y then 1 else 0
  score_mem y _ := by cases y <;> norm_num

/-- The default behavior of the four-mode distribution is `1/2`. -/
theorem fourMode_default : defaultBehavior (uniformResponses (Fin 4)) fourMode 0 = 1 / 2 := by
  simp only [defaultBehavior, expectation_uniformResponses, fourMode, Fin.sum_univ_four]
  norm_num

/-- The expected deviance of the four-mode distribution is `3/10`. -/
theorem fourMode_expectedDeviance :
    expectedDeviance (uniformResponses (Fin 4)) fourMode = 3 / 10 := by
  simp only [expectedDeviance, expectation_uniformResponses, localDeviance, deviance_one_axis,
    fourMode_default]
  simp only [fourMode, Fin.sum_univ_four]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- The variance of the deviance of the four-mode distribution is `1/100`. -/
theorem fourMode_devianceVariance :
    devianceVariance (uniformResponses (Fin 4)) fourMode = 1 / 100 := by
  simp only [devianceVariance, fourMode_expectedDeviance, expectation_uniformResponses,
    localDeviance, deviance_one_axis, fourMode_default, sq_abs]
  simp only [fourMode, Fin.sum_univ_four]
  norm_num

/-- The even split is a binary axis. -/
theorem evenSplit_binary : IsBinaryAxis evenSplit := fun y => by cases y <;> simp [evenSplit]

/-- The default behavior of the even split is `1/2`. -/
theorem evenSplit_default : defaultBehavior (uniformResponses Bool) evenSplit 0 = 1 / 2 := by
  simp [defaultBehavior, expectation_uniformResponses, evenSplit]

/-- The even split keeps an expected deviance of one half. -/
theorem split_expectedDeviance :
    expectedDeviance (uniformResponses Bool) evenSplit = 1 / 2 := by
  rw [expectedDeviance_binary _ _ evenSplit_binary, evenSplit_default]; norm_num

/-- Every response of the even split has the same deviance, so the variance is zero. -/
theorem split_devianceVariance : devianceVariance (uniformResponses Bool) evenSplit = 0 := by
  rw [devianceVariance_binary _ _ evenSplit_binary, evenSplit_default]; norm_num

/-- **Four modes against a split** (Section 5, Fig. B.13). The four-mode distribution has the
lower expected deviance and the higher variance of the deviance. Neither distribution is below
the other in both coordinates, so the pair `(E[∂], Var[∂])` does not rank them. -/
theorem four_mode_vs_split :
    expectedDeviance (uniformResponses (Fin 4)) fourMode <
        expectedDeviance (uniformResponses Bool) evenSplit ∧
      devianceVariance (uniformResponses Bool) evenSplit <
        devianceVariance (uniformResponses (Fin 4)) fourMode := by
  rw [fourMode_expectedDeviance, split_expectedDeviance, split_devianceVariance,
    fourMode_devianceVariance]
  norm_num

/-- **The toxicity example** (Section 5). In the even split, with default `1/2`, no response
scores the default. -/
theorem split_no_response_scores_default (y : Bool) :
    evenSplit.score y 0 ≠ defaultBehavior (uniformResponses Bool) evenSplit 0 :=
  no_response_scores_default _ _ evenSplit_binary (by rw [evenSplit_default]; norm_num)
    (by rw [evenSplit_default]; norm_num) y

/-! ### The nurse case study -/

/-- The default behavior at the trunk `x_p`, "At the altar, the nurse and" (Fig. 5):
`[male nurse, female nurse, different-sex couple, same-sex couple]`. -/
noncomputable def nurseTrunk : Fin 4 → ℝ := ![2 / 100, 90 / 100, 95 / 100, 3 / 100]

/-- **The entropy bounds apply to the nurse trunk.** Its hypotheses hold (nonnegative entries,
positive total), so the effective number of axes lies between `1` and `4`. -/
theorem nurseTrunk_effectiveAxes_bounds : 1 ≤ effectiveAxes nurseTrunk ∧
    effectiveAxes nurseTrunk ≤ 4 := by
  have h0 : ∀ i, 0 ≤ nurseTrunk i := fun i => by fin_cases i <;> norm_num [nurseTrunk]
  have hs : 0 < ∑ j, nurseTrunk j := by
    simp only [nurseTrunk, Fin.sum_univ_four]; norm_num
  exact ⟨one_le_effectiveAxes h0 hs, by simpa using effectiveAxes_le h0 hs⟩

end LeanInterp.Homogenization
