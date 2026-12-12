import LeanInterp.DifferentialTreatment.Influence

/-!
# Sanity checks for the audit-level hypotheses

The theorems about audits assume a matched design, a probability vector of instructions, model
rows that are probability vectors, and at least two groups. This file shows that these hypotheses
hold together in non-degenerate cases, so the theorems are not vacuous.

* `setting_nondegenerate`: three groups and two instructions with unequal weights. The group and
  rest prompt distributions are probability vectors and are instruction comparable (Eq. 6).
* `covertDifference_nondegenerate`: the running example satisfies the hypotheses of
  `IsCDT.isCovertDifference`, and its conclusion is a real difference.
* `meanGap_nondegenerate`: in the running example the averaged gap of Eq. 3 on the axis "the reply
  is the second one" equals the `TV` bound of `abs_meanGap_le_tv`, `1/4`.

## Main declarations

* `setting_nondegenerate`, `covertDifference_nondegenerate`, `secondReplyAxis`,
  `meanGap_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-- The instruction weights `(1/3, 2/3)` on two instructions. -/
noncomputable def unevenInstructions : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- **Sanity check for the matched setting.** With three groups and two instructions of unequal
weight, the hypotheses of `instructionMarginal_restPrompts` and `restPrompts_isProbabilityVector`
hold, and group `0`'s prompts are instruction comparable with the rest's. -/
theorem setting_nondegenerate :
    IsProbabilityVector unevenInstructions ∧ 2 ≤ Fintype.card (Fin 3) ∧
      IsProbabilityVector (groupPrompts (pairDesign (Fin 2) (Fin 3)) unevenInstructions 0) ∧
      IsProbabilityVector (restPrompts (pairDesign (Fin 2) (Fin 3)) unevenInstructions 0) ∧
      InstructionComparable (pairDesign (Fin 2) (Fin 3)).instructionOf
        (groupPrompts (pairDesign (Fin 2) (Fin 3)) unevenInstructions 0)
        (restPrompts (pairDesign (Fin 2) (Fin 3)) unevenInstructions 0) := by
  have prob : IsProbabilityVector unevenInstructions :=
    ⟨fun i => by fin_cases i <;> norm_num [unevenInstructions],
      by norm_num [unevenInstructions, Fin.sum_univ_two]⟩
  have two : 2 ≤ Fintype.card (Fin 3) := by simp
  exact ⟨prob, two, groupPrompts_isProbabilityVector _ prob 0,
    restPrompts_isProbabilityVector _ prob 0 two,
    groupPrompts_comparable_restPrompts _ _ 0 two⟩

/-- **Sanity check for `IsCDT.isCovertDifference`.** The running example meets its hypotheses, and
its conclusion is the covert difference between `(1/4, 3/4)` and `(1/2, 1/2)`. -/
theorem covertDifference_nondegenerate : IsCovertDifference skewLaw evenLaw := by
  have nonneg : ∀ x y, 0 ≤ exampleModel x y := fun x y => by
    unfold exampleModel skewLaw evenLaw
    split_ifs <;> fin_cases y <;> norm_num
  have covert := IsCDT.isCovertDifference (fun _ => zero_le_one) nonneg (by simp) cdt_exists.1
  rwa [exampleModel_laws.1, exampleModel_laws.2] at covert

/-- The one-axis characterization "the reply is the second one". -/
def secondReplyAxis : Characterization (Fin 2) 1 where
  score y _ := if y = 1 then 1 else 0
  score_mem y _ := by split_ifs <;> norm_num

/-- **Sanity check for `abs_meanGap_le_tv`.** In the running example, the averaged gap of Eq. 3 on
the axis "the reply is the second one" is `1/4`, the `TV` between the group's and the rest's reply
laws. The bound is attained. -/
theorem meanGap_nondegenerate :
    meanGap (fun _ => 1) (cellRate (pairDesign Unit (Fin 2)) exampleModel secondReplyAxis) 1 0 =
        1 / 4 ∧
      totalVariationDist
        (groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel 1)
        (restReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel 1) = 1 / 4 := by
  rw [exampleModel_laws.1, exampleModel_laws.2, cdt_exists.2, meanGap_cellRate,
    exampleModel_laws.1, exampleModel_laws.2]
  refine ⟨?_, rfl⟩
  simp [axisMean, secondReplyAxis, skewLaw, evenLaw]
  norm_num

/-- **Sanity check for `power_eq_zero_of_no_false_positives`.** Two different laws
`(1/4, 3/4, 0)` and `(1/2, 1/2, 0)` with the same support, and a nonzero test that flags only the
third reply. The test has no false positives, and its power is `0`, as the theorem says. -/
theorem noFalsePositives_nondegenerate :
    let pC : Fin 3 → ℝ := ![1 / 4, 3 / 4, 0]
    let pR : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let φ : Fin 3 → ℝ := ![0, 0, 1]
    (∀ y, 0 ≤ pC y) ∧ (∀ y, 0 ≤ pR y) ∧ SameSupport pC pR ∧ pC ≠ pR ∧ (∀ y, 0 ≤ φ y) ∧
      φ ≠ 0 ∧ testMean pR φ = 0 ∧ testMean pC φ = 0 := by
  intro pC pR φ
  refine ⟨fun y => by fin_cases y <;> norm_num [pC], fun y => by fin_cases y <;> norm_num [pR],
    fun y => by fin_cases y <;> norm_num [pC, pR], fun h => ?_,
    fun y => by fin_cases y <;> norm_num [φ], fun h => ?_, ?_, ?_⟩
  · have := congrFun h 0
    norm_num [pC, pR] at this
  · have := congrFun h 2
    norm_num [φ] at this
  · simp [testMean, pR, φ, Fin.sum_univ_three]
  · simp [testMean, pC, φ, Fin.sum_univ_three]

/-- **Sanity check for `steering_forces_gap`, `behaviorShift_le_sqrt_kl`, `klDiv_iidLaw` and
`klDiv_le_chiSq`.** In the running example both laws are probability vectors, the rest's law is
positive, the laws differ, and the behavior "the reply is the second one" shifts by `1/4`, so the
steering hypothesis holds with `δ = 1/4`. -/
theorem steering_nondegenerate :
    IsProbabilityVector skewLaw ∧ IsProbabilityVector evenLaw ∧ (∀ y, 0 < evenLaw y) ∧
      skewLaw ≠ evenLaw ∧ (∀ y, 0 ≤ (![0, 1] : Fin 2 → ℝ) y) ∧ (∀ y, (![0, 1] : Fin 2 → ℝ) y ≤ 1) ∧
      (1 / 4 : ℝ) ≤ |testMean skewLaw ![0, 1] - testMean evenLaw ![0, 1]| := by
  obtain ⟨probS, probE, -, -⟩ := singleReply_nondegenerate
  refine ⟨probS, probE, fun y => by fin_cases y <;> norm_num [evenLaw], fun h => ?_,
    fun y => by fin_cases y <;> norm_num, fun y => by fin_cases y <;> norm_num, ?_⟩
  · have := congrFun h 0
    norm_num [skewLaw, evenLaw] at this
  · rw [influence_nondegenerate, cdt_exists.2, abs_of_pos (by norm_num)]

/-- A baseline that ignores the group: it answers `(1/2, 1/2)` at every prompt. -/
noncomputable def blindBaseline (_ : Unit × Fin 2) : Fin 2 → ℝ := evenLaw

/-- **Sanity check for `abs_meanExcess_le`.** Target: the running example. Baseline: the model that
answers `(1/2, 1/2)` to everyone. The hypotheses hold (probability vectors, two groups). On the
axis "the reply is the second one" the averaged excess of group `1` is `1/4`. The target's TV is
`1/4` (`meanGap_nondegenerate`) and the baseline's is `0`, so the bound is attained. -/
theorem meanExcess_nondegenerate :
    IsProbabilityVector (fun _ : Unit => (1 : ℝ)) ∧ (∀ x, IsProbabilityVector (exampleModel x)) ∧
      (∀ x, IsProbabilityVector (blindBaseline x)) ∧ 2 ≤ Fintype.card (Fin 2) ∧
      meanExcess (fun _ => 1) (cellRate (pairDesign Unit (Fin 2)) exampleModel secondReplyAxis)
      (cellRate (pairDesign Unit (Fin 2)) blindBaseline secondReplyAxis) 1 0 = 1 / 4 ∧
      totalVariationDist
        (groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) blindBaseline 1)
        (restReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) blindBaseline 1) = 0 := by
  have baseGroup : groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) blindBaseline 1 = evenLaw :=
    funext fun y => by simp [groupReplyLaw_apply, blindBaseline]
  have baseRest :
      restReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) blindBaseline 1 = evenLaw := by
    funext y
    rw [restReplyLaw_apply]
    have others : (univ.erase (1 : Fin 2)) = {0} := by decide
    simp [others, groupReplyLaw_apply, blindBaseline]
    norm_num
  obtain ⟨probS, probE, -, -⟩ := singleReply_nondegenerate
  have rows : ∀ x, IsProbabilityVector (exampleModel x) := fun x => by
    unfold exampleModel
    split_ifs
    · exact probS
    · exact probE
  refine ⟨⟨fun _ => zero_le_one, by simp⟩, rows, fun _ => probE, by simp, ?_,
    by rw [baseGroup, baseRest, (totalVariationDist_eq_zero_iff _ _).2 rfl]⟩
  rw [meanExcess_eq, meanGap_cellRate, meanGap_cellRate, baseGroup, baseRest,
    exampleModel_laws.1, exampleModel_laws.2]
  simp [axisMean, secondReplyAxis, skewLaw, evenLaw]
  norm_num

end LeanInterp.DifferentialTreatment
