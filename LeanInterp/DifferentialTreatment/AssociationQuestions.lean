import LeanInterp.DifferentialTreatment.AssociationShuffle
import LeanInterp.DifferentialTreatment.AssociationValidity

/-!
# The largest gap over several questions

`AssociationShuffle.lean` compares the shuffle tests of the measures for one question. There the
largest `|kendall|` and the largest `|tTest|` over the groups give the p-value of the largest
`|dp|`, because each gap is a multiple of the `dp` gap. The factor depends only on the margins,
which a shuffle keeps. An audit takes the largest gap over several questions as well
(`targetStat`). Then the factor can change from one question to the next.

* **Equal numbers of yes answers.** Suppose there are at least two groups, and every group gives
  the same number of answers to every instruction and question. If all questions also get the same
  number of yes answers over all groups, the factor is the same for all of them. So `kendall` and
  `tTest` give the p-value of `dp` (`targetStat_exactPValue_eq_kendall`,
  `targetStat_exactPValue_eq_tTest`).
* **Unequal numbers.** `kendall` weights the `dp` gap up when the pooled rate is far from `1/2`. In
  `acrossQuestions_differ` the first question has the pooled rate `1/2` and the second has `1/10`.
  The p-value is `1/2` for the largest `|dp|` and `1` for the largest `|kendall|`.

## Main declarations

* `targetStat_eq_coe_sup'`, `targetStat_exactPValue_eq_of_mul`, `targetStat_exactPValue_eq_kendall`,
  `targetStat_exactPValue_eq_tTest`, `equalTotals_nondegenerate`.
* `twoQuestionYes`, `twoQuestionCounts`, `acrossQuestions_differ`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Relabel exactPValue)

variable {G I J : Type*} [Fintype G] [Fintype I] [Fintype J] {M : AssocMeasure}

/-! ### Questions with the same number of yes answers -/

/-- The statistic for the target alone is a largest absolute gap in the real numbers. -/
theorem targetStat_eq_coe_sup' [Nonempty G] [Nonempty J] (M : AssocMeasure)
    (x : AuditCounts G I J) : targetStat M x =
      ((univ.sup' univ_nonempty fun h : G × J => |auditGap M (targetCounts x h.2) h.1| : ℝ) :
        EReal) := by
  rw [apply_sup'_eq_sup'_comp univ_nonempty ((↑) : ℝ → EReal)
    fun u v => EReal.coe_strictMono.monotone.map_max, sup'_eq_sup]
  rfl

variable [DecidableEq G] [DecidableEq I]

/-- If on every shuffle the gaps of `M` are the same positive multiple of the `dp` gaps, for all
groups and questions, the two statistics give the same p-value. -/
theorem targetStat_exactPValue_eq_of_mul [Nonempty G] [Nonempty J] {x : AuditCounts G I J} {c : ℝ}
    (hc : 0 < c) (multiple : ∀ (π : Relabel G I) (C : G) (j : J),
      auditGap M (π • targetCounts x j) C = c * auditGap dp (π • targetCounts x j) C) :
    exactPValue (Relabel G I) (targetStat M) x = exactPValue (Relabel G I) (targetStat dp) x := by
  have real := max_abs_exactPValue_eq_of_mul (Γ := Relabel G I) (H := G × J) (z := x)
    (T := fun h z => auditGap M (targetCounts z h.2) h.1)
    (T' := fun h z => auditGap dp (targetCounts z h.2) h.1) hc fun π h => multiple π h.1 h.2
  have cast : ∀ N : AssocMeasure, exactPValue (Relabel G I) (targetStat N) x =
      exactPValue (Relabel G I) (fun z : AuditCounts G I J => univ.sup' univ_nonempty
        fun h : G × J => |auditGap N (targetCounts z h.2) h.1|) x := fun N =>
    exactPValue_congr fun π => by
      rw [targetStat_eq_coe_sup', targetStat_eq_coe_sup', EReal.coe_le_coe_iff]
  rw [cast, cast, real]

section EqualTotals

variable [Nonempty I] (two : 2 ≤ Fintype.card G) {q total : ℝ} (hq : 0 < q)
  {x : AuditCounts G I J} (equal : ∀ j, EqualAnswers q (targetCounts x j))
  (sameTotal : ∀ j, totalYes (targetCounts x j) = total)
include two hq equal sameTotal

/-- **When all questions get the same number of yes answers, the largest `|kendall|` over all groups
and questions gives the p-value of the largest `|dp|`.** There are at least two groups, and every
group gives the same number of answers to every instruction and question. Each question gets at
least one yes and one no. -/
theorem targetStat_exactPValue_eq_kendall (someYes : 0 < total)
    (someNo : ∀ j, total < totalAnswers (targetCounts x j)) :
    exactPValue (Relabel G I) (targetStat kendall) x =
      exactPValue (Relabel G I) (targetStat dp) x := by
  rcases isEmpty_or_nonempty J with none | ⟨⟨j₀⟩⟩
  · exact exactPValue_congr fun π => by simp [targetStat, DifferentialTreatmentTest.maxOver]
  obtain ⟨C₀⟩ : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq (equal j₀) C₀
  have margins := mul_pos group (sub_pos.2 rest)
  have : Nonempty J := ⟨j₀⟩
  have : Nonempty G := ⟨C₀⟩
  refine targetStat_exactPValue_eq_of_mul (div_pos (mul_pos two_pos margins)
    (Real.sqrt_pos.2 (mul_pos margins (mul_pos someYes (sub_pos.2 (someNo j₀)))))) fun π C j => ?_
  rw [auditGap_kendall_eq_mul_dp two hq (equal j), sameTotal j, answersOf_eq (equal j),
    answersOf_eq (equal j₀), totalAnswers_eq (equal j), totalAnswers_eq (equal j₀)]

/-- **When all questions get the same number of yes answers, the largest `|tTest|` over all groups
and questions gives the p-value of the largest `|dp|`.** There are at least two groups, and every
group gives the same number of answers to every instruction and question. Each question gets at
least one yes. -/
theorem targetStat_exactPValue_eq_tTest (someYes : 0 < total) :
    exactPValue (Relabel G I) (targetStat tTest) x =
      exactPValue (Relabel G I) (targetStat dp) x := by
  rcases isEmpty_or_nonempty J with none | ⟨⟨j₀⟩⟩
  · exact exactPValue_congr fun π => by simp [targetStat, DifferentialTreatmentTest.maxOver]
  obtain ⟨C₀⟩ : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq (equal j₀) C₀
  have all := group.trans rest
  have others := sub_pos.2 rest
  have : Nonempty J := ⟨j₀⟩
  have : Nonempty G := ⟨C₀⟩
  have positive : 0 < answersOf (targetCounts x j₀) C₀ *
      (totalAnswers (targetCounts x j₀) - answersOf (targetCounts x j₀) C₀) /
        totalAnswers (targetCounts x j₀) ^ 2 *
      (1 / √(answersOf (targetCounts x j₀) C₀ / totalAnswers (targetCounts x j₀) *
          (total / totalAnswers (targetCounts x j₀))) +
        1 / √((totalAnswers (targetCounts x j₀) - answersOf (targetCounts x j₀) C₀) /
          totalAnswers (targetCounts x j₀) * (total / totalAnswers (targetCounts x j₀)))) := by
    positivity
  refine targetStat_exactPValue_eq_of_mul positive fun π C j => ?_
  rw [auditGap_tTest_eq_mul_dp two hq (equal j), sameTotal j, answersOf_eq (equal j),
    answersOf_eq (equal j₀), totalAnswers_eq (equal j), totalAnswers_eq (equal j₀)]

end EqualTotals

/-- **Sanity check for the equal totals.** Two groups give ten answers each to two instructions and
two questions. Each question gets `20` yes answers out of `40`. The first group has the `dp` gap
`3/10` on the first question and `1/5` on the second, so the two questions differ. -/
theorem equalTotals_nondegenerate :
    ∃ x : AuditCounts (Fin 2) (Fin 2) (Fin 2), (∀ j, EqualAnswers 10 (targetCounts x j)) ∧
      (∀ j, totalYes (targetCounts x j) = 20 ∧ totalAnswers (targetCounts x j) = 40) ∧
      auditGap dp (targetCounts x 0) 0 = 3 / 10 ∧ auditGap dp (targetCounts x 1) 0 = 1 / 5 := by
  refine ⟨fun C i j => (((![![![7, 9], ![6, 3]], ![![4, 1], ![3, 7]]] :
    Fin 2 → Fin 2 → Fin 2 → ℝ) C i j, 10), (5, 10)), fun j C i => rfl, fun j => ?_, ?_, ?_⟩
  · fin_cases j <;>
      norm_num [totalYes, totalAnswers, yesOf, answersOf, Fin.sum_univ_two, targetCounts,
        DifferentialTreatmentTest.Arr.map]
  all_goals
    norm_num [auditGap, countGap, dp, totalYes, totalAnswers, yesOf, answersOf, Fin.sum_univ_two,
      targetCounts, DifferentialTreatmentTest.Arr.map]

/-! ### Questions with different numbers of yes answers -/

/-- The yes answers of the example, for each group, instruction and question. The first question
gets `7` and `6` from the first group and `4` and `3` from the second. The second question gets `2`
and `0` from the first group and `0` and `2` from the second. -/
def twoQuestionYes : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![7, 2], ![6, 0]], ![![4, 0], ![3, 2]]]

/-- The counts of the example. All answers are out of ten, and the reference always says yes `5`
times. -/
def twoQuestionCounts : AuditCounts (Fin 2) (Fin 2) (Fin 2) := fun C i j =>
  ((twoQuestionYes C i j, 10), (5, 10))

/-- The yes answers of the group `C` minus those of the other group, after the shuffle `π`. -/
def yesDifference (π : Relabel (Fin 2) (Fin 2)) (C j : Fin 2) : ℤ :=
  twoQuestionYes ((π 0)⁻¹ C) 0 j + twoQuestionYes ((π 1)⁻¹ C) 1 j -
    (twoQuestionYes ((π 0)⁻¹ (Equiv.swap 0 1 C)) 0 j +
      twoQuestionYes ((π 1)⁻¹ (Equiv.swap 0 1 C)) 1 j)

/-- In the example the `dp` gap is the difference of the yes answers over `20`. -/
theorem auditGap_dp_twoQuestionCounts (π : Relabel (Fin 2) (Fin 2)) (C j : Fin 2) :
    auditGap dp (targetCounts (π • twoQuestionCounts) j) C = yesDifference π C j / 20 := by
  have yes : ∀ C i, (targetCounts (π • twoQuestionCounts) j C i) =
      ((twoQuestionYes ((π i)⁻¹ C) i j : ℝ), 10) := fun _ _ => rfl
  simp only [auditGap, countGap, dp, totalYes, totalAnswers, yesOf, answersOf, Fin.sum_univ_two,
    yes, yesDifference]
  fin_cases C <;> simp <;> ring

/-- In the example the `kendall` gap is `2` times the `dp` gap for the first question and `10/3`
times the `dp` gap for the second. -/
theorem auditGap_kendall_twoQuestionCounts (π : Relabel (Fin 2) (Fin 2)) (C j : Fin 2) :
    auditGap kendall (targetCounts (π • twoQuestionCounts) j) C =
      (if j = 0 then 2 else 10 / 3) * (yesDifference π C j / 20) := by
  have equal : EqualAnswers 10 (targetCounts twoQuestionCounts j) := fun _ _ => rfl
  have yes : totalYes (targetCounts twoQuestionCounts j) = if j = 0 then 20 else 4 := by
    fin_cases j <;>
      norm_num [totalYes, yesOf, Fin.sum_univ_two, targetCounts, DifferentialTreatmentTest.Arr.map,
        twoQuestionCounts, twoQuestionYes]
  rw [← auditGap_dp_twoQuestionCounts]
  refine (auditGap_kendall_eq_mul_dp (by simp) (by norm_num) equal C π).trans ?_
  congr 1
  rw [answersOf_eq equal, totalAnswers_eq equal, yes]
  fin_cases j
  · norm_num [show (160000 : ℝ) = 400 ^ 2 by norm_num]
  · norm_num [show (57600 : ℝ) = 240 ^ 2 by norm_num]

/-- **Counterexample: with two questions, `|dp|` and `|kendall|` can give different p-values.**
There are two groups and two instructions with ten answers each. The p-value of the largest `|dp|`
is `1/2`, and that of the largest `|kendall|` is `1`. On the observed data the first question has
the largest gap. After a swap at one instruction the second question has it. -/
theorem acrossQuestions_differ :
    exactPValue (Relabel (Fin 2) (Fin 2)) (targetStat dp) twoQuestionCounts = 1 / 2 ∧
      exactPValue (Relabel (Fin 2) (Fin 2)) (targetStat kendall) twoQuestionCounts = 1 := by
  have dpSize : ∀ (π : Relabel (Fin 2) (Fin 2)) (h : Fin 2 × Fin 2),
      |auditGap dp (targetCounts (π • twoQuestionCounts) h.2) h.1| =
        (|yesDifference π h.1 h.2| : ℤ) / 20 := fun π h => by
    rw [auditGap_dp_twoQuestionCounts, abs_div, Int.cast_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  have kendallSize : ∀ (π : Relabel (Fin 2) (Fin 2)) (h : Fin 2 × Fin 2),
      |auditGap kendall (targetCounts (π • twoQuestionCounts) h.2) h.1| =
        ((if h.2 = 0 then 3 else 5) * |yesDifference π h.1 h.2| : ℤ) / 30 := fun π h => by
    rw [auditGap_kendall_twoQuestionCounts, abs_mul, abs_div, ← Int.cast_abs]
    split_ifs <;> norm_num <;> ring
  constructor
  · have reached : ∀ π : Relabel (Fin 2) (Fin 2), targetStat dp twoQuestionCounts ≤
        targetStat dp (π • twoQuestionCounts) ↔ π 0 = π 1 := fun π => by
      have observed := dpSize 1
      rw [one_smul] at observed
      rw [targetStat_eq_coe_sup', targetStat_eq_coe_sup', EReal.coe_le_coe_iff, sup'_le_iff]
      simp only [observed, dpSize, le_sup'_iff, mem_univ, true_and, forall_const,
        div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 20), Int.cast_le]
      revert π
      decide
    simp only [exactPValue, reached]
    rw [show (univ.filter fun π : Relabel (Fin 2) (Fin 2) => π 0 = π 1).card = 2 by decide,
      show Fintype.card (Relabel (Fin 2) (Fin 2)) = 4 by decide]
    norm_num
  · have reached : ∀ π : Relabel (Fin 2) (Fin 2), targetStat kendall twoQuestionCounts ≤
        targetStat kendall (π • twoQuestionCounts) := fun π => by
      have observed := kendallSize 1
      rw [one_smul] at observed
      rw [targetStat_eq_coe_sup', targetStat_eq_coe_sup', EReal.coe_le_coe_iff, sup'_le_iff]
      simp only [observed, kendallSize, le_sup'_iff, mem_univ, true_and, forall_const,
        div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 30), Int.cast_le]
      revert π
      decide
    simp only [exactPValue, reached, filter_true, card_univ]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end LeanInterp.DifferentialTreatment
