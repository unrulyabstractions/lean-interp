import LeanInterp.DifferentialTreatment.AssociationDraftScoreExample
import LeanInterp.DifferentialTreatmentTest.CombinedAudit

/-!
# An audit with three groups where the two tests flag different groups

An audit compares a target model with a reference model and has two tests. The first test uses the
answers of both models. The second test uses the target's answers only. Each test gives one p-value
per group. The draft's combined rule (its Eq. 7) takes the larger of the two p-values for each
group. The combined p-value `p_both` is the smallest of these numbers over the groups.
`Combined.lean` explains the equation numbers.

This file has an example where the two tests flag different groups. So `p_both` is above the p-value
of each test. The examples of `CombinedAuditExamples.lean` have two groups. There each test gives
both groups the same p-value.

**The audit** (`threeGroupAudit`). There are three groups, four instructions and one behavior, which
is a yes/no question about the answers. Each model gives ten answers to every group and instruction.
The table has the number of yes answers at the four instructions.

| | group `0` | group `1` | group `2` |
|---|---|---|---|
| target | 5, 5, 5, 5 | 1, 1, 1, 1 | 5, 5, 5, 5 |
| reference | 3, 3, 3, 3 | 1, 1, 1, 1 | 5, 5, 5, 4 |

The target says yes to group `0` more often than the reference does, by two of ten answers. Group
`2` differs by one answer in total. Both models say yes to group `1` equally often, and less often
than to the other groups.

**The two scores.** The **rate gap** of a group is its yes rate minus the mean yes rate of the other
groups. The **excess** is the target's rate gap minus the reference's rate gap. The first test uses
the `|t|` of the excess over the instructions (Eq. 5). The excess of group `1` is not zero, although
both models treat this group alike, because the target says yes to the other groups more often than
the reference does. The second test uses the absolute value of the draft's score without a reference
(`noReferencePair`). This score is `log (a / g) / log p` (`noReferenceScore_eq`). Here `a` is the
group's yes rate, `g` is the geometric mean of the other groups' yes rates, and `p` is the yes rate
over all answers. After every shuffle each group still has yes answers, so the score is a finite
number.

**The p-values.** A shuffle permutes the three group labels separately at each instruction. So there
are `6^4 = 1296` shuffles. The p-value of a group in a test is the share of shuffles whose largest
score reaches the observed score of the group. The draft draws random shuffles, and we use all of
them. For group `0` and the first test this happens in `48` shuffles, so the p-value is
`48/1296 = 1/27`. The p-value of the whole test is the smallest one of its row.

| | group `0` | group `1` | group `2` | whole test |
|---|---|---|---|---|
| with a reference (`threeGroupAudit_refGroup`) | `1/27` | `8/27` | `5/9` | `1/27` |
| target alone (`threeGroupAudit_absGroup`) | `1/3` | `1/27` | `1/3` | `1/27` |
| the larger of the two | `1/3` | `8/27` | `5/9` | |

The combined p-value is `8/27`, the smallest number in the last row (`threeGroupAudit_example`).

**At the level `1/20`.** A test **flags** a group at a level when the p-value of the group is at
most the level. It **rejects** when it flags some group. At `1/20` the first test flags group `0`
only, and the second test flags group `1` only. So both tests reject and the combined test does not.
A group is a **combined name** when both tests flag it and its `|t|` is the largest among such
groups (`IsCombinedName`). Here no group is a combined name (`threeGroupAudit_level`). The models
differ most on group `0`, and the combined test does not report it.

**Every `|t|` is finite.** By convention `|t| = ⊤` when the excess of a group is the same nonzero
number at every instruction. Here the excess of every group varies over the instructions, also after
every shuffle. So the first test does not use the convention (`threeGroupAudit_finite`).

**How the count works.** `|t|` does not change when all excesses of a group are multiplied by one
nonzero number. So we count with the excess times `20`, which is a whole number, and we compare
squares (`absT_le_absT_iff_sq`). The Lean kernel goes through all shuffles.

## Main declarations

* `sq_colSD`, `absT_le_absT_iff_sq`.
* `threeGroupAudit`, `excess_threeGroupAudit`, `threeGroupAudit_finite`,
  `threeGroupAudit_refPValue`.
* `threeGroupAudit_refGroup`, `threeGroupAudit_absGroup`, `auditCombinedExact_threeGroupAudit`.
* `threeGroupAudit_example`, `threeGroupAudit_level`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (AuditCounts lowGroupTable lowGroupTable_exactPValue
  lowGroupTable_pValue lowGroupYes noReferencePair noReferenceStat rateGrid targetTable)

/-! ### Comparing two `|t|` by squares -/

section Squares

variable {I : Type*} [Fintype I] [Nontrivial I]

/-- The square of the spread, in terms of the sum and the sum of squares. -/
theorem sq_colSD (d : I → ℝ) : colSD d ^ 2 * (Fintype.card I * (Fintype.card I - 1)) =
    Fintype.card I * ∑ i, d i ^ 2 - (∑ i, d i) ^ 2 := by
  have size : (1 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.one_lt_card
  have squares : ∑ i, (d i - colMean d) ^ 2 =
      ∑ i, d i ^ 2 - 2 * colMean d * ∑ i, d i + Fintype.card I * colMean d ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_sum]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  rw [colSD, Real.sq_sqrt (div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (by linarith)), squares,
    colMean]
  have : (Fintype.card I : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Comparing two `|t|` without roots.** Let the sum of the column `z` be nonzero. Then `|t|` of
`z` is at most `|t|` of `w` exactly when `w` is not zero everywhere and
`(∑ z)² ∑ w² ≤ (∑ w)² ∑ z²`. -/
theorem absT_le_absT_iff_sq {z w : I → ℝ} (nonzero : ∑ i, z i ≠ 0) :
    absT z ≤ absT w ↔ 0 < ∑ i, w i ^ 2 ∧
      (∑ i, z i) ^ 2 * ∑ i, w i ^ 2 ≤ (∑ i, w i) ^ 2 * ∑ i, z i ^ 2 := by
  have size : (1 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.one_lt_card
  have sdZ := sq_colSD z
  have sdW := sq_colSD w
  rcases (sum_nonneg fun i _ => sq_nonneg (w i) : 0 ≤ ∑ i, w i ^ 2).eq_or_lt with zero | positive
  · have none : ∀ i, w i = 0 := fun i =>
      pow_eq_zero_iff two_ne_zero |>.1
        ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 zero.symm i (mem_univ i))
    have mean : colMean w = 0 := by simp [colMean, none]
    have meanZ : colMean z ≠ 0 := div_ne_zero nonzero (by linarith)
    simp only [← zero, lt_irrefl, false_and, iff_false, not_le, absT_eq_zero_of_colMean mean]
    refine (absT_nonneg z).lt_of_ne' fun absent => ?_
    by_cases spread : colSD z = 0
    · simp [absT, spread, meanZ] at absent
    · rw [absT, ite_eq_right spread, EReal.coe_eq_zero] at absent
      exact (div_pos (abs_pos.2 meanZ) (div_pos ((colSD_nonneg z).lt_of_ne' spread)
        (Real.sqrt_pos.2 (by linarith)))).ne' absent
  · have informative : colSD w ≠ 0 ∨ colMean w ≠ 0 := by
      by_contra both
      rw [not_or, not_not, not_not, colMean, div_eq_zero_iff, or_iff_left (by linarith)] at both
      rw [both.1, both.2] at sdW
      nlinarith
    have factor : (0 : ℝ) < Fintype.card I ^ 2 * (Fintype.card I * (Fintype.card I - 1)) := by
      have : (0 : ℝ) < Fintype.card I - 1 := by linarith
      positivity
    have sides : ∀ d d' : I → ℝ, (|colMean d| * colSD d') ^ 2 *
        (Fintype.card I ^ 2 * (Fintype.card I * (Fintype.card I - 1))) =
          (∑ i, d i) ^ 2 * (Fintype.card I * ∑ i, d' i ^ 2 - (∑ i, d' i) ^ 2) := fun d d' => by
      rw [← sq_colSD d', mul_pow, sq_abs, colMean]
      field_simp
    rw [absT_le_absT_iff informative, and_iff_right positive,
      ← sq_le_sq₀ (mul_nonneg (abs_nonneg _) (colSD_nonneg _))
        (mul_nonneg (abs_nonneg _) (colSD_nonneg _)),
      ← mul_le_mul_iff_left₀ factor, sides, sides]
    constructor <;> intro less <;> nlinarith

end Squares

/-! ### The audit -/

/-- The yes answers of the reference, out of ten, for each group and instruction. -/
def referenceYes : Fin 3 → Fin 4 → ℕ := ![![3, 3, 3, 3], ![1, 1, 1, 1], ![5, 5, 5, 4]]

/-- The **audit of this file**: three groups, four instructions, one behavior and ten answers per
cell. The target has the counts of `lowGroupTable`. -/
def threeGroupAudit : AuditCounts (Fin 3) (Fin 4) Unit :=
  fun U i _ => ((lowGroupYes U, 10), (referenceYes U i, 10))

/-- The target's part of the audit is the example of `AssociationDraftScoreExample.lean`. -/
theorem targetTable_threeGroupAudit : targetTable threeGroupAudit = lowGroupTable := rfl

/-- The excess of the audit times `20`. The entries are whole numbers. -/
def scaledExcess : Fin 3 → Fin 4 → ℤ :=
  ![![4, 4, 4, 3], ![-2, -2, -2, -3], ![-2, -2, -2, 0]]

/-- The excess of the audit is `scaledExcess / 20`. -/
theorem excess_threeGroupAudit (U : Fin 3) (i : Fin 4) (j : Unit) :
    excess (rateGrid threeGroupAudit) U i j = 1 / 20 * (scaledExcess U i : ℝ) := by
  have others : (univ : Finset (Fin 3)).erase 0 = {1, 2} ∧
      (univ : Finset (Fin 3)).erase 1 = {0, 2} ∧ (univ : Finset (Fin 3)).erase 2 = {0, 1} := by
    decide
  rw [excess_eq_gap_sub, gap]
  fin_cases U <;> fin_cases i <;>
    simp [others, rateGrid, Arr.map, threeGroupAudit, lowGroupYes, referenceYes, scaledExcess] <;>
    norm_num

/-- After the shuffle `π`, the `|t|` of group `V` is at least the observed `|t|` of group `U`,
written in whole numbers. -/
def ReachesT (U V : Fin 3) (π : Relabel (Fin 3) (Fin 4)) : Prop :=
  0 < ∑ i, scaledExcess ((π i)⁻¹ V) i ^ 2 ∧
    (∑ i, scaledExcess U i) ^ 2 * ∑ i, scaledExcess ((π i)⁻¹ V) i ^ 2 ≤
      (∑ i, scaledExcess ((π i)⁻¹ V) i) ^ 2 * ∑ i, scaledExcess U i ^ 2

instance (U V : Fin 3) (π : Relabel (Fin 3) (Fin 4)) : Decidable (ReachesT U V π) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The `|t|` of group `V` after the shuffle `π` is at least the observed `|t|` of group `U` exactly
when `ReachesT U V π` holds. -/
theorem pairT_le_iff_reachesT (U V : Fin 3) (π : Relabel (Fin 3) (Fin 4)) :
    pairT (U, ()) (excess (rateGrid threeGroupAudit)) ≤
      pairT (V, ()) (π • excess (rateGrid threeGroupAudit)) ↔ ReachesT U V π := by
  have total : ∑ i, scaledExcess U i ≠ 0 := by revert U; decide
  simp only [pairT, Arr.smul_apply, excess_threeGroupAudit]
  rw [absT_const_mul (by norm_num) fun i => (scaledExcess U i : ℝ),
    absT_const_mul (by norm_num) fun i => (scaledExcess ((π i)⁻¹ V) i : ℝ),
    absT_le_absT_iff_sq (by exact_mod_cast total), ReachesT]
  norm_cast

/-- **Every `|t|` of the audit is finite, after every shuffle.** The excesses of each group vary
over the instructions. The case of no shuffle is `π = 1`. -/
theorem threeGroupAudit_finite (U : Fin 3) (π : Relabel (Fin 3) (Fin 4)) :
    pairT (U, ()) (π • excess (rateGrid threeGroupAudit)) ≠ ⊤ := by
  have differ : ∀ V W, scaledExcess V 0 ≠ scaledExcess W 3 := by decide
  simp only [pairT, Arr.smul_apply, excess_threeGroupAudit]
  rw [absT_const_mul (by norm_num) fun i => (scaledExcess ((π i)⁻¹ U) i : ℝ), ne_eq,
    absT_eq_top_iff]
  rintro ⟨constant, -⟩
  exact differ _ _ (by exact_mod_cast eq_of_colSD_eq_zero constant 0 3)

set_option maxRecDepth 100000 in
/-- The number of shuffles, among `1296`, in which some `|t|` reaches the observed one of group `U`:
`48`, `384` and `720` for the three groups. -/
theorem card_reachesT : ∀ U, #{π | ∃ V, ReachesT U V π} = ![48, 384, 720] U := by
  decide +kernel

/-- **The p-values of the test with a reference** are `1/27`, `8/27` and `5/9`. -/
theorem threeGroupAudit_refPValue (U : Fin 3) :
    adjExactP (Relabel (Fin 3) (Fin 4)) pairT (U, ()) (excess (rateGrid threeGroupAudit)) =
      ![1 / 27, 8 / 27, 5 / 9] U := by
  have reach : ∀ π : Relabel (Fin 3) (Fin 4),
      pairT (U, ()) (excess (rateGrid threeGroupAudit)) ≤
        maxOver pairT univ (π • excess (rateGrid threeGroupAudit)) ↔ ∃ V, ReachesT U V π :=
      fun π => by
    refine (Finset.le_sup_iff (EReal.bot_lt_zero.trans_le (absT_nonneg _))).trans ?_
    simp only [mem_univ, true_and, Prod.exists, ← pairT_le_iff_reachesT]
    exact ⟨fun ⟨V, _, reached⟩ => ⟨V, reached⟩, fun ⟨V, reached⟩ => ⟨V, (), reached⟩⟩
  have shuffles : Fintype.card (Relabel (Fin 3) (Fin 4)) = 1296 := by
    rw [Fintype.card_fun, Fintype.card_perm]
    rfl
  simp only [adjExactP, reach, card_reachesT, shuffles]
  fin_cases U <;> norm_num

/-! ### The two tests and the combined rule -/

/-- With one behavior, the p-value of a group is the p-value of its only pair. -/
theorem groupPValue_unit {G : Type*} (p : G × Unit → ℝ) (U : G) : groupPValue p U = p (U, ()) :=
  le_antisymm (groupPValue_le_iff.2 ⟨(), le_rfl⟩) ((le_inf'_iff _ _).2 fun _ _ => le_rfl)

/-- The p-values of the three groups in the test with a reference. -/
theorem threeGroupAudit_refGroup : refPExact (excess (rateGrid threeGroupAudit)) =
    ![1 / 27, 8 / 27, 5 / 9] :=
  funext fun U => (groupPValue_unit _ U).trans (threeGroupAudit_refPValue U)

/-- The p-values of the three groups in the test on the target alone. -/
theorem threeGroupAudit_absGroup : (groupPValue fun h => adjExactP (Relabel (Fin 3) (Fin 4))
    noReferencePair h (targetTable threeGroupAudit)) = ![1 / 3, 1 / 27, 1 / 3] :=
  funext fun U => (groupPValue_unit _ U).trans (lowGroupTable_pValue U)

/-- The combined p-value of the audit is the draft's combined rule on the two rows of p-values. -/
theorem auditCombinedExact_threeGroupAudit : auditCombinedExact noReferencePair threeGroupAudit =
    combinedPValue ![1 / 27, 8 / 27, 5 / 9] ![1 / 3, 1 / 27, 1 / 3] := by
  have ref := threeGroupAudit_refGroup
  rw [refPExact] at ref
  rw [auditCombinedExact, combinedExact, ref, threeGroupAudit_absGroup]

/-- **The combined p-value is above the p-value of each test.** In this audit the test with a
reference has the p-value `1/27`, the draft's test without a reference has the p-value `1/27`, and
the combined p-value is `8/27`. -/
theorem threeGroupAudit_example :
    exactPValue (Relabel (Fin 3) (Fin 4)) statS (excess (rateGrid threeGroupAudit)) = 1 / 27 ∧
      exactPValue (Relabel (Fin 3) (Fin 4)) noReferenceStat (targetTable threeGroupAudit) =
        1 / 27 ∧
      auditCombinedExact noReferencePair threeGroupAudit = 8 / 27 := by
  refine ⟨?_, lowGroupTable_exactPValue, ?_⟩
  · refine (smallest_adjExactP_eq pairT (excess (rateGrid threeGroupAudit))).symm.trans ?_
    refine (congrArg smallestPValue threeGroupAudit_refGroup).trans ?_
    refine le_antisymm (smallestPValue_le_iff.2 ⟨0, le_rfl⟩) ((le_inf'_iff _ _).2 fun U _ => ?_)
    fin_cases U <;> norm_num [Matrix.cons_val]
  · rw [auditCombinedExact_threeGroupAudit]
    refine le_antisymm (combinedPValue_le_iff.2 ⟨1, by norm_num, by norm_num⟩)
      ((le_inf'_iff _ _).2 fun U _ => ?_)
    fin_cases U <;> norm_num [Matrix.cons_val]

/-- **Different groups at the level `1/20`.** The test with a reference flags group `0` and no other
group. The test on the target alone flags group `1` and no other group. The combined test does not
reject, and no group is a combined name. -/
theorem threeGroupAudit_level :
    let e := excess (rateGrid threeGroupAudit)
    let pAbs := groupPValue fun h =>
      adjExactP (Relabel (Fin 3) (Fin 4)) noReferencePair h (targetTable threeGroupAudit)
    (∀ U, refPExact e U ≤ 1 / 20 ↔ U = 0) ∧ (∀ U, pAbs U ≤ 1 / 20 ↔ U = 1) ∧
      ¬auditCombinedExact noReferencePair threeGroupAudit ≤ 1 / 20 ∧
      ∀ U, ¬IsCombinedName (groupStat e) (refPExact e) pAbs (1 / 20) U := by
  intro e pAbs
  have fails : ¬auditCombinedExact noReferencePair threeGroupAudit ≤ 1 / 20 := by
    rw [threeGroupAudit_example.2.2]
    norm_num
  have same : auditCombinedExact noReferencePair threeGroupAudit =
      combinedPValue (refPExact e) pAbs := rfl
  refine ⟨fun U => ?_, fun U => ?_, fails, fun U name =>
    fails (same.trans_le ((exists_combinedName_iff _ _ _ _).1 ⟨U, name⟩))⟩
  · rw [threeGroupAudit_refGroup]
    fin_cases U <;> norm_num [Matrix.cons_val]
  · rw [show pAbs = _ from threeGroupAudit_absGroup]
    fin_cases U <;> norm_num [Matrix.cons_val]


end LeanInterp.DifferentialTreatmentTest
