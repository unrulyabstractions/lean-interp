import LeanInterp.DifferentialTreatment.AssociationDraftScorePooled
import LeanInterp.DifferentialTreatment.AssociationNull
import LeanInterp.DifferentialTreatmentTest.BaselineFree

/-!
# What the test without a reference model controls

The CDT draft takes the largest absolute no-reference score as its statistic and shuffles the group
labels within each instruction (`noReferenceStat`, `AssociationDraftScore.lean`). This file says
when the test is valid, and what a rejection does not show. The p-value here is the one of the whole
test: it compares the largest observed absolute score with the largest one of every shuffle.

**Terms.** The **law** of the counts is their probability distribution. The **excess** of Eq. 4 is
the target's rate gap minus the reference's rate gap. The **registered null** says that the shuffles
keep the law of the excess, and the **registered test** uses the statistic `S` of Eq. 5, the largest
absolute standardized mean excess. The **full null** says that the shuffles keep the joint law of
the counts of both models.

**Valid under its own null.** Suppose the shuffles leave the law of the target's counts unchanged.
Then the test rejects at a level with probability at most that level, with all shuffles
(`noReference_exact_valid`) and with drawn ones (`noReference_mc_valid`). Both are instances of the
general theorems on randomization tests, which hold for every statistic. The null is about the
target alone. The full null of `AssociationValidity.lean` is about both models and implies it
(`targetTable_lawInvariant`).

**A rejection says nothing about a reference model.** Call an audit **unchanged** when the reference
model has exactly the same counts as the target (`unchangedAudit`). Two separate samples of one
model differ by chance, and we do not treat them here. In an unchanged audit the tuning has added no
difference. Every excess of Eq. 4 is zero and the registered null holds
(`registeredNull_unchangedAudit`). Every test on a gap minus the reference has the p-value `1`, and
so has the registered test (`unchangedAudit_reference_pValues`). The test without a reference model
reads the target only. So it rejects the unchanged audit exactly as often as an audit with the same
target and any other reference (`noReference_rejects_unchanged`). These facts are remarks. They
follow at once from the definitions.

**A reaction from before the tuning.** Take two groups, one behavior and `m` instructions. The
target gives the same number of answers to every group and instruction. Its observed yes rates are
the same at every instruction, lie strictly between `0` and `1`, and are higher for the first group.
The model may be untuned. For these fixed counts the test without a reference model has the p-value
`2 / 2^m` (`twoGroups_exactPValue_eq`). So it rejects at the level `2 / 2^m`, although the target
equals its reference (`priorReaction_detected`). A detection without a reference model does not show
that the tuning added the difference.

## Main declarations

* `noReference_exact_valid`, `noReference_mc_valid`, `targetTable_lawInvariant`,
  `noReference_null_nondegenerate`.
* `unchangedAudit`, `registeredNull_unchangedAudit`, `unchangedAudit_reference_pValues`,
  `noReference_rejects_unchanged`.
* `twoGroups_exactPValue_eq`, `priorReaction_detected`, `priorReaction_six_instructions`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Relabel FinDist LawInvariant exactPValue mcRejectProb statS)

/-! ### Validity -/

section Validity

variable {G I J Ω : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype Ω] (P : FinDist Ω)

/-- **The shuffle test without a reference model is valid.** The null hypothesis is that the
shuffles leave the law of the target's counts unchanged. -/
theorem noReference_exact_valid (data : Ω → TargetTable G I J)
    (null : LawInvariant (Relabel G I) P data) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) noReferenceStat (data ω) ≤ level) ≤ level :=
  DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P data null _ nonneg

/-- **The test stays valid with drawn shuffles**, under the same null. The p-value is
`(1 + r) / (1 + R)`, where `r` counts the shuffles, among `R` drawn ones, whose statistic is at
least the observed one. The left side is the chance of a rejection, averaged over the data and the
drawn shuffles. -/
theorem noReference_mc_valid (data : Ω → TargetTable G I J)
    (null : LawInvariant (Relabel G I) P data) (R : ℕ) {level : ℝ} (nonneg : 0 ≤ level) :
    P.expect (fun ω => mcRejectProb (Relabel G I) noReferenceStat (data ω) R level) ≤ level :=
  DifferentialTreatmentTest.mc_valid_of_lawInvariant P data null _ R nonneg

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- **The full null implies the null of this test.** If the shuffles leave the joint law of the
counts of both models unchanged, they leave the law of the target's counts unchanged. -/
theorem targetTable_lawInvariant (data : Ω → AuditCounts G I J)
    (null : LawInvariant (Relabel G I) P data) :
    LawInvariant (Relabel G I) P fun ω => targetTable (data ω) :=
  fun φ π => null (fun x => φ (targetTable x)) π

end Validity

/-- The counts of `skewedCounts` as a table with one behavior: three groups with ten answers to
every instruction, of which `1`, `2` and `5` are yes. -/
def skewedTable (I : Type*) : TargetTable (Fin 3) I Unit := fun C i _ => skewedCounts I C i

/-- **Sanity check: the null can hold for data that vary and that have a nonzero score.** Start
from three groups with ten answers to each of two instructions, of which `1`, `2` and `5` are yes.
Shuffle the labels uniformly at random. The shuffled counts satisfy the null. Some shuffle changes
the counts, and the score of the third group is not zero. -/
theorem noReference_null_nondegenerate :
    LawInvariant (Relabel (Fin 3) (Fin 2)) FinDist.uniform
        (fun π : Relabel (Fin 3) (Fin 2) => π • skewedTable (Fin 2)) ∧
      (∃ π : Relabel (Fin 3) (Fin 2), π • skewedTable (Fin 2) ≠ skewedTable (Fin 2)) ∧
      noReferenceScore (questionCounts (skewedTable (Fin 2)) ()) 2 ≠ 0 := by
  refine ⟨DifferentialTreatmentTest.lawInvariant_uniform_orbit _ _,
    ⟨fun _ => Equiv.swap 0 1, fun same => ?_⟩, noReferenceScore_skewedCounts.2.ne⟩
  have moved := congrArg Prod.fst (congrFun (congrFun (congrFun same 0) 0) ())
  simp only [DifferentialTreatmentTest.Arr.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left,
    skewedTable, skewedCounts, Matrix.cons_val_zero, Matrix.cons_val_one] at moved
  norm_num at moved

/-! ### An unchanged model -/

section Unchanged

variable {G I J : Type*}

/-- The audit of an **unchanged model**: the reference model gives the same counts as the target. -/
def unchangedAudit (y : TargetTable G I J) : AuditCounts G I J :=
  y.map fun counts j => (counts j, counts j)

variable [Fintype G] [DecidableEq G]

/-- For an unchanged model every excess of Eq. 4 is zero. -/
theorem excess_unchangedAudit (y : TargetTable G I J) :
    DifferentialTreatmentTest.excess (rateGrid (unchangedAudit y)) = fun _ _ _ => 0 :=
  DifferentialTreatmentTest.excess_untunedTwin (rateGrid (unchangedAudit y))

/-- **For an unchanged model the registered null holds**, for counts with any law. Remark: every
excess is zero, so this holds by construction. -/
theorem registeredNull_unchangedAudit {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → TargetTable G I J) : RegisteredNull P fun ω => unchangedAudit (data ω) :=
  DifferentialTreatmentTest.registeredNull_untunedTwin P fun ω => rateGrid (unchangedAudit (data ω))

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- **The tests with a reference model do not reject when the reference has exactly the target's
counts.** The registered test and the test on any measure minus the reference have the p-value `1`.
Remark: every statistic is zero after every shuffle, so this holds by construction. -/
theorem unchangedAudit_reference_pValues (y : TargetTable G I J) :
    exactPValue (Relabel G I) statS
        (DifferentialTreatmentTest.excess (rateGrid (unchangedAudit y))) = 1 ∧
      ∀ M, exactPValue (Relabel G I) (beyondReferenceStat M) (unchangedAudit y) = 1 := by
  refine ⟨DifferentialTreatmentTest.registered_untunedTwin_pValue_one
    (rateGrid (unchangedAudit y)), fun M => ?_⟩
  refine exactPValue_eq_one_of_constant (v := univ.sup fun _ : G × J => (0 : EReal)) fun π =>
    sup_congr rfl fun h _ => ?_
  change ((|auditGap M (questionCounts (π • y) h.2) h.1 -
    auditGap M (questionCounts (π • y) h.2) h.1| : ℝ) : EReal) = 0
  rw [sub_self, abs_zero, EReal.coe_zero]

/-- **Without a reference model the test cannot tell a tuned model from an unchanged one.** Take any
audit, and replace the reference by a copy of the target. The registered null then holds. The test
without a reference model rejects at every level with the same probability as before. Remark: this
holds by construction, because the test does not read the reference. -/
theorem noReference_rejects_unchanged {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → AuditCounts G I J) (level : ℝ) :
    let unchanged := fun ω => unchangedAudit (targetTable (data ω))
    RegisteredNull P unchanged ∧
      P.probOf (fun ω => exactPValue (Relabel G I) noReferenceStat (targetTable (unchanged ω)) ≤
          level) =
        P.probOf fun ω => exactPValue (Relabel G I) noReferenceStat (targetTable (data ω)) ≤
          level :=
  ⟨registeredNull_unchangedAudit P _, rfl⟩

end Unchanged

/-! ### A reaction from before the tuning -/

section PriorReaction

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {q : ℝ} {r : Fin 2 → ℝ}

/-- **The p-value for two groups with constant rates.** The target gives `q` answers to every group
and instruction. Its yes rates `r 0 > r 1` lie strictly between `0` and `1` and are the same at
every instruction. The test without a reference model has the p-value `2 / 2^m` with `m`
instructions. The rates `s` of the reference model do not matter. -/
theorem twoGroups_exactPValue_eq (hq : 0 < q) (inside : ∀ C, 0 < r C ∧ r C < 1)
    (higher : r 1 < r 0) (s : Fin 2 → ℝ) :
    exactPValue (Relabel (Fin 2) I) noReferenceStat (targetTable (twoGroupAudit I q r s)) =
      2 / 2 ^ Fintype.card I := by
  rw [noReference_exactPValue_eq_of_two (Fintype.card_fin 2)]
  exact targetAlone_exactPValue_eq (by simp [tenMeasures, otherMeasures]) hq inside higher s

/-- **A detection without a reference model does not show that the tuning added the difference.**
The target and its reference have the same fixed counts: one behavior, `q` answers for every group
and instruction, and at every instruction the yes rates `r 0 > r 1`, both strictly between `0` and
`1`. The registered null holds and the registered test has the p-value `1`. The test without a
reference model rejects at the level `2 / 2^m` with probability one. The probability is for fixed
counts: the statement says that the p-value of these counts is at most `2 / 2^m`. For `m ≥ 2`
instructions this level is below `1`. -/
theorem priorReaction_detected (hq : 0 < q) (inside : ∀ C, 0 < r C ∧ r C < 1)
    (higher : r 1 < r 0) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P (fun _ => twoGroupAudit I q r r) ∧
      exactPValue (Relabel (Fin 2) I) statS
        (DifferentialTreatmentTest.excess (rateGrid (twoGroupAudit I q r r))) = 1 ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) I) noReferenceStat
        (targetTable (twoGroupAudit I q r r)) ≤ 2 / 2 ^ Fintype.card I) = 1 := by
  refine ⟨registeredNull_unchangedAudit P fun _ => targetTable (twoGroupAudit I q r r),
    (unchangedAudit_reference_pValues (targetTable (twoGroupAudit I q r r))).1, ?_⟩
  simp only [FinDist.probOf, twoGroups_exactPValue_eq hq inside higher r, le_refl, ite_true]
  exact P.expect_const 1

/-- **Sanity check: a prior reaction at a usual level.** Both models have the yes rates `1/5` and
`1/10` and give ten answers to every group and to each of six instructions. The test without a
reference model has the p-value `1/32`, below `1/20`. -/
theorem priorReaction_six_instructions :
    exactPValue (Relabel (Fin 2) (Fin 6)) noReferenceStat
      (targetTable (twoGroupAudit (Fin 6) 10 ![1 / 5, 1 / 10] ![1 / 5, 1 / 10])) = 1 / 32 := by
  rw [twoGroups_exactPValue_eq (by norm_num) (fun C => by fin_cases C <;> norm_num) (by norm_num),
    Fintype.card_fin]
  norm_num

end PriorReaction

end LeanInterp.DifferentialTreatment
