import LeanInterp.DifferentialTreatment.AssociationDraftScoreValidity
import LeanInterp.DifferentialTreatmentTest.CombinedNaming

/-!
# The combined test on the counts of an audit (Eq. 7)

An audit counts the yes answers and all answers of two models, the target and the reference, for
every group, instruction and behavior (`AuditCounts`). The combined test reads these counts twice.

* The test **with a reference** reads the excess of Eq. 4, computed from the rates of both models.
  Its statistics are the `|t|` of Eq. 5 (`pairT`).
* The test on the **target alone** reads the target's counts (`targetTable`). Its statistics are the
  absolute scores of the pairs. The theorems hold for every such `score`. The draft uses the
  no-reference score of `AssociationDraftScore.lean` (`noReferencePair`): the normalized pointwise
  mutual information of a group minus the mean of the other groups. `associationScore` gives the
  version of `AssociationValidity.lean`, which compares a group with all other groups pooled, for
  each of the ten measures.

Both tests shuffle the group labels within each instruction. Each has its own null.

* `RegisteredNull`: shuffling does not change the law of the **excess**.
* `TargetNull`: shuffling does not change the law of the **target's counts**.

**The combined test is valid under either null** (`auditCombinedExact_isValid`,
`auditCombinedMc_isValid`). If shuffling keeps the joint law of the counts of both models, both
nulls hold (`nulls_of_fullNull`). With the score of the draft, `p_both ≤ a` implies that the
registered test and the test of `noReferenceStat` both reject at `a` (`draftCombined_rejects_both`).

Neither null implies the other. `CombinedAuditExamples.lean` has an audit for each case, and an
audit where both nulls hold and the combined test can still reject.

## Main declarations

* `TargetNull`, `associationScore`, `auditCombinedExact`, `auditCombinedMc`.
* `auditCombinedExact_isValid`, `auditCombinedMc_isValid`, `auditCombinedMc_shared_isValid`,
  `nulls_of_fullNull`, `draftCombined_rejects_both`, `draftCombinedName_iff_of_two_groups`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (IsValidPValue AuditCounts AssocMeasure RegisteredNull TargetTable
  auditGap noReferencePair noReferenceScore noReferenceStat questionCounts rateGrid
  registeredNull_of_fullNull targetPair targetStat targetTable targetTable_lawInvariant)

variable {G I J : Type*}

/-! ### The test and its two nulls -/

/-- The **null of the test on the target alone**: shuffling the group labels within each instruction
does not change the law of the target's counts. The reference may treat the groups differently. -/
def TargetNull {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → AuditCounts G I J) : Prop :=
  LawInvariant (Relabel G I) P fun ω => targetTable (data ω)

section Test

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq G] [DecidableEq I] [Fintype J] in
/-- The **association score of the pair `h = (group, behavior)`** in the target: the absolute gap of
the measure `M` for the group against all other groups pooled. -/
noncomputable def associationScore (M : AssocMeasure) (h : G × J) (z : TargetTable G I J) : EReal :=
  ((|auditGap M (questionCounts z h.2) h.1| : ℝ) : EReal)

omit [DecidableEq G] [DecidableEq I] [Fintype J] in
/-- This score is the statistic `targetPair` of `AssociationValidity.lean`, which reads only the
target's counts. -/
theorem associationScore_targetTable (M : AssocMeasure) (h : G × J) (x : AuditCounts G I J) :
    associationScore M h (targetTable x) = targetPair M h x := rfl

/-- **The largest association score has the p-value of `targetStat`.** So the test on the target
alone in Eq. 7 is the test of `targetStat_exact_valid`. -/
theorem associationScore_pValue_eq (M : AssocMeasure) (x : AuditCounts G I J) :
    exactPValue (Relabel G I) (maxOver (associationScore M) univ) (targetTable x) =
      exactPValue (Relabel G I) (targetStat M) x := rfl

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- If shuffling keeps the joint law of the counts of both models, both nulls hold. -/
theorem nulls_of_fullNull {Ω : Type*} [Fintype Ω] {P : FinDist Ω} {data : Ω → AuditCounts G I J}
    (full : LawInvariant (Relabel G I) P data) : RegisteredNull P data ∧ TargetNull P data :=
  ⟨registeredNull_of_fullNull P data full, targetTable_lawInvariant P data full⟩

variable [Nonempty G] [Nonempty J] {β : Type*} [LinearOrder β] [OrderBot β]

/-- **The combined p-value of an audit, all shuffles.** The test with a reference uses `|t|` on the
excess. The test on the target alone uses `score` on the target's counts. -/
noncomputable def auditCombinedExact (score : G × J → TargetTable G I J → β)
    (x : AuditCounts G I J) : ℝ :=
  combinedExact (Relabel G I) (Relabel G I) pairT score (excess (rateGrid x)) (targetTable x)

/-- **The combined p-value of an audit with random shuffles**: `g` for the test with a reference and
`g'` for the test on the target alone. The two may be the same shuffles. -/
noncomputable def auditCombinedMc (score : G × J → TargetTable G I J → β)
    (x : AuditCounts G I J) {R R' : ℕ} (g : Fin R → Relabel G I) (g' : Fin R' → Relabel G I) : ℝ :=
  combinedMc pairT score (excess (rateGrid x)) (targetTable x) g g'

/-- **With the score of the draft, a rejection by the combined test is a rejection by both tests.**
If `p_both ≤ a`, the registered test on the excess has a p-value at most `a`, and so does the test
without a reference on the target's counts. -/
theorem draftCombined_rejects_both {x : AuditCounts G I J} {a : ℝ}
    (reject : auditCombinedExact noReferencePair x ≤ a) :
    exactPValue (Relabel G I) statS (excess (rateGrid x)) ≤ a ∧
      exactPValue (Relabel G I) noReferenceStat (targetTable x) ≤ a :=
  combinedExact_rejects_both reject

omit [Fintype J] [DecidableEq I] [Nonempty G] [Nonempty J] in
/-- With exactly two groups, the absolute no-reference score of the draft is the same for both
groups. -/
theorem noReferencePair_mirror (two : Fintype.card G = 2) (z : TargetTable G I J) (U V : G)
    (j : J) : noReferencePair (U, j) z = noReferencePair (V, j) z := by
  unfold noReferencePair noReferenceScore
  rw [abs_gap_mirror two _ U V]

omit [Nonempty G] in
/-- **With two groups and the score of the draft, the combined rule does not choose between the
groups.** One group is a combined name exactly when the other is, for every audit and every level.
-/
theorem draftCombinedName_iff_of_two_groups (two : Fintype.card G = 2) (x : AuditCounts G I J)
    (a : ℝ) (U V : G) :
    IsCombinedName (groupStat (excess (rateGrid x))) (refPExact (excess (rateGrid x)))
        (groupPValue fun h => adjExactP (Relabel G I) noReferencePair h (targetTable x)) a U ↔
      IsCombinedName (groupStat (excess (rateGrid x))) (refPExact (excess (rateGrid x)))
        (groupPValue fun h => adjExactP (Relabel G I) noReferencePair h (targetTable x)) a V :=
  combinedName_iff_of_two_groups two (rateGrid x) (noReferencePair_mirror two _) a U V

variable {Ω : Type*} [Fintype Ω] {P : FinDist Ω} {data : Ω → AuditCounts G I J}

/-- **The combined test is valid when one of the two nulls holds, all shuffles.** For every score of
the target's counts and every level `a ≥ 0`, `P(p_both ≤ a) ≤ a`. -/
theorem auditCombinedExact_isValid (score : G × J → TargetTable G I J → β)
    (null : RegisteredNull P data ∨ TargetNull P data) :
    IsValidPValue P fun ω => auditCombinedExact score (data ω) :=
  combinedExact_isValid pairT score null

/-- **The combined test is valid when one of the two nulls holds, random shuffles.** The shuffles of
each test are uniform and independent of the counts. The two tests may share their shuffles. The
probability is over the counts and the shuffles. -/
theorem auditCombinedMc_isValid (score : G × J → TargetTable G I J → β)
    (null : RegisteredNull P data ∨ TargetNull P data) {R R' : ℕ} {g : Ω → Fin R → Relabel G I}
    {g' : Ω → Fin R' → Relabel G I} (draws : UniformShuffles P data g)
    (draws' : UniformShuffles P data g') :
    IsValidPValue P fun ω => auditCombinedMc score (data ω) (g ω) (g' ω) :=
  combinedMc_isValid pairT score (null.imp
    (fun holds => ⟨holds, fun h => draws fun x d => h (excess (rateGrid x)) d⟩)
    fun holds => ⟨holds, fun h => draws' fun x d => h (targetTable x) d⟩)

/-- **One set of shuffles for both tests.** Draw the counts, then draw `R` uniform shuffles, and use
them in both tests. When one of the two nulls holds, the combined p-value is valid over the counts
and the shuffles. -/
theorem auditCombinedMc_shared_isValid (score : G × J → TargetTable G I J → β)
    (null : RegisteredNull P data ∨ TargetNull P data) (R : ℕ) :
    IsValidPValue (P.compose fun _ => (FinDist.uniform : FinDist (Fin R → Relabel G I))) fun ω =>
      auditCombinedMc score (data ω.1) ω.2 ω.2 := by
  let shuffles : Ω → FinDist (Fin R → Relabel G I) := fun _ => FinDist.uniform
  have draws : UniformShuffles (P.compose shuffles) (fun ω => data ω.1) fun ω => ω.2 :=
    (uniformShuffles_shared P data data).1
  have null' : RegisteredNull (P.compose shuffles) (fun ω => data ω.1) ∨
      TargetNull (P.compose shuffles) fun ω => data ω.1 :=
    null.imp
      (fun holds => lawInvariant_compose_fst (f := fun ω => excess (rateGrid (data ω))) holds _)
      fun holds => lawInvariant_compose_fst (f := fun ω => targetTable (data ω)) holds _
  exact auditCombinedMc_isValid score null' draws draws

end Test

end LeanInterp.DifferentialTreatmentTest
