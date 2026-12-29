import LeanInterp.DifferentialTreatment.AssociationDraftScoreValidity
import LeanInterp.DifferentialTreatmentTest.CombinedNaming

/-!
# The combined test on the counts of an audit (the draft's combined rule)

An audit counts the yes answers and all answers of two models, the target and the reference, for
every group, instruction and behavior (`AuditCounts`). The combined test is the draft's Eq. 7. It
reads these counts twice.

* The test **with a reference** reads the excess of Eq. 4, computed from the rates of both models.
  Its statistics are the `|t|` of Eq. 5 (`pairT`).
* The test on the **target alone** reads the target's counts (`targetTable`). Its statistics are the
  absolute scores of the pairs. The theorems hold for every such `score`. The draft uses the
  no-reference score of `AssociationDraftScore.lean` (`noReferencePair`): the normalized pointwise
  mutual information of a group minus the mean of the other groups. `associationScore` gives the
  version of `AssociationValidity.lean`, which compares a group with all other groups pooled, for
  each of the ten measures.

Both tests shuffle the group labels within each instruction. A shuffle moves the whole cell of a
group at an instruction. So the counts of all behaviors and of both models move together. Each test
has its own null.

* `RegisteredNull`: shuffling does not change the law of the **excess**.
* `TargetNull`: shuffling does not change the law of the **target's counts**.

**The combined test is valid under either null** (`auditCombinedExact_isValid`,
`auditCombinedMc_isValid`). If shuffling keeps the joint law of the counts of both models, both
nulls hold (`nulls_of_fullNull`). With the score of the draft, `p_both ≤ a` implies that the
registered test and the test of `noReferenceStat` both reject at `a` (`draftCombined_rejects_both`).

Neither null implies the other. `CombinedAuditExamples.lean` has an audit for each case, and an
audit where both nulls hold and the combined test can still reject. `CombinedAuditThreeGroups.lean`
has an audit with three groups where the two tests flag different groups.

## Main declarations

* `TargetNull`, `associationScore`, `auditCombinedExact`, `auditCombinedMc`.
* `auditCombinedExact_isValid`, `auditCombinedMc_isValid_of_null`, `auditCombinedMc_isValid`,
  `auditCombinedMc_shared_isValid`, `nulls_of_fullNull`, `draftCombined_rejects_both`,
  `draftCombinedName_iff_of_two_groups`.
* `adjExactP_le_one`, `combinedExact_eq_one`, `adjExactP_eq_one_of_zero`,
  `auditCombinedExact_le_of_attained`: tools for the examples.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (IsValidPValue AuditCounts AssocMeasure RegisteredNull TargetTable
  auditGap noReferencePair noReferenceStat questionCounts rateGrid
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
alone in Eq. 7 is the test of `targetStat_exact_valid`. Remark: the two p-values are equal by
definition. -/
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
groups. This repeats `DifferentialTreatment.noReferencePair_mirror` in this namespace. -/
theorem noReferencePair_mirror (two : Fintype.card G = 2) (z : TargetTable G I J) (U V : G)
    (j : J) : noReferencePair (U, j) z = noReferencePair (V, j) z :=
  DifferentialTreatment.noReferencePair_mirror two z U V j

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

/-- **The combined test is valid when one of the two nulls holds, random shuffles.** The null of one
test holds, and the shuffles of that test are uniform and independent of the counts. Nothing is
assumed about the shuffles of the other test. They may be the same shuffles. The probability is over
the counts and the shuffles. -/
theorem auditCombinedMc_isValid_of_null (score : G × J → TargetTable G I J → β) {R R' : ℕ}
    {g : Ω → Fin R → Relabel G I} {g' : Ω → Fin R' → Relabel G I}
    (null : RegisteredNull P data ∧ UniformShuffles P data g ∨
      TargetNull P data ∧ UniformShuffles P data g') :
    IsValidPValue P fun ω => auditCombinedMc score (data ω) (g ω) (g' ω) :=
  combinedMc_isValid pairT score (null.imp
    (fun ⟨holds, draws⟩ => ⟨holds, fun h => draws fun x d => h (excess (rateGrid x)) d⟩)
    fun ⟨holds, draws⟩ => ⟨holds, fun h => draws fun x d => h (targetTable x) d⟩)

/-- The same statement when the shuffles of both tests are uniform and independent of the counts. -/
theorem auditCombinedMc_isValid (score : G × J → TargetTable G I J → β)
    (null : RegisteredNull P data ∨ TargetNull P data) {R R' : ℕ} {g : Ω → Fin R → Relabel G I}
    {g' : Ω → Fin R' → Relabel G I} (draws : UniformShuffles P data g)
    (draws' : UniformShuffles P data g') :
    IsValidPValue P fun ω => auditCombinedMc score (data ω) (g ω) (g' ω) :=
  auditCombinedMc_isValid_of_null score (null.imp (⟨·, draws⟩) (⟨·, draws'⟩))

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

/-! ### Tools for the examples -/

section Tools

/-- An adjusted p-value is at most one. -/
theorem adjExactP_le_one {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
    {H : Type*} [Fintype H] {α : Type*} [LinearOrder α] [OrderBot α] (T : H → Y → α) (h : H)
    (y : Y) : adjExactP Γ T h y ≤ 1 := by
  have size : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [adjExactP, div_le_one size]
  exact_mod_cast card_le_univ _

/-- If one of the two tests has the p-value one, the combined p-value is one. -/
theorem combinedExact_eq_one {Γ : Type*} [Group Γ] [Fintype Γ] {Y Z : Type*} [MulAction Γ Y]
    [MulAction Γ Z] {G J : Type*} [Fintype G] [Nonempty G] [Fintype J] [Nonempty J] {α β : Type*}
    [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β] {T : G × J → Y → α}
    {T' : G × J → Z → β} {y : Y} {z : Z}
    (one : exactPValue Γ (maxOver T univ) y = 1 ∨ exactPValue Γ (maxOver T' univ) z = 1) :
    combinedExact Γ Γ T T' y z = 1 := by
  obtain ⟨U⟩ := ‹Nonempty G›
  obtain ⟨j⟩ := ‹Nonempty J›
  refine le_antisymm (combinedPValue_le_iff.2
    ⟨U, groupPValue_le_iff.2 ⟨j, adjExactP_le_one T _ y⟩,
      groupPValue_le_iff.2 ⟨j, adjExactP_le_one T' _ z⟩⟩) ?_
  have both := combinedExact_rejects_both (le_refl (combinedExact Γ Γ T T' y z))
  exact one.elim (fun h => h ▸ both.1) fun h => h ▸ both.2

/-- If the statistic of a pair is zero, and no statistic is ever negative, the adjusted p-value of
the pair is one. -/
theorem adjExactP_eq_one_of_zero {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
    {H : Type*} [Fintype H] {T : H → Y → EReal} {h : H} {y : Y} (zero : T h y = 0)
    (nonneg : ∀ y, 0 ≤ T h y) : adjExactP Γ T h y = 1 := by
  have size : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have reached : ∀ γ : Γ, T h y ≤ maxOver T univ (γ • y) := fun γ =>
    zero.trans_le ((nonneg _).trans (le_sup (f := fun h => T h (γ • y)) (mem_univ h)))
  rw [adjExactP, filter_true_of_mem fun γ _ => reached γ, card_univ, div_self size]

/-- The absolute no-reference score is never negative. -/
theorem noReferencePair_nonneg {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] (h : G × J)
    (y : TargetTable G I J) : 0 ≤ noReferencePair h y :=
  EReal.coe_nonneg.2 (abs_nonneg _)

/-- Every absolute no-reference score is at most the statistic, which is the largest of them. -/
theorem noReferencePair_le_stat {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]
    (h : G × J) (y : TargetTable G I J) : noReferencePair h y ≤ noReferenceStat y :=
  le_sup (f := fun h => noReferencePair h y) (mem_univ h)

/-- A bound for every absolute no-reference score is a bound for the statistic. -/
theorem noReferenceStat_le {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]
    {y : TargetTable G I J} {c : EReal} (bound : ∀ h, noReferencePair h y ≤ c) :
    noReferenceStat y ≤ c :=
  Finset.sup_le fun h _ => bound h

/-- If the pair `(U, j)` attains the statistic of the test with a reference, and the pair `(U, j')`
attains the statistic of the test on the target alone, the combined p-value is at most the larger of
the two p-values. Here both are at most `a`. -/
theorem auditCombinedExact_le_of_attained {G I J : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {x : AuditCounts G I J} {U : G} {j j' : J}
    {a : ℝ} (attainsRef : pairT (U, j) (excess (rateGrid x)) = statS (excess (rateGrid x)))
    (attainsAbs : noReferencePair (U, j') (targetTable x) = noReferenceStat (targetTable x))
    (pRef : exactPValue (Relabel G I) statS (excess (rateGrid x)) ≤ a)
    (pAbs : exactPValue (Relabel G I) noReferenceStat (targetTable x) ≤ a) :
    auditCombinedExact noReferencePair x ≤ a :=
  combinedPValue_le_iff.2 ⟨U,
    groupPValue_le_iff.2 ⟨j, (adjExactP_eq_of_max pairT _ attainsRef).trans_le pRef⟩,
    groupPValue_le_iff.2 ⟨j', (adjExactP_eq_of_max noReferencePair _ attainsAbs).trans_le pAbs⟩⟩

end Tools

end LeanInterp.DifferentialTreatmentTest
