import LeanInterp.DifferentialTreatmentTest.CombinedAudit
import LeanInterp.DifferentialTreatmentTest.NoiseRobustnessValidity

/-!
# Examples for the combined test on the counts of an audit (Eq. 7)

The combined test of `CombinedAudit.lean` is valid when the null of either test holds. This file has
audits where the two tests disagree, audits where they agree, and audits where only one null holds.
Every audit here has two groups. `m` is the number of instructions. The test on the target alone
uses the no-reference score of the draft (`noReferencePair`), except where we say that any score
will do.

**Constant answers.** The rates are the same at every instruction, and the p-values are exact.

* `sharedBias_example`: both models have the same yes rates, and the first group has the higher one.
  The p-value is `1` with a reference and `2/2^m` for the target alone. The combined p-value is `1`.
* `biasedReference_example`: the target has one yes rate for both groups, and the reference has two.
  The p-value is `2/2^m` with a reference and `1` for the target alone, with any score. The combined
  p-value is `1`.
* `treatedGroup_example`: the reference has one yes rate for both groups. The target has the same
  rate for the second group and a higher one for the first. Both tests and the combined test have
  the p-value `2/2^m`. With two groups the scores tie, so the untreated second group is a combined
  name too.

**Two behaviors.** In `differentBehaviors_example` the reference treats the groups differently on
the first behavior, and the target treats them alike there. On the second behavior the two models
agree. So the excess is zero on the second behavior, and the target has equal counts on the first.
Eq. 7 combines the first behavior of one test with the second behavior of the other. The combined
p-value is `2/2^m`. The rule that asks for the same behavior has the p-value `1`. Each behavior
satisfies the null of one test, and Eq. 7 still rejects with probability one at the level `2/2^m`
(`differentBehaviors_exceeds`).

**Random answers.**

* `registeredNull_only`: the null of the test with a reference holds, and the null of the target
  fails.
* `targetNull_only`: the null of the target holds, and the null of the test with a reference fails.
* `auditCombined_sanity`: both nulls hold, and the combined test rejects at level `1/16` with a
  probability that is positive and at most `1/16`.

## Main declarations

* `sharedBias_example`, `biasedReference_example`, `treatedGroup_example`.
* `twoBehaviors`, `differentBehaviors_example`, `differentBehaviors_exceeds`.
* `registeredNull_only`, `targetNull_only`, `auditCombined_sanity`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (AuditCounts RegisteredNull TargetTable
  noReferencePair noReferenceStat priorReaction_detected questionCounts rateGrid targetTable
  twoGroupAudit twoGroups_exactPValue_eq)

/-! ### Adjusted p-values of one -/

section One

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

end One

/-! ### Constant answers -/

section Constant

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {q : ℝ} {r : Fin 2 → ℝ}

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- The excess of a two-group audit with constant rates. Write `t` for the target's rates and `s`
for the reference's rates. The first group has the excess `(t 0 - s 0) - (t 1 - s 1)`, and the
second group has the opposite value. -/
theorem excess_twoGroupAudit (hq : 0 < q) (t s : Fin 2 → ℝ) :
    excess (rateGrid (twoGroupAudit I q t s)) =
      mirrorExcess I fun _ => (t 0 - s 0) - (t 1 - s 1) := by
  funext U i j
  rw [excess_eq_gap_sub, gap_fin_two]
  simp only [rateGrid, Arr.map, twoGroupAudit, mirrorExcess, mul_div_cancel_left₀ _ hq.ne']
  split_ifs <;> ring

omit [DecidableEq I] in
/-- A pair with a constant nonzero column attains the largest `|t|`, which is infinite. -/
theorem pairT_eq_statS_of_const {G J : Type*} [Fintype G] [Fintype J] {e : ExcessGrid G I J}
    {h : G × J} {v : ℝ} (hv : v ≠ 0) (const : ∀ i, e h.1 i h.2 = v) : pairT h e = statS e := by
  have top : pairT h e = ⊤ := by
    simp only [pairT, const]
    exact absT_const_of_ne hv
  exact le_antisymm (le_sup (f := fun h => pairT h e) (mem_univ h)) (top ▸ le_top)

/-- **A bias that both models share.** Both models have the same yes rates `r 0 > r 1`, strictly
between `0` and `1`, at every instruction. The null of the test with a reference holds, and its
p-value is `1`. The test on the target alone has the p-value `2/2^m`. The combined p-value is `1`.
The first three facts are from `AssociationDraftScoreValidity.lean`. -/
theorem sharedBias_example (hq : 0 < q) (inside : ∀ C, 0 < r C ∧ r C < 1) (higher : r 1 < r 0)
    {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    let x : AuditCounts (Fin 2) I Unit := twoGroupAudit I q r r
    RegisteredNull P (fun _ => x) ∧
      exactPValue (Relabel (Fin 2) I) statS (excess (rateGrid x)) = 1 ∧
      exactPValue (Relabel (Fin 2) I) noReferenceStat (targetTable x) = 2 / 2 ^ Fintype.card I ∧
      auditCombinedExact noReferencePair x = 1 := by
  intro x
  obtain ⟨null, refOne, -⟩ := priorReaction_detected (I := I) hq inside higher P
  exact ⟨null, refOne, twoGroups_exactPValue_eq hq inside higher r,
    combinedExact_eq_one (Or.inl refOne)⟩

/-- **A bias of the reference alone.** The target has the yes rate `c` for both groups. The
reference has two different yes rates. The null of the target holds, and the test on the target
alone has the p-value `1`, for every score. The test with a reference has the p-value `2/2^m`. The
combined p-value is `1`. -/
theorem biasedReference_example (hq : 0 < q) (c : ℝ) (differ : r 0 ≠ r 1) {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) {β : Type*} [LinearOrder β] [OrderBot β]
    (score : Fin 2 × Unit → TargetTable (Fin 2) I Unit → β) :
    let x : AuditCounts (Fin 2) I Unit := twoGroupAudit I q (fun _ => c) r
    TargetNull P (fun _ => x) ∧
      exactPValue (Relabel (Fin 2) I) statS (excess (rateGrid x)) = 2 / 2 ^ Fintype.card I ∧
      exactPValue (Relabel (Fin 2) I) (maxOver score univ) (targetTable x) = 1 ∧
      auditCombinedExact score x = 1 := by
  intro x
  have fixed : ∀ π : Relabel (Fin 2) I, π • targetTable x = targetTable x := fun π => rfl
  have absOne := exactPValue_eq_one_of_fixed (Γ := Relabel (Fin 2) I) (maxOver score univ) fixed
  refine ⟨fun h π => ?_, ?_, absOne, combinedExact_eq_one (Or.inr absOne)⟩
  · simp only [fixed]
  · rw [excess_twoGroupAudit hq, exactPValue_mirror ⟨(), fun zero => differ (by linarith)⟩]

/-- **One treated group: both tests reject, and the untreated group is a combined name.** The
reference has the yes rate `r 1` for both groups. The target has the same rate for the second group
and the higher rate `r 0` for the first, so the first group is the treated one. Both tests and the
combined test have the p-value `2/2^m`, with the no-reference score of the draft. At this level both
groups are combined names, because two groups always tie (`draftCombinedName_iff_of_two_groups`). -/
theorem treatedGroup_example (hq : 0 < q) (inside : ∀ C, 0 < r C ∧ r C < 1) (higher : r 1 < r 0) :
    let x : AuditCounts (Fin 2) I Unit := twoGroupAudit I q r fun _ => r 1
    (∀ i j, (rateGrid x 1 i j).1 = (rateGrid x 1 i j).2) ∧
      exactPValue (Relabel (Fin 2) I) statS (excess (rateGrid x)) = 2 / 2 ^ Fintype.card I ∧
      exactPValue (Relabel (Fin 2) I) noReferenceStat (targetTable x) = 2 / 2 ^ Fintype.card I ∧
      auditCombinedExact noReferencePair x = 2 / 2 ^ Fintype.card I ∧
      ∀ U, IsCombinedName (groupStat (excess (rateGrid x))) (refPExact (excess (rateGrid x)))
        (groupPValue fun h => adjExactP (Relabel (Fin 2) I) noReferencePair h (targetTable x))
        (2 / 2 ^ Fintype.card I) U := by
  intro x
  have effect : (r 0 - r 1) - (r 1 - r 1) ≠ 0 := by linarith
  have he : excess (rateGrid x) = mirrorExcess I fun _ => (r 0 - r 1) - (r 1 - r 1) :=
    excess_twoGroupAudit hq r _
  have pRef : exactPValue (Relabel (Fin 2) I) statS (excess (rateGrid x)) =
      2 / 2 ^ Fintype.card I := by
    rw [he, exactPValue_mirror ⟨(), effect⟩]
  have pAbs : exactPValue (Relabel (Fin 2) I) noReferenceStat (targetTable x) =
      2 / 2 ^ Fintype.card I := twoGroups_exactPValue_eq hq inside higher _
  have two : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  -- the first group attains the largest statistic in both tests
  have flagRef : pairT (0, ()) (excess (rateGrid x)) = statS (excess (rateGrid x)) :=
    pairT_eq_statS_of_const effect fun i => by simp [he, mirrorExcess]
  have flagAbs : noReferencePair (0, ()) (targetTable x) = noReferenceStat (targetTable x) :=
    le_antisymm (noReferencePair_le_stat _ _)
      (noReferenceStat_le fun h => (noReferencePair_mirror two _ h.1 0 h.2).le)
  have combined : auditCombinedExact noReferencePair x = 2 / 2 ^ Fintype.card I :=
    le_antisymm (auditCombinedExact_le_of_attained flagRef flagAbs pRef.le pAbs.le)
      (pRef.symm.le.trans (draftCombined_rejects_both le_rfl).1)
  refine ⟨fun _ _ => rfl, pRef, pAbs, combined, fun U => ?_⟩
  obtain ⟨V, name⟩ :=
    (exists_combinedName_iff (groupStat (excess (rateGrid x))) _ _ _).2 combined.le
  exact (draftCombinedName_iff_of_two_groups two x _ V U).1 name

end Constant

/-! ### Two behaviors -/

section TwoBehaviors

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {q : ℝ} {r : Fin 2 → ℝ}

/-- An audit with two groups, two behaviors and `q` answers per cell. The reference has the yes
rates `r` on both behaviors. The target has the rate `r 1` for both groups on the first behavior,
and the rates `r` on the second. -/
def twoBehaviors (I : Type*) (q : ℝ) (r : Fin 2 → ℝ) : AuditCounts (Fin 2) I (Fin 2) :=
  fun U _ => ![((q * r 1, q), (q * r U, q)), ((q * r U, q), (q * r U, q))]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- The excess of `twoBehaviors` is zero on the second behavior. -/
theorem excess_twoBehaviors (hq : 0 < q) :
    excess (rateGrid (twoBehaviors I q r)) = mirrorExcess I ![r 1 - r 0, 0] := by
  funext U i j
  rw [excess_eq_gap_sub, gap_fin_two]
  fin_cases j <;> fin_cases U <;>
    simp [rateGrid, Arr.map, twoBehaviors, mirrorExcess, mul_div_cancel_left₀ _ hq.ne']

omit [DecidableEq I] [Nonempty I] in
/-- The no-reference score of `twoBehaviors` is zero on the first behavior, after every shuffle. -/
theorem noReferencePair_twoBehaviors_zero (U : Fin 2) (π : Relabel (Fin 2) I) :
    noReferencePair (U, 0) (π • targetTable (twoBehaviors I q r)) = 0 := by
  have flat := gap_const (G := Fin 2) (by simp)
    (DifferentialTreatment.groupNPMI (fun (_ : Fin 2) (_ : I) => (q * r 1, q)) 0) U
  change ((|gap (fun _ => DifferentialTreatment.groupNPMI
    (fun (_ : Fin 2) (_ : I) => (q * r 1, q)) 0) U| : ℝ) : EReal) = 0
  rw [flat, abs_zero, EReal.coe_zero]

omit [Nonempty I] in
/-- The test on the target alone gives `twoBehaviors` the p-value of its second behavior. -/
theorem noReference_twoBehaviors_pValue :
    exactPValue (Relabel (Fin 2) I) noReferenceStat (targetTable (twoBehaviors I q r)) =
      exactPValue (Relabel (Fin 2) I) noReferenceStat (targetTable (twoGroupAudit I q r r)) := by
  have same : ∀ π : Relabel (Fin 2) I, noReferenceStat (π • targetTable (twoBehaviors I q r)) =
      noReferenceStat (π • targetTable (twoGroupAudit I q r r)) := fun π => by
    refine le_antisymm (noReferenceStat_le ?_) (noReferenceStat_le ?_)
    · rintro ⟨U, j⟩
      fin_cases j
      · exact (noReferencePair_twoBehaviors_zero U π).trans_le
          ((noReferencePair_nonneg (U, ()) _).trans (noReferencePair_le_stat _ _))
      · exact noReferencePair_le_stat (U, ()) (π • targetTable (twoGroupAudit I q r r))
    · rintro ⟨U, -⟩
      exact noReferencePair_le_stat (U, 1) (π • targetTable (twoBehaviors I q r))
  have start := same 1
  rw [one_smul, one_smul] at start
  simp only [exactPValue, same, start]

/-- **Eq. 7 can combine two different behaviors.** Let `r 0 > r 1` be strictly between `0` and `1`.
In the audit `twoBehaviors` the excess is zero on the second behavior. The no-reference score is
zero on the first. The combined p-value of Eq. 7 is still `2/2^m`. The rule that asks for the same
behavior in both tests has the p-value `1`. -/
theorem differentBehaviors_example (hq : 0 < q) (inside : ∀ C, 0 < r C ∧ r C < 1)
    (higher : r 1 < r 0) :
    let e := excess (rateGrid (twoBehaviors I q r))
    let z := targetTable (twoBehaviors I q r)
    (∀ U i, e U i 1 = 0) ∧ (∀ U, noReferencePair (U, 0) z = 0) ∧
      auditCombinedExact noReferencePair (twoBehaviors I q r) = 2 / 2 ^ Fintype.card I ∧
      combinedPValue (fun h => adjExactP (Relabel (Fin 2) I) pairT h e)
        (fun h => adjExactP (Relabel (Fin 2) I) noReferencePair h z) = 1 := by
  intro e z
  have effect : r 1 - r 0 ≠ 0 := by linarith
  have he : e = mirrorExcess I ![r 1 - r 0, 0] := excess_twoBehaviors hq
  have two : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have pRef : exactPValue (Relabel (Fin 2) I) statS e = 2 / 2 ^ Fintype.card I :=
    he ▸ exactPValue_mirror ⟨0, effect⟩
  have pAbs : exactPValue (Relabel (Fin 2) I) noReferenceStat z = 2 / 2 ^ Fintype.card I :=
    noReference_twoBehaviors_pValue.trans (twoGroups_exactPValue_eq hq inside higher r)
  have quietRef : ∀ U i, e U i 1 = 0 := fun U i => by simp [he, mirrorExcess]
  have quietAbs : ∀ U, noReferencePair (U, 0) z = 0 := fun U => by
    simpa only [one_smul] using noReferencePair_twoBehaviors_zero (q := q) (r := r) U 1
  refine ⟨quietRef, quietAbs, ?_, ?_⟩
  · have attainsRef : pairT (0, 0) e = statS e :=
      pairT_eq_statS_of_const effect fun i => by simp [he, mirrorExcess]
    have attainsAbs : noReferencePair (0, 1) z = noReferenceStat z := by
      refine le_antisymm (noReferencePair_le_stat _ _) (noReferenceStat_le ?_)
      rintro ⟨U, j⟩
      fin_cases j
      · exact (quietAbs U).trans_le (noReferencePair_nonneg _ z)
      · exact (noReferencePair_mirror two z U 0 1).le
    exact le_antisymm (auditCombinedExact_le_of_attained attainsRef attainsAbs pRef.le pAbs.le)
      (pRef.symm.le.trans (draftCombined_rejects_both le_rfl).1)
  · refine le_antisymm (combinedPValue_le_iff.2
      ⟨(0, 0), adjExactP_le_one pairT _ e, adjExactP_le_one noReferencePair _ z⟩)
      ((le_inf'_iff _ _).2 fun h _ => ?_)
    obtain ⟨U, j⟩ := h
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have one : adjExactP (Relabel (Fin 2) I) noReferencePair (U, 0) z = 1 :=
        adjExactP_eq_one_of_zero (quietAbs U) (noReferencePair_nonneg _)
      exact one.symm.le.trans (le_max_right _ _)
    · have zero : pairT (U, 1) e = 0 := by
        simp only [pairT, quietRef, absT_zero]
      have one : adjExactP (Relabel (Fin 2) I) pairT (U, 1) e = 1 :=
        adjExactP_eq_one_of_zero zero fun e => absT_nonneg _
      exact one.symm.le.trans (le_max_left _ _)

/-- **For Eq. 7 the bound `2 a` of `sameBehavior_axisNulls_le` fails.** Take the audit
`twoBehaviors` with at least three instructions, and the level `a = 2/2^m`. The second behavior
satisfies the hypothesis of strong control in the test with a reference. The first behavior
satisfies it in the test on the target alone. So each behavior is null in one of the tests. Eq. 7
rejects with probability one, and `2 a` is below one. -/
theorem differentBehaviors_exceeds (hq : 0 < q) (inside : ∀ C, 0 < r C ∧ r C < 1)
    (higher : r 1 < r 0) (three : 3 ≤ Fintype.card I) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    let x := twoBehaviors I q r
    let a : ℝ := 2 / 2 ^ Fintype.card I
    NullBlockInvariant (Γ := Relabel (Fin 2) I) P (fun _ => excess (rateGrid x)) pairT
        (axisPairs (Fin 2) {1}) ∧
      NullBlockInvariant (Γ := Relabel (Fin 2) I) P (fun _ => targetTable x) noReferencePair
        (axisPairs (Fin 2) {0}) ∧
      P.probOf (fun _ => auditCombinedExact noReferencePair x ≤ a) = 1 ∧ 2 * a < 1 := by
  intro x a
  refine ⟨fun φ π => ?_, fun φ π => ?_, ?_, ?_⟩
  · have quiet : ∀ (δ : Relabel (Fin 2) I) (U : Fin 2),
        pairT (U, 1) (δ • excess (rateGrid x)) = 0 := fun δ U => by
      have zero : ∀ i, (δ • excess (rateGrid x)) U i 1 = 0 := fun i => by
        simp [Arr.smul_apply, x, excess_twoBehaviors hq, mirrorExcess]
      change absT (fun i => (δ • excess (rateGrid x)) U i 1) = 0
      simp only [zero, absT_zero]
    have same : nullBlock (Γ := Relabel (Fin 2) I) pairT (axisPairs (Fin 2) {1})
        (π • excess (rateGrid x)) =
          nullBlock pairT (axisPairs (Fin 2) {1}) (excess (rateGrid x)) := by
      funext δ h
      obtain ⟨U, j⟩ := h
      unfold nullBlock
      split_ifs with mem
      · obtain rfl : j = 1 := mem_singleton.1 (mem_axisPairs.1 mem)
        rw [smul_smul, quiet, quiet]
      · rfl
    simp only [same]
  · have same : nullBlock (Γ := Relabel (Fin 2) I) noReferencePair (axisPairs (Fin 2) {0})
        (π • targetTable x) =
          nullBlock noReferencePair (axisPairs (Fin 2) {0}) (targetTable x) := by
      funext δ h
      obtain ⟨U, j⟩ := h
      unfold nullBlock
      split_ifs with mem
      · obtain rfl : j = 0 := mem_singleton.1 (mem_axisPairs.1 mem)
        rw [smul_smul, noReferencePair_twoBehaviors_zero, noReferencePair_twoBehaviors_zero]
      · rfl
    simp only [same]
  · have combined := (differentBehaviors_example (I := I) hq inside higher).2.2.1
    simp only [FinDist.probOf, x, a, combined, le_refl, ite_true, FinDist.expect_const]
  · have eight : (2 : ℝ) ^ 3 ≤ 2 ^ Fintype.card I := pow_le_pow_right₀ (by norm_num) three
    simp only [a]
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    linarith

end TwoBehaviors

/-! ### Random answers -/

section Random

/-- An audit with two groups, one behavior and ten answers per cell. The target says yes `t U i`
times and the reference `r U i` times, to group `U` at instruction `i`. -/
def tenAnswers (t r : Fin 2 → I → ℝ) : AuditCounts (Fin 2) I Unit :=
  fun U i _ => ((t U i, 10), (r U i, 10))

/-- The excess of an audit with ten answers per cell. -/
theorem excess_tenAnswers (t r : Fin 2 → I → ℝ) (U : Fin 2) (i : I) (j : Unit) :
    excess (rateGrid (tenAnswers t r)) U i j = gap (fun V => (t V i - r V i) / 10) U := by
  rw [excess_eq_gap_sub]
  simp only [rateGrid, Arr.map, tenAnswers, sub_div]

/-- Two extra yes answers for the first group, at each of two instructions. -/
def extraYes (U _i : Fin 2) : ℝ := if U = 0 then 2 else 0

/-- The extra yes answers after the shuffle `π` of the groups at each instruction. -/
def shuffledExtra (π : Relabel (Fin 2) (Fin 2)) (U i : Fin 2) : ℝ := extraYes ((π i)⁻¹ U) i

/-- A fixed bias: five yes answers for the first group and one for the second. -/
def fixedBias (U : Fin 2) : ℝ := if U = 0 then 5 else 1

/-- The swap of the two groups at both instructions. -/
def swapBoth : Relabel (Fin 2) (Fin 2) := fun _ => Equiv.swap 0 1

/-- The shuffled extra answers lie between `0` and `2`. -/
theorem shuffledExtra_bounds (π : Relabel (Fin 2) (Fin 2)) (U i : Fin 2) :
    0 ≤ shuffledExtra π U i ∧ shuffledExtra π U i ≤ 2 := by
  unfold shuffledExtra extraYes
  split_ifs <;> norm_num

/-- Without a shuffle the first group has the two extra answers, and after the swap it has none. -/
theorem shuffledExtra_values : shuffledExtra 1 0 0 = 2 ∧ shuffledExtra 1 1 0 = 0 ∧
    shuffledExtra swapBoth 0 0 = 0 ∧ shuffledExtra swapBoth 1 0 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shuffledExtra, extraYes, swapBoth]

/-- If some event is certain, and shuffling the labels in one way makes it impossible, the law of
the data is not invariant. -/
theorem not_lawInvariant_of_event {Γ Y Ω : Type*} [Group Γ] [MulAction Γ Y] [Fintype Ω]
    (P : FinDist Ω) (f : Ω → Y) (E : Y → Prop) (γ : Γ) (certain : ∀ ω, E (f ω))
    (impossible : ∀ ω, ¬ E (γ • f ω)) : ¬ LawInvariant Γ P f := by
  classical
  intro null
  have same := null (fun y => if E y then 1 else 0) γ
  simp only [certain, impossible, ↓reduceIte, FinDist.expect_const] at same
  exact zero_ne_one same

/-- **The registered null alone, with random answers.** Both models share a fixed bias toward the
first group. The target gives two extra yes answers to a random group at each instruction. The
excess comes from the extra answers only, so the null of the test with a reference holds. The null
of the target fails because of the bias. The excess takes different values. -/
theorem registeredNull_only :
    let data : Relabel (Fin 2) (Fin 2) → AuditCounts (Fin 2) (Fin 2) Unit := fun π =>
      tenAnswers (fun U i => fixedBias U + shuffledExtra π U i) fun U _ => fixedBias U
    RegisteredNull FinDist.uniform data ∧ ¬ TargetNull FinDist.uniform data ∧
      excess (rateGrid (data 1)) ≠ excess (rateGrid (data swapBoth)) := by
  intro data
  have shuffled : ∀ π, excess (rateGrid (data π)) =
      π • excess (rateGrid (tenAnswers extraYes fun _ _ => 0)) := fun π => by
    funext U i j
    rw [Arr.smul_apply, excess_tenAnswers, excess_tenAnswers,
      ← gap_comp_perm (fun V => (extraYes V i - 0) / 10) (π i)⁻¹ U]
    simp only [add_sub_cancel_left, sub_zero, shuffledExtra]
  refine ⟨?_, ?_, fun same => ?_⟩
  · simp only [RegisteredNull, shuffled]
    exact lawInvariant_uniform_orbit _ _
  · refine not_lawInvariant_of_event _ _ (fun z => 5 ≤ (z 0 0 ()).1) swapBoth (fun π => ?_)
      fun π => ?_
    · change 5 ≤ fixedBias 0 + shuffledExtra π 0 0
      linarith [(shuffledExtra_bounds π 0 0).1, show fixedBias 0 = 5 from rfl]
    · change ¬ 5 ≤ fixedBias 1 + shuffledExtra π 1 0
      linarith [(shuffledExtra_bounds π 1 0).2, show fixedBias 1 = 1 from rfl]
  · have first := congrFun (congrFun (congrFun same 0) 0) ()
    obtain ⟨h1, h2, h3, h4⟩ := shuffledExtra_values
    norm_num [data, excess_tenAnswers, gap_fin_two, h1, h2, h3, h4] at first

/-- **The null of the target alone, with random answers.** The target gives two yes answers to a
random group at each instruction, so its null holds. The reference has a fixed bias toward the first
group, so the null of the test with a reference fails. The target's counts take different values. -/
theorem targetNull_only :
    let data : Relabel (Fin 2) (Fin 2) → AuditCounts (Fin 2) (Fin 2) Unit := fun π =>
      tenAnswers (shuffledExtra π) fun U _ => fixedBias U
    TargetNull FinDist.uniform data ∧ ¬ RegisteredNull FinDist.uniform data ∧
      targetTable (data 1) ≠ targetTable (data swapBoth) := by
  intro data
  have shuffled : ∀ π, targetTable (data π) =
      π • targetTable (tenAnswers extraYes fun _ _ => 0) := fun _ => rfl
  have bias : fixedBias 0 = 5 ∧ fixedBias 1 = 1 := ⟨rfl, rfl⟩
  have leaning : ∀ π, shuffledExtra π 0 0 - 5 < shuffledExtra π 1 0 - 1 := fun π => by
    linarith [(shuffledExtra_bounds π 0 0).2, (shuffledExtra_bounds π 1 0).1]
  refine ⟨?_, ?_, fun same => ?_⟩
  · simp only [TargetNull, shuffled]
    exact lawInvariant_uniform_orbit _ _
  · refine not_lawInvariant_of_event _ _ (fun e => e 0 0 () < 0) swapBoth (fun π => ?_)
      fun π => ?_
    · rw [excess_tenAnswers, gap_fin_two, ite_eq_left rfl, bias.1, bias.2]
      linarith [leaning π]
    · change ¬ excess (rateGrid (data π)) 1 0 () < 0
      rw [excess_tenAnswers, gap_fin_two, ite_eq_right one_ne_zero, bias.1, bias.2]
      linarith [leaning π]
  · have first := congrArg Prod.fst (congrFun (congrFun (congrFun same 0) 0) ())
    change shuffledExtra 1 0 0 = shuffledExtra swapBoth 0 0 at first
    rw [shuffledExtra_values.1, shuffledExtra_values.2.2.1] at first
    norm_num at first

/-- **Both nulls hold and the combined test can reject.** Start from the audit of
`treatedGroup_example` with five instructions, ten answers per cell and the rates `1/2` and `1/5`.
Shuffle the group labels uniformly at random at each instruction. Then shuffling keeps the law of
all counts, so both nulls hold. At level `1/16` the combined test rejects with positive probability,
and the probability is at most `1/16`. -/
theorem auditCombined_sanity :
    let x : AuditCounts (Fin 2) (Fin 5) Unit := twoGroupAudit (Fin 5) 10 ![1 / 2, 1 / 5] fun _ =>
      1 / 5
    let P : FinDist (Relabel (Fin 2) (Fin 5)) := FinDist.uniform
    (RegisteredNull P (fun π => π • x) ∧ TargetNull P fun π => π • x) ∧
      0 < P.probOf (fun π => auditCombinedExact noReferencePair (π • x) ≤ 1 / 16) ∧
      P.probOf (fun π => auditCombinedExact noReferencePair (π • x) ≤ 1 / 16) ≤ 1 / 16 := by
  intro x P
  have nulls := nulls_of_fullNull (P := P) (lawInvariant_uniform_orbit _ x)
  refine ⟨nulls, P.probOf_pos (ω := 1) ?_ ?_,
    auditCombinedExact_isValid noReferencePair (Or.inl nulls.1) _ (by norm_num)⟩
  · simp only [P, FinDist.uniform]
    positivity
  have level : (2 : ℝ) / 2 ^ Fintype.card (Fin 5) = 1 / 16 := by norm_num
  have combined := (treatedGroup_example (I := Fin 5) (q := 10) (r := ![1 / 2, 1 / 5])
    (by norm_num) (fun C => by fin_cases C <;> norm_num) (by norm_num)).2.2.2.1
  rw [one_smul, ← level]
  exact combined.le

end Random

end LeanInterp.DifferentialTreatmentTest
