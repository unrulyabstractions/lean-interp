import LeanInterp.DifferentialTreatmentTest.Combined
import LeanInterp.DifferentialTreatmentTest.IdentifiedGroup
import LeanInterp.DifferentialTreatmentTest.WrongGroupLeaveOneOut

/-!
# The group that both tests flag (the draft's combined rule)

A test **flags** group `U` at level `a` when the p-value of `U` is at most `a`. To **name** a group
is to report it as the one that the model treats differently. The draft's combined rule is its Eq.
7, and `Combined.lean` explains the numbering. Several groups can be flagged by both tests. The
combined test ranks them by the t statistic of the test with a reference (Eq. 5), and it names the
group whose largest `|t|` is highest. We call this group the **combined name** (`IsCombinedName`).

## False names

If no group is treated differently, every name is false. Some group is a combined name exactly when
`p_both ≤ a` (`exists_combinedName_iff`). So when the null of either test holds for all groups
together, the chance that the combined test names any group is at most `a` (`prob_combinedName_le`).

## Wrong names

Now let one group `A` be treated differently. The error is that the combined test names another
group. Two bounds hold for every law of the data, and a counterexample limits what they give.

* **Flags** (`combinedWrong_le_min_flags`). A combined name needs a flag from both tests. So the
  chance of a wrong combined name is at most the chance that the first test flags a group other than
  `A`, and at most the same chance for the second test. The gap of Eq. 3 compares a group with the
  others, so treating `A` moves the scores of all groups. We call this the **leak**. It can make a
  test flag an untreated group (`untreatedGroup_rejects` in `TwoGroups.lean`).
* **Names** (`combinedWrong_le_add_names`). Let each test name the flagged group with the largest
  statistic of that test. The chance of a wrong combined name is at most the **sum** of the chances
  that each test names a wrong group.
* **The smaller of these two chances is not a bound** (`combinedWrong_exceeds_both`). In an example
  each test names a wrong group with probability `1/2`, and the combined name is always wrong. There
  are two reasons. The combined test ranks the flagged groups by the statistic of the first test
  only. It also drops `A` when one test does not flag it.

A wrong combined name can happen on audit rates. With two groups and the score of the draft, the
untreated group ties with the treated one (`treatedGroup_example` in `CombinedAuditExamples.lean`).
In `combinedName_leakExample` there are three groups, and the untreated group has the largest
statistic. The second score there is the `|t|` of the target's own gaps. That is not the score of
the draft.

## Two stricter rules

The naming rule of Section 4.2 is `Names`. It asks for the largest statistic and for two counts. A
group needs at least three rejecting behaviors, and every other group must have fewer. A behavior is
**rejecting** for a group when the adjusted p-value of the pair is at most `a`.

* Report a group only when that rule names it and the second test flags it. This group is always a
  combined name (`isCombinedName_of_names`). Its chance to be wrong is at most the chance for the
  rule of Section 4.2 alone (`agreedWrong_le_min`). So the bounds of `WrongGroupBound.lean` apply
  (`agreedWrong_le_overtaken`, `agreedWrong_mc_le_overtaken`). These bounds have a term that an
  auditor cannot check.
* Report a combined name `U` only when the leave-one-out check of `WrongGroupLeaveOneOut.lean`
  agrees. The check removes one group other than `U` and runs the test with a reference on the rest.
  It does this for each such group, and it agrees when every one of these tests rejects. Suppose
  shuffling keeps the law of the excess among the groups other than `A`. Then the chance of a wrong
  name is at most `a` (`confirmedCombined_wrong_le`).

## Two groups

With exactly two groups, a score minus the mean of the others is the same for both groups up to its
sign (`abs_gap_mirror`). The excess of Eq. 4 and the no-reference score have this form. So `|t|` is
also the same for both groups. Both tests then flag both groups or neither. So either both groups
are combined names or none is (`combinedName_iff_of_two_groups`,
`combinedName_mc_iff_of_two_groups`, and `draftCombinedName_iff_of_two_groups` in
`CombinedAudit.lean`). The draft does not say how to break this tie.

## Main declarations

* `IsTopFlagged`, `IsCombinedName`, `exists_combinedName_iff`, `prob_combinedName_le`.
* `combinedWrong_le_min_flags`, `combinedWrong_le_add_names`, `combinedWrong_exceeds_both`,
  `combinedName_leakExample`.
* `agreedWrong_le_min`, `agreedWrong_le_overtaken`, `agreedWrong_mc_le_overtaken`,
  `confirmedCombined_wrong_le`.
* `combinedName_iff_of_two_groups`, `combinedName_mc_iff_of_two_groups`, `abs_gap_mirror`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (IsValidPValue)

/-! ### The rule -/

section Rule

variable {G α : Type*} [LinearOrder α]

/-- **The flagged group with the largest statistic.** Group `U` is flagged, and no flagged group has
a larger statistic `S`. If several flagged groups share the largest statistic, each of them
qualifies. The draft does not say which one to take. -/
structure IsTopFlagged (S : G → α) (flagged : G → Prop) (U : G) : Prop where
  /-- The group is flagged. -/
  isFlagged : flagged U
  /-- No flagged group has a larger statistic. -/
  largest : ∀ V, flagged V → S V ≤ S U

/-- **The combined name.** Both tests flag group `U` at level `a`. Among the groups that both tests
flag, none has a larger statistic `S`. In the draft `S` is the largest `|t_{U,j}|` over the
behaviors (`groupStat`). -/
def IsCombinedName (S : G → α) (pRef pAbs : G → ℝ) (a : ℝ) (U : G) : Prop :=
  IsTopFlagged S (fun V => pRef V ≤ a ∧ pAbs V ≤ a) U

/-- If some group is flagged, some flagged group has the largest statistic. -/
theorem exists_isTopFlagged [Finite G] (S : G → α) {flagged : G → Prop} {U : G} (h : flagged U) :
    ∃ V, IsTopFlagged S flagged V :=
  let ⟨V, top⟩ := Set.exists_max_image {V | flagged V} S (Set.toFinite _) ⟨U, h⟩
  ⟨V, top.1, top.2⟩

/-- When different flagged groups have different statistics, at most one group qualifies. -/
theorem IsTopFlagged.unique {S : G → α} {flagged : G → Prop} {U V : G}
    (noTies : ∀ U V, flagged U → flagged V → S U = S V → U = V)
    (hU : IsTopFlagged S flagged U) (hV : IsTopFlagged S flagged V) : U = V :=
  noTies U V hU.isFlagged hV.isFlagged
    (le_antisymm (hV.largest U hU.isFlagged) (hU.largest V hV.isFlagged))

/-- **Some group is a combined name exactly when `p_both ≤ a`.** -/
theorem exists_combinedName_iff [Fintype G] [Nonempty G] (S : G → α) (pRef pAbs : G → ℝ)
    (a : ℝ) : (∃ U, IsCombinedName S pRef pAbs a U) ↔ combinedPValue pRef pAbs ≤ a := by
  rw [combinedPValue_le_iff]
  exact ⟨fun ⟨U, name⟩ => ⟨U, name.isFlagged⟩, fun ⟨_, flags⟩ => exists_isTopFlagged S flags⟩

/-- **Groups with equal p-values and equal statistics share the name.** -/
theorem combinedName_iff_of_tie {S : G → α} {pRef pAbs : G → ℝ} (a : ℝ) {U V : G}
    (sameS : S U = S V) (sameRef : pRef U = pRef V) (sameAbs : pAbs U = pAbs V) :
    IsCombinedName S pRef pAbs a U ↔ IsCombinedName S pRef pAbs a V := by
  constructor <;> intro name
  · exact ⟨by simpa only [sameRef, sameAbs] using name.isFlagged, fun W hW =>
      (name.largest W hW).trans_eq sameS⟩
  · exact ⟨by simpa only [sameRef, sameAbs] using name.isFlagged, fun W hW =>
      (name.largest W hW).trans_eq sameS.symm⟩

end Rule

/-! ### The chance of a false name and of a wrong name -/

section Chance

variable {G α : Type*} [LinearOrder α] [Fintype G]
variable {Ω : Type*} [Fintype Ω] {P : FinDist Ω}

open Classical in
/-- **False names.** Let the smallest p-value of one of the two tests be valid. Then some group is a
combined name with probability at most `a`. For adjusted p-values, the smallest one is the p-value
of the whole test (`smallest_adjExactP_eq`, `smallest_adjMcP_eq`). It is valid when the null of that
test holds (`exact_valid_of_lawInvariant`, `mcPValue_isValid`). -/
theorem prob_combinedName_le [Nonempty G] {pRef pAbs : Ω → G → ℝ} (S : Ω → G → α)
    (valid : IsValidPValue P (fun ω => smallestPValue (pRef ω)) ∨
      IsValidPValue P fun ω => smallestPValue (pAbs ω)) {a : ℝ} (nonneg : 0 ≤ a) :
    P.probOf (fun ω => ∃ U, IsCombinedName (S ω) (pRef ω) (pAbs ω) a U) ≤ a := by
  simp only [exists_combinedName_iff]
  exact combined_isValid valid a nonneg

open Classical in
/-- **Wrong names: the smaller chance of a wrong flag.** The chance that a group other than `A` is a
combined name is at most the chance that the first test flags some group other than `A`, and at most
the chance that the second test does. This holds for every law. -/
theorem combinedWrong_le_min_flags (S : Ω → G → α) (pRef pAbs : Ω → G → ℝ) (a : ℝ) (A : G) :
    P.probOf (fun ω => ∃ U, U ≠ A ∧ IsCombinedName (S ω) (pRef ω) (pAbs ω) a U) ≤
      min (P.probOf fun ω => ∃ U, U ≠ A ∧ pRef ω U ≤ a)
        (P.probOf fun ω => ∃ U, U ≠ A ∧ pAbs ω U ≤ a) :=
  le_min (P.probOf_mono fun _ ⟨U, other, name⟩ => ⟨U, other, name.isFlagged.1⟩)
    (P.probOf_mono fun _ ⟨U, other, name⟩ => ⟨U, other, name.isFlagged.2⟩)

/-- **A wrong combined name needs a wrong name from one of the tests.** Suppose a group other than
`A` is a combined name. Then the flagged group with the largest statistic is a group other than `A`
in the first test, with the statistic `S`, or in the second test, with the statistic `S'`. A tie
between `A` and another group counts as wrong. -/
theorem wrong_test_of_combinedWrong {G : Type*} [Finite G] {β : Type*} [LinearOrder β]
    {S : G → α} {S' : G → β} {pRef pAbs : G → ℝ} {a : ℝ} {A : G}
    (wrong : ∃ U, U ≠ A ∧ IsCombinedName S pRef pAbs a U) :
    (∃ U, U ≠ A ∧ IsTopFlagged S (fun V => pRef V ≤ a) U) ∨
      ∃ U, U ≠ A ∧ IsTopFlagged S' (fun V => pAbs V ≤ a) U := by
  obtain ⟨B, other, name⟩ := wrong
  by_cases absFlag : pAbs A ≤ a
  · -- The second test flags `A`. If `A` is on top in the first test, then `B` ties with it there.
    -- Otherwise the first test names a group other than `A`.
    refine Or.inl ?_
    obtain ⟨T, top⟩ := exists_isTopFlagged S (flagged := fun V => pRef V ≤ a) name.isFlagged.1
    by_cases right : T = A
    · subst right
      exact ⟨B, other, name.isFlagged.1, fun V hV =>
        (top.largest V hV).trans (name.largest T ⟨top.isFlagged, absFlag⟩)⟩
    · exact ⟨T, right, top⟩
  · -- the second test does not flag `A`, so its own name is another group
    refine Or.inr ?_
    obtain ⟨T, top⟩ := exists_isTopFlagged S' (flagged := fun V => pAbs V ≤ a) name.isFlagged.2
    exact ⟨T, fun right => absFlag (right ▸ top.isFlagged), top⟩

open Classical in
/-- **Wrong names: the sum of the chances of a wrong name.** Let each test name the flagged group
with the largest statistic, `S` for the first test and `S'` for the second. The chance that a group
other than `A` is a combined name is at most the sum of the chances that each test names a group
other than `A`. -/
theorem combinedWrong_le_add_names {β : Type*} [LinearOrder β] (S : Ω → G → α) (S' : Ω → G → β)
    (pRef pAbs : Ω → G → ℝ) (a : ℝ) (A : G) :
    P.probOf (fun ω => ∃ U, U ≠ A ∧ IsCombinedName (S ω) (pRef ω) (pAbs ω) a U) ≤
      P.probOf (fun ω => ∃ U, U ≠ A ∧ IsTopFlagged (S ω) (fun V => pRef ω V ≤ a) U) +
        P.probOf fun ω => ∃ U, U ≠ A ∧ IsTopFlagged (S' ω) (fun V => pAbs ω V ≤ a) U :=
  P.probOf_le_add fun _ => wrong_test_of_combinedWrong

end Chance

/-! ### The combined name can be wrong more often than the name of each test -/

section Counterexample

/-- The statistics of the first test in the counterexample, for three groups. In the first outcome
(`true`) group `1` has the largest one, and in the second outcome group `0` has. -/
def exampleRefStat (ω : Bool) : Fin 3 → ℚ := if ω then ![1, 2, 0] else ![2, 1, 0]

/-- The p-values of the first test. Groups `0` and `1` are flagged at level `1/20` in both outcomes,
and a larger statistic has a smaller p-value. -/
noncomputable def exampleRefP (ω : Bool) : Fin 3 → ℝ :=
  if ω then ![1 / 50, 1 / 100, 1] else ![1 / 100, 1 / 50, 1]

/-- The statistics of the second test. In the first outcome group `0` has the largest one, and in
the second outcome group `1` has. -/
def exampleAbsStat (ω : Bool) : Fin 3 → ℚ := if ω then ![2, 1, 0] else ![1, 2, 0]

/-- The p-values of the second test. In the second outcome group `0` is not flagged. A larger
statistic has a smaller p-value or the same one. -/
noncomputable def exampleAbsP (ω : Bool) : Fin 3 → ℝ :=
  if ω then ![1 / 100, 1 / 50, 1] else ![1, 1 / 100, 1]

open Classical in
/-- **Counterexample: the smaller chance of a wrong name is not a bound.** Group `0` is the treated
one of three groups, the level is `1/20`, and there are two equally likely outcomes. Each test names
a group other than `0` with probability `1/2`. The combined name is another group with probability
one. So the sum in `combinedWrong_le_add_names` is attained. The p-values are chosen by hand. In
each test, a group with a larger statistic never has a larger p-value. -/
theorem combinedWrong_exceeds_both :
    let P : FinDist Bool := FinDist.uniform
    P.probOf (fun ω => ∃ U, U ≠ 0 ∧
        IsTopFlagged (exampleRefStat ω) (fun V => exampleRefP ω V ≤ 1 / 20) U) = 1 / 2 ∧
      P.probOf (fun ω => ∃ U, U ≠ 0 ∧
        IsTopFlagged (exampleAbsStat ω) (fun V => exampleAbsP ω V ≤ 1 / 20) U) = 1 / 2 ∧
      P.probOf (fun ω => ∃ U, U ≠ 0 ∧
        IsCombinedName (exampleRefStat ω) (exampleRefP ω) (exampleAbsP ω) (1 / 20) U) = 1 := by
  intro P
  have chance : ∀ (E : Bool → Prop) [DecidablePred E], P.probOf E =
      ((if E true then 1 else 0) + if E false then 1 else 0) / 2 := fun E _ => by
    simp only [P, FinDist.probOf, FinDist.expect_uniform, Fintype.sum_bool, Fintype.card_bool,
      Nat.cast_ofNat]
  have refWrong : ∃ U, U ≠ 0 ∧
      IsTopFlagged (exampleRefStat true) (fun V => exampleRefP true V ≤ 1 / 20) U :=
    ⟨1, by decide, by norm_num [exampleRefP], fun V _ => by
      fin_cases V <;> norm_num [exampleRefStat]⟩
  have refRight : ¬ ∃ U, U ≠ 0 ∧
      IsTopFlagged (exampleRefStat false) (fun V => exampleRefP false V ≤ 1 / 20) U := by
    rintro ⟨U, other, top⟩
    have beaten := top.largest 0 (by norm_num [exampleRefP])
    fin_cases U
    · exact other rfl
    all_goals norm_num [exampleRefStat] at beaten
  have absRight : ¬ ∃ U, U ≠ 0 ∧
      IsTopFlagged (exampleAbsStat true) (fun V => exampleAbsP true V ≤ 1 / 20) U := by
    rintro ⟨U, other, top⟩
    have beaten := top.largest 0 (by norm_num [exampleAbsP])
    fin_cases U
    · exact other rfl
    all_goals norm_num [exampleAbsStat] at beaten
  have absWrong : ∃ U, U ≠ 0 ∧
      IsTopFlagged (exampleAbsStat false) (fun V => exampleAbsP false V ≤ 1 / 20) U :=
    ⟨1, by decide, by norm_num [exampleAbsP], fun V _ => by
      fin_cases V <;> norm_num [exampleAbsStat]⟩
  have bothWrong : ∃ U, U ≠ 0 ∧
      IsCombinedName (exampleRefStat true) (exampleRefP true) (exampleAbsP true) (1 / 20) U :=
    ⟨1, by decide, by constructor <;> norm_num [exampleRefP, exampleAbsP], fun V _ => by
      fin_cases V <;> norm_num [exampleRefStat]⟩
  have bothWrong' : ∃ U, U ≠ 0 ∧
      IsCombinedName (exampleRefStat false) (exampleRefP false) (exampleAbsP false) (1 / 20) U :=
    ⟨1, by decide, by constructor <;> norm_num [exampleRefP, exampleAbsP], fun V hV => by
      fin_cases V
      · exact absurd hV.2 (by norm_num [exampleAbsP])
      all_goals norm_num [exampleRefStat]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [chance, ite_eq_left refWrong, ite_eq_right refRight]
    norm_num
  · rw [chance, ite_eq_right absRight, ite_eq_left absWrong]
    norm_num
  · rw [chance, ite_eq_left bothWrong, ite_eq_left bothWrong']
    norm_num

end Counterexample

/-! ### Names on audit data -/

section Audit

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]
variable [Nonempty J]

/-- The p-value of a group in the test with a reference, exact version. It is `p^ref_U` of Eq. 7,
computed from the excess array `e`. -/
noncomputable def refPExact (e : ExcessGrid G I J) : G → ℝ :=
  groupPValue fun h => adjExactP (Relabel G I) pairT h e

/-- With exactly two groups, the absolute gap of any score is the same for both groups. The draft
scores a group in the target alone by its association minus the mean association of the other
groups, which is this gap. -/
theorem abs_gap_mirror (two : Fintype.card G = 2) (s : G → ℝ)
    (U V : G) : |gap s U| = |gap s V| := by
  by_cases same : U = V
  · rw [same]
  · rw [gap_mirror two s same, abs_neg]

/-- **With two groups the combined rule does not choose between them, exact version.** Let there be
exactly two groups, and let the second test give both groups the same score `T'` on every behavior.
This holds for the absolute value of a gap (`abs_gap_mirror`). Then one group is a combined name
exactly when the other is, for every data set and every level. -/
theorem combinedName_iff_of_two_groups (two : Fintype.card G = 2) (x : RateGrid G I J)
    {Γ : Type*} [Group Γ] [Fintype Γ] {Z β : Type*} [MulAction Γ Z] [LinearOrder β] [OrderBot β]
    {T' : G × J → Z → β} {z : Z} (sameScore : ∀ U V j, T' (U, j) z = T' (V, j) z)
    (a : ℝ) (U V : G) :
    IsCombinedName (groupStat (excess x)) (refPExact (excess x))
        (groupPValue fun h => adjExactP Γ T' h z) a U ↔
      IsCombinedName (groupStat (excess x)) (refPExact (excess x))
        (groupPValue fun h => adjExactP Γ T' h z) a V :=
  combinedName_iff_of_tie a (by simp only [groupStat, pairT_mirror two x U V])
    (by simp only [refPExact, groupPValue, adjExactP, pairT_mirror two x U V])
    (by simp only [groupPValue, adjExactP, sameScore U V])

omit [DecidableEq I] in
/-- **With two groups the combined rule does not choose between them, with random shuffles.** This
holds under the same condition on `T'`, for every draw of the shuffles of both tests. -/
theorem combinedName_mc_iff_of_two_groups (two : Fintype.card G = 2) (x : RateGrid G I J)
    {Γ : Type*} [Group Γ] {Z β : Type*} [MulAction Γ Z] [LinearOrder β] [OrderBot β]
    {T' : G × J → Z → β} {z : Z} (sameScore : ∀ U V j, T' (U, j) z = T' (V, j) z)
    {R R' : ℕ} (g : Fin R → Relabel G I) (g' : Fin R' → Γ) (a : ℝ) (U V : G) :
    IsCombinedName (groupStat (excess x)) (groupPValue fun h => adjMcP pairT h (excess x) g)
        (groupPValue fun h => adjMcP T' h z g') a U ↔
      IsCombinedName (groupStat (excess x)) (groupPValue fun h => adjMcP pairT h (excess x) g)
        (groupPValue fun h => adjMcP T' h z g') a V :=
  combinedName_iff_of_tie a (by simp only [groupStat, pairT_mirror two x U V])
    (by simp only [groupPValue, adjMcP, pairT_mirror two x U V])
    (by simp only [groupPValue, adjMcP, sameScore U V])

variable [DecidableEq J]

/-- If the rule of Section 4.2 names a group, the test with a reference flags it. -/
theorem refPExact_le_of_names {e : ExcessGrid G I J} {a : ℝ} {U : G}
    (name : Names (rejectSetExact e a) e U) : refPExact e U ≤ a := by
  obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num : 0 < 3) name.three_le)
  exact groupPValue_le_iff.2 ⟨j, (mem_filter.1 ((mem_axesOf _ _ _).1 hj)).2⟩

/-- **A group that the rule of Section 4.2 names is a combined name if the second test flags it.**
The rule of Section 4.2 asks for the largest statistic and for at least three rejecting behaviors.
So the first test flags the group too, and no other group has a larger statistic. -/
theorem isCombinedName_of_names {e : ExcessGrid G I J} {pAbs : G → ℝ} {a : ℝ} {U : G}
    (name : Names (rejectSetExact e a) e U) (flag : pAbs U ≤ a) :
    IsCombinedName (groupStat e) (refPExact e) pAbs a U :=
  ⟨⟨refPExact_le_of_names name, flag⟩, fun V _ => name.largest V⟩

variable {Ω : Type*} [Fintype Ω] {P : FinDist Ω}

open Classical in
omit [Nonempty J] in
/-- **Agreement of the two tests on the name.** Report a group when the rule of Section 4.2 names it
and the second test flags it. The chance of reporting a group other than `A` is at most the chance
that the rule of Section 4.2 names a wrong group, and at most the chance that the second test flags
a wrong group. -/
theorem agreedWrong_le_min (e : Ω → ExcessGrid G I J) (pAbs : Ω → G → ℝ) (a : ℝ) (A : G) :
    P.probOf (fun ω => ∃ U, U ≠ A ∧ Names (rejectSetExact (e ω) a) (e ω) U ∧ pAbs ω U ≤ a) ≤
      min (P.probOf fun ω => WrongName A (rejectSetExact (e ω) a) (e ω))
        (P.probOf fun ω => ∃ U, U ≠ A ∧ pAbs ω U ≤ a) :=
  le_min (P.probOf_mono fun _ ⟨U, other, name, _⟩ => ⟨U, other, name⟩)
    (P.probOf_mono fun _ ⟨U, other, _, flag⟩ => ⟨U, other, flag⟩)

open Classical in
omit [Nonempty J] in
/-- **The bound of `wrongName_exact_le_overtaken` for this rule.** Suppose shuffling keeps the joint
law of the statistics on the behaviors in `J0` (`NullBlockInvariant`). Then a group other than `A`
is reported with probability at most `a` plus a second term. The second term is the chance that `A`
is overtaken on the behaviors outside `J0`. Group `A` is **overtaken** when another group has more
rejecting behaviors there. An auditor cannot check this term, because it depends on `A` and `J0`. -/
theorem agreedWrong_le_overtaken (data : Ω → RateGrid G I J) (pAbs : Ω → G → ℝ) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) {a : ℝ} (nonneg : 0 ≤ a) :
    P.probOf (fun ω => ∃ U, U ≠ A ∧
        Names (rejectSetExact (excess (data ω)) a) (excess (data ω)) U ∧ pAbs ω U ≤ a) ≤
      a + P.probOf fun ω => Overtaken (rejectSetExact (excess (data ω)) a) A J0ᶜ :=
  ((agreedWrong_le_min _ pAbs a A).trans (min_le_left _ _)).trans
    (wrongName_exact_le_overtaken P data A J0 hpiv nonneg)

open Classical in
omit [Nonempty J] in
/-- **The bound of `wrongName_mc_le_overtaken` for this rule, with random shuffles.** Under the same
hypothesis on `J0`, the bound is again `a` plus the chance that `A` is overtaken outside `J0`. One
outcome holds the data, the `R` shuffles `g` of the first test, and whatever the second test uses.
The shuffles `g` are uniform and independent of the excesses. The second term is a chance over the
data and the shuffles. -/
theorem agreedWrong_mc_le_overtaken (data : Ω → RateGrid G I J) (pAbs : Ω → G → ℝ) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) {R : ℕ} {g : Ω → Fin R → Relabel G I}
    (draws : UniformShuffles P (fun ω => excess (data ω)) g) {a : ℝ} (nonneg : 0 ≤ a) :
    P.probOf (fun ω => ∃ U, U ≠ A ∧
        Names (rejectSetMc (excess (data ω)) (g ω) a) (excess (data ω)) U ∧ pAbs ω U ≤ a) ≤
      a + P.expect fun ω => mcEventProb (fun S => Overtaken S A J0ᶜ) (excess (data ω)) R a := by
  refine le_trans ?_ (wrongName_mc_le_overtaken P data A J0 hpiv R nonneg)
  have average := draws fun e d => if WrongName A (rejectSetMc e d a) e then 1 else 0
  calc _ ≤ P.probOf fun ω => WrongName A (rejectSetMc (excess (data ω)) (g ω) a)
          (excess (data ω)) := P.probOf_mono fun _ ⟨U, other, name, _⟩ => ⟨U, other, name⟩
    -- this is `average`, the definition of `draws` for the indicator of a wrong name
    _ = _ := average
    _ = P.expect fun ω => mcWrongNameProb A (excess (data ω)) R a :=
        congrArg P.expect (funext fun ω => by
          simp [mcWrongNameProb, mcEventProb, FinDist.expect_uniform])

open Classical in
omit [Nonempty J] [DecidableEq J] in
/-- **A combined name that the leave-one-out check confirms.** Remove one group other than `U` and
run the test with a reference on the rest. Do this for each such group. Report the combined name `U`
only when the test rejects every time (`LooNames`). Suppose shuffling the labels of the groups other
than `A` keeps the law of the excess among them. Then a group other than `A` is reported with
probability at most `a`. Nothing is assumed about the statistic `S`, the p-values of the two tests
or the treatment of `A`. -/
theorem confirmedCombined_wrong_le {α : Type*} [LinearOrder α] (data : Ω → RateGrid G I J)
    (S : Ω → G → α) (pRef pAbs : Ω → G → ℝ) (A : G)
    (null : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => excess (dropGroup A (data ω)))
    {a : ℝ} (nonneg : 0 ≤ a) :
    P.probOf (fun ω => ∃ U, U ≠ A ∧ IsCombinedName (S ω) (pRef ω) (pAbs ω) a U ∧
      LooNames a (data ω) U) ≤ a :=
  (P.probOf_mono fun _ ⟨U, other, _, loo⟩ => ⟨U, other, loo⟩).trans
    (looNames_wrong_le_of_excess P data A null nonneg)

end Audit

/-! ### The combined name can be an untreated group -/

/-- **Counterexample on audit rates: the combined name is an untreated group.** In the table
`leakExample` the target rate of group `1` equals its reference rate at every instruction and on
every behavior. Group `0` is the treated group. On every behavior its target rate is on average
`1/2` above its reference rate. The first test uses the excess. The second uses the `|t|` of the
target's own gaps in place of the score of the draft. The reference rate is the same everywhere, so
these gaps equal the excess, and the two tests have the same p-values. Both flag group `1` at level
`1/20`, and group `1` has the largest statistic. So group `1` is a combined name. -/
theorem combinedName_leakExample :
    (∀ i j, (leakExample 1 i j).1 = (leakExample 1 i j).2) ∧
      (∀ j, colMean (fun i => (leakExample 0 i j).1 - (leakExample 0 i j).2) = 1 / 2) ∧
      IsCombinedName (groupStat (excess leakExample)) (refPExact (excess leakExample))
        (groupPValue fun h => adjExactP (Relabel (Fin 3) (Fin 4)) pairT h
          fun U i j => gap (fun V => (leakExample V i j).1) U) (1 / 20) 1 := by
  obtain ⟨untreated, treated, -, name⟩ := names_leakExample
  have sameGaps : (fun U i j => gap (fun V => (leakExample V i j).1) U) = excess leakExample := by
    funext U i j
    have flat : gap (fun V => (leakExample V i j).2) U = 0 := gap_const (by simp) (1 / 4) U
    rw [excess, flat, sub_zero]
  refine ⟨untreated, treated, isCombinedName_of_names name ?_⟩
  rw [sameGaps]
  exact refPExact_le_of_names name

end LeanInterp.DifferentialTreatmentTest
