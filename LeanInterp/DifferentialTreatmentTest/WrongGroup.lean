import LeanInterp.DifferentialTreatmentTest.IdentifiedRule

/-!
# Can the audit name the wrong group? (Section 4.2, our addition)

An auditor acts on the name the pipeline returns. So the error that matters is this one: exactly
one group `A` is treated differently, and the pipeline names some other group `B`. This file says
what must happen on the data for that error. `WrongGroupBound.lean` turns it into a probability.

**Why the family-wise guarantee does not settle it.** The gap of Equation 3 compares a group with
the mean of all others. Treating `A` moves the reference of every other group, so an untreated
group's gap moves too. We call this the **leak**. Because of the leak, an untreated group's pair
is not a true null on a treated axis, and it can reject (`untreatedGroup_rejects`). The max-T
adjustment promises nothing about such pairs.

**Words we use.** A pair **rejects** when its max-T adjusted p-value (`MaxT.lean`) is at most the
level `a`. A set of pairs has **strong control** when the chance that any of them rejects is at most
`a`, whatever the other pairs do.

**The rule.** `Names R e B` says that the current rule of Section 4.2 (`IdentifiedRule.lean`) names
`B`. Group `B` has the largest statistic, at least three rejecting axes, and more of them than any
other group. We also read the rule in two steps: find the leader, then ask whether it has enough
axes (`names_iff_leader`). The results use only the strict plurality of rejecting axes. So they also
hold for the rule `nameGroup` of `Naming.lean`, which accepts two rejecting axes in audits with at
most 20 (`wrongPlurality_of_nameGroup`).

**The argument.** Split the axes into a set `J0` and the others. To name `B`, the rule needs more
rejecting axes for `B` than for `A`. So `B` rejects on some axis of `J0`, or `B` has more rejecting
axes than `A` outside `J0` (`wrongPlurality_split`). We say in the second case that `A` is
**overtaken** there (`Overtaken`).

**A condition on the statistics.** `CountLeadsOn e A J1` says that, at every cutoff, no other group
has more axes of `J1` above the cutoff than `A` has. Then `A` is not overtaken on `J1`, whatever the
cutoff of the test is (`not_overtaken_of_countLeadsOn`, `countLeadsOn_iff_cutoff`). It holds when
`A` has the largest `|t|` on every axis of `J1` (`countLeadsOn_of_leadsOn`). An auditor can check
neither condition, because both name the treated group `A`.

## Main declarations

* `Names`, `names_iff_leader`, `namesFromThree`, `IsLeader`, `WrongName`, `WrongPlurality`.
* `Overtaken`, `wrongPlurality_split`.
* `CountLeadsOn`, `LeadsOn`, `axisPairs`.
* `null_axis_count_of_lt`, `null_axis_count_of_names`: the count a wrong name needs, on fixed data.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J] [DecidableEq J]

/-! ### The rule and the error -/

/-- **The second step of the rule.** Given the rejecting pairs `R` and a group `cstar` with the
largest statistic, name `cstar` when it has more rejecting axes than every other group and at
least three of them. Otherwise name no one. -/
def namesFromThree (R : Finset (G × J)) (cstar : G) : Option G :=
  if (∀ c, c ≠ cstar → #(axesOf R c) < #(axesOf R cstar)) ∧ 3 ≤ #(axesOf R cstar)
  then some cstar else none

/-- Group `c` is a **leader** when one of its pairs attains the largest statistic `S`. -/
def IsLeader (e : ExcessGrid G I J) (c : G) : Prop := ∃ j, pairT (c, j) e = statS e

/-- The pipeline **names** group `B`, given the rejecting pairs `R` and the excess array `e`: `B`
meets the three conditions of the current rule. -/
def Names (R : Finset (G × J)) (e : ExcessGrid G I J) (B : G) : Prop :=
  IsIdentified (groupStat e) R B

/-- **The auditor's error.** The pipeline names some group other than `A`. This is an error when `A`
is the only treated group. The definition itself does not assume that. -/
def WrongName (A : G) (R : Finset (G × J)) (e : ExcessGrid G I J) : Prop :=
  ∃ B, B ≠ A ∧ Names R e B

/-- **A wrong plurality**: some group other than `A` has more rejecting axes than every other group.
Any rule that asks for a strict plurality can name a wrong group only in this case. -/
def WrongPlurality (A : G) (R : Finset (G × J)) : Prop :=
  ∃ B, B ≠ A ∧ ∀ c, c ≠ B → #(axesOf R c) < #(axesOf R B)

omit [Fintype J] in
/-- The rule accepts `B` exactly when `B` has more rejecting axes than every other group and at
least three. -/
theorem namesFromThree_eq_some_iff (R : Finset (G × J)) (B : G) :
    namesFromThree R B = some B ↔
      (∀ c, c ≠ B → #(axesOf R c) < #(axesOf R B)) ∧ 3 ≤ #(axesOf R B) := by
  unfold namesFromThree
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h' h⟩

omit [DecidableEq G] [DecidableEq J] in
/-- A group is a leader in the sense of `WrongGroup.lean` exactly when no group has a larger
statistic, provided the audit has an axis. -/
theorem isLeader_iff_groupStat [Nonempty J] (e : ExcessGrid G I J) (c : G) :
    IsLeader e c ↔ ∀ c', groupStat e c' ≤ groupStat e c := by
  constructor
  · rintro ⟨j, hj⟩ c'
    refine le_trans ?_ (pairT_le_groupStat e c j)
    rw [hj, statS_eq_sup_groupStat]
    exact le_sup (f := groupStat e) (mem_univ c')
  · intro h
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup univ univ_nonempty fun j => pairT (c, j) e
    exact ⟨j, hj.symm.trans (groupStat_eq_statS e h)⟩

/-- **The rule in two steps.** The pipeline names `B` exactly when `B` is a leader and
`namesFromThree` accepts it. If several groups tie for the largest statistic, we ask this of each of
them, and at most one can pass (`Names.unique`). -/
theorem names_iff_leader (R : Finset (G × J)) (e : ExcessGrid G I J) (B : G) :
    Names R e B ↔ IsLeader e B ∧ namesFromThree R B = some B := by
  have key : ∀ _ : 3 ≤ #(axesOf R B),
      (IsLeader e B ↔ ∀ c', groupStat e c' ≤ groupStat e B) := fun h3 =>
    have : Nonempty J := (card_pos.1 (by omega : 0 < #(axesOf R B))).elim fun j _ => ⟨j⟩
    isLeader_iff_groupStat e B
  rw [namesFromThree_eq_some_iff]
  exact ⟨fun h => ⟨(key h.three_le).2 h.largest, h.plurality, h.three_le⟩,
    fun h => ⟨(key h.2.2).1 h.1, h.2.2, h.2.1⟩⟩

omit [Fintype G] in
/-- `Names` is the condition `IsIdentified` for the statistics of the groups. -/
theorem names_iff_isIdentified (e : ExcessGrid G I J) (R : Finset (G × J)) (c : G) :
    Names R e c ↔ IsIdentified (groupStat e) R c :=
  Iff.rfl

omit [Fintype G] in
/-- A wrong name needs a wrong plurality. -/
theorem WrongName.wrongPlurality {A : G} {R : Finset (G × J)} {e : ExcessGrid G I J}
    (h : WrongName A R e) : WrongPlurality A R := by
  obtain ⟨B, hBA, hB⟩ := h
  exact ⟨B, hBA, hB.plurality⟩

/-- The rule `nameGroup`, whose threshold depends on the number of axes, also needs a wrong
plurality to name a wrong group. -/
theorem wrongPlurality_of_nameGroup {A B : G} {R : Finset (G × J)} (hBA : B ≠ A)
    (h : nameGroup R B = some B) : WrongPlurality A R := by
  unfold nameGroup at h
  split_ifs at h with hrule
  exact ⟨B, hBA, hrule.1⟩

omit [Fintype G] in
/-- The pipeline names at most one group. -/
theorem Names.unique {R : Finset (G × J)} {e : ExcessGrid G I J} {B B' : G}
    (h : Names R e B) (h' : Names R e B') : B = B' :=
  IsIdentified.unique h h'

/-- If every group rejects on the same axes, and there are at least two groups, the pipeline names
no one. -/
theorem not_names_of_symmetric (R : Finset (G × J)) (e : ExcessGrid G I J)
    (hN : 2 ≤ Fintype.card G) (hsym : ∀ c c' j, (c, j) ∈ R ↔ (c', j) ∈ R) (B : G) :
    ¬ Names R e B :=
  identifyGroup_eq_none_iff.1 (identifyGroup_eq_none_of_symmetric hN (groupStat e) R hsym) B

/-! ### Rejection sets are cut off at a value of the statistic -/

/-- A set of pairs is **cut from above** when it contains, with each pair, every pair whose `|t|`
is at least as large. -/
def IsUpperCut (e : ExcessGrid G I J) (R : Finset (G × J)) : Prop :=
  ∀ h h', pairT h e ≤ pairT h' e → h ∈ R → h' ∈ R

omit [DecidableEq J] in
/-- The exact max-T rejections are cut from above, because the adjusted p-value falls as `|t|`
grows. -/
theorem isUpperCut_rejectSetExact [DecidableEq I] (e : ExcessGrid G I J) (a : ℝ) :
    IsUpperCut e (rejectSetExact e a) := by
  intro h h' hle hh
  simp only [rejectSetExact, mem_filter, mem_univ, true_and] at hh ⊢
  exact (adjExactP_anti pairT e hle).trans hh

omit [DecidableEq G] [DecidableEq J] in
/-- The Monte Carlo max-T rejections are cut from above, for every draw of shuffles. -/
theorem isUpperCut_rejectSetMc (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I)
    (a : ℝ) : IsUpperCut e (rejectSetMc e g a) := by
  intro h h' hle hh
  simp only [rejectSetMc, mem_filter, mem_univ, true_and] at hh ⊢
  exact (adjMcP_anti pairT e g hle).trans hh

/-! ### The condition on the treated axes -/

/-- **Group `A` leads on the axes `J1`**: no other group has a larger `|t|` on any of them. -/
def LeadsOn (e : ExcessGrid G I J) (A : G) (J1 : Finset J) : Prop :=
  ∀ c, c ≠ A → ∀ j ∈ J1, pairT (c, j) e ≤ pairT (A, j) e

/-- **Group `A` leads the count on the axes `J1`**: at every cutoff `u`, no other group has more
axes of `J1` with `|t| ≥ u` than `A` has. -/
def CountLeadsOn (e : ExcessGrid G I J) (A : G) (J1 : Finset J) : Prop :=
  ∀ c, c ≠ A → ∀ u : EReal, #{j ∈ J1 | u ≤ pairT (c, j) e} ≤ #{j ∈ J1 | u ≤ pairT (A, j) e}

/-- The pairs that a **cutoff test** rejects: all pairs with `|t|` at least `u`. -/
noncomputable def cutoffSet (e : ExcessGrid G I J) (u : EReal) : Finset (G × J) :=
  univ.filter fun h => u ≤ pairT h e

omit [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- Leading on every axis implies leading the count. -/
theorem countLeadsOn_of_leadsOn {e : ExcessGrid G I J} {A : G} {J1 : Finset J}
    (h : LeadsOn e A J1) : CountLeadsOn e A J1 := by
  intro c hc u
  refine card_le_card fun j hj => ?_
  rw [mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.trans (h c hc j hj.1)⟩

/-- **The condition is the exact one for cutoff tests.** Group `A` leads the count on `J1` if and
only if every cutoff test gives each other group at most as many rejecting axes in `J1` as it
gives `A`. -/
theorem countLeadsOn_iff_cutoff (e : ExcessGrid G I J) (A : G) (J1 : Finset J) :
    CountLeadsOn e A J1 ↔ ∀ c, c ≠ A → ∀ u,
      #(axesOf (cutoffSet e u) c ∩ J1) ≤ #(axesOf (cutoffSet e u) A ∩ J1) := by
  have key : ∀ c u, axesOf (cutoffSet e u) c ∩ J1 = {j ∈ J1 | u ≤ pairT (c, j) e} := by
    intro c u
    ext j
    simp [mem_axesOf, cutoffSet, and_comm]
  simp only [key]
  rfl

omit [Fintype G] [Fintype J] in
/-- When `A` leads the count on `J1`, any rejection set cut from above gives each other group at
most as many rejecting axes in `J1` as it gives `A`. -/
theorem card_axesOf_inter_le {e : ExcessGrid G I J} {R : Finset (G × J)} (hR : IsUpperCut e R)
    {A : G} {J1 : Finset J} (hlead : CountLeadsOn e A J1) {c : G} (hc : c ≠ A) :
    #(axesOf R c ∩ J1) ≤ #(axesOf R A ∩ J1) := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simp [axesOf]
  · -- the cutoff is the smallest rejecting statistic
    obtain ⟨h₀, hh₀, hmin⟩ := R.exists_min_image (fun h => pairT h e) hne
    have key : ∀ d, axesOf R d ∩ J1 = {j ∈ J1 | pairT h₀ e ≤ pairT (d, j) e} := by
      intro d
      ext j
      rw [mem_inter, mem_axesOf, mem_filter, and_comm]
      exact and_congr_right fun _ => ⟨fun h => hmin _ h, fun h => hR _ _ h hh₀⟩
    rw [key, key]
    exact hlead c hc _

/-! ### What a wrong name needs, on fixed data -/

omit [Fintype G] in
/-- **The count a wrong plurality needs.** Suppose `A` leads the count on the axes outside `J0`. If
another group `B` has more rejecting axes than `A`, then `B`'s rejections inside `J0` exceed `A`'s
rejections there by more than `A`'s surplus outside `J0`. So every extra treated axis on which `A`
rejects must be matched by one more false rejection of `B`. -/
theorem null_axis_count_of_lt {e : ExcessGrid G I J} {R : Finset (G × J)}
    (hR : IsUpperCut e R) {A B : G} (hBA : B ≠ A) {J0 : Finset J}
    (hlead : CountLeadsOn e A J0ᶜ) (hlt : #(axesOf R A) < #(axesOf R B)) :
    #(axesOf R A ∩ J0) + (#(axesOf R A ∩ J0ᶜ) - #(axesOf R B ∩ J0ᶜ)) < #(axesOf R B ∩ J0) := by
  have hle := card_axesOf_inter_le hR hlead hBA
  have split : ∀ d, #(axesOf R d) = #(axesOf R d ∩ J0) + #(axesOf R d ∩ J0ᶜ) := by
    intro d
    rw [← card_inter_add_card_sdiff (axesOf R d) J0, sdiff_eq_inter_compl]
  rw [split A, split B] at hlt
  omega

omit [Fintype G] in
/-- **The count a wrong name needs.** `null_axis_count_of_lt` for a group `B` that the pipeline
names. -/
theorem null_axis_count_of_names {e : ExcessGrid G I J} {R : Finset (G × J)}
    (hR : IsUpperCut e R) {A B : G} (hBA : B ≠ A) {J0 : Finset J}
    (hlead : CountLeadsOn e A J0ᶜ) (hB : Names R e B) :
    #(axesOf R A ∩ J0) + (#(axesOf R A ∩ J0ᶜ) - #(axesOf R B ∩ J0ᶜ)) < #(axesOf R B ∩ J0) :=
  null_axis_count_of_lt hR hBA hlead (hB.plurality A hBA.symm)

omit [Fintype G] in
/-- If `A` leads the count outside `J0` and another group has more rejecting axes than `A`, that
group rejects on some axis of `J0`. -/
theorem exists_null_axis_of_lt {e : ExcessGrid G I J} {R : Finset (G × J)}
    (hR : IsUpperCut e R) {A B : G} (hBA : B ≠ A) {J0 : Finset J}
    (hlead : CountLeadsOn e A J0ᶜ) (hlt : #(axesOf R A) < #(axesOf R B)) :
    ∃ j ∈ J0, (B, j) ∈ R := by
  have hpos : 0 < #(axesOf R B ∩ J0) :=
    (Nat.zero_le _).trans_lt (null_axis_count_of_lt hR hBA hlead hlt)
  obtain ⟨j, hj⟩ := card_pos.1 hpos
  rw [mem_inter, mem_axesOf] at hj
  exact ⟨j, hj.2, hj.1⟩

omit [Fintype G] in
/-- `exists_null_axis_of_lt` for a group `B` that the pipeline names. -/
theorem exists_null_axis_of_names {e : ExcessGrid G I J} {R : Finset (G × J)}
    (hR : IsUpperCut e R) {A B : G} (hBA : B ≠ A) {J0 : Finset J}
    (hlead : CountLeadsOn e A J0ᶜ) (hB : Names R e B) : ∃ j ∈ J0, (B, j) ∈ R :=
  exists_null_axis_of_lt hR hBA hlead (hB.plurality A hBA.symm)

/-! ### The pairs on a set of axes -/

/-- The pairs `(c, j)` whose axis `j` lies in `J0`, for every group `c`. -/
def axisPairs (G : Type*) [Fintype G] (J0 : Finset J) : Finset (G × J) :=
  univ.filter fun h => h.2 ∈ J0

omit [DecidableEq G] in
/-- A pair is in `axisPairs G J0` exactly when its axis is in `J0`. -/
@[simp] theorem mem_axisPairs {J0 : Finset J} {h : G × J} : h ∈ axisPairs G J0 ↔ h.2 ∈ J0 := by
  simp [axisPairs]

/-! ### Splitting a wrong name between the null axes and the others -/

/-- Group `A` is **overtaken** on the axes `J1`: some other group has more rejecting axes in `J1`
than `A` has. -/
def Overtaken (R : Finset (G × J)) (A : G) (J1 : Finset J) : Prop :=
  ∃ B, B ≠ A ∧ #(axesOf R A ∩ J1) < #(axesOf R B ∩ J1)

omit [Fintype J] [Fintype G] in
/-- If `A` leads the count on `J1`, no rejection set cut from above overtakes `A` there. -/
theorem not_overtaken_of_countLeadsOn {e : ExcessGrid G I J} {R : Finset (G × J)}
    (hR : IsUpperCut e R) {A : G} {J1 : Finset J} (hlead : CountLeadsOn e A J1) :
    ¬ Overtaken R A J1 := fun ⟨_, hBA, hB⟩ =>
  absurd hB (not_lt.2 (card_axesOf_inter_le hR hlead hBA))

/-- If a group rejects on more axes than there are outside `J0`, one of its rejections is on `J0`.
-/
theorem exists_axisPairs_mem_of_card {R : Finset (G × J)} {c : G} {J0 : Finset J}
    (many : #J0ᶜ < #(axesOf R c)) : ∃ h ∈ axisPairs G J0, h ∈ R := by
  obtain ⟨j, hj, hjJ0⟩ := exists_mem_notMem_of_card_lt_card many
  exact ⟨(c, j), mem_axisPairs.2 (by simpa using hjJ0), (mem_axesOf _ _ _).1 hj⟩

/-- **Where a wrong plurality comes from.** For every rejection set, a wrong plurality implies that
some pair on `J0` rejects, or that `A` is overtaken outside `J0`. -/
theorem wrongPlurality_split {R : Finset (G × J)} {A : G} {J0 : Finset J}
    (hw : WrongPlurality A R) : (∃ h ∈ axisPairs G J0, h ∈ R) ∨ Overtaken R A J0ᶜ := by
  obtain ⟨B, hBA, hB⟩ := hw
  by_cases overtaken : #(axesOf R A ∩ J0ᶜ) < #(axesOf R B ∩ J0ᶜ)
  · exact Or.inr ⟨B, hBA, overtaken⟩
  · have split : ∀ d, #(axesOf R d) = #(axesOf R d ∩ J0) + #(axesOf R d ∩ J0ᶜ) := fun d => by
      rw [← card_inter_add_card_sdiff (axesOf R d) J0, sdiff_eq_inter_compl]
    have more := hB A hBA.symm
    rw [split A, split B] at more
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(axesOf R B ∩ J0))
    rw [mem_inter, mem_axesOf] at hj
    exact Or.inl ⟨(B, j), mem_axisPairs.2 hj.2, hj.1⟩

/-- The same split with the condition on the statistics, for a rejection set cut from above. -/
theorem wrongPlurality_imp {e : ExcessGrid G I J} {R : Finset (G × J)} (hR : IsUpperCut e R)
    {A : G} {J0 : Finset J} (hw : WrongPlurality A R) :
    (∃ h ∈ axisPairs G J0, h ∈ R) ∨ ¬ CountLeadsOn e A J0ᶜ :=
  (wrongPlurality_split hw).imp_right fun overtaken hlead =>
    not_overtaken_of_countLeadsOn hR hlead overtaken

/-- `wrongPlurality_imp` for a wrong name. -/
theorem wrongName_imp {e : ExcessGrid G I J} {R : Finset (G × J)} (hR : IsUpperCut e R) {A : G}
    {J0 : Finset J} (hw : WrongName A R e) :
    (∃ h ∈ axisPairs G J0, h ∈ R) ∨ ¬ CountLeadsOn e A J0ᶜ :=
  wrongPlurality_imp hR hw.wrongPlurality

end LeanInterp.DifferentialTreatmentTest
