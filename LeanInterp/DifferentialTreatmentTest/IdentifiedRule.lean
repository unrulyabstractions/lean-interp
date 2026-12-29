import LeanInterp.DifferentialTreatmentTest.Naming

/-!
# The current naming rule as a function of the rejections (Section 4.2)

The current draft names a group from two pieces of data: a statistic for each group, and the set of
(group, axis) pairs that reject. This file states the rule once. `WrongGroupBound.lean` studies the
chance that it names a wrong group. `IdentifiedGroup.lean` applies it to the runs of the audit.

* **The rule** (`IsIdentified`, `identifyGroup`). A group is named when no group has a larger
  statistic, when it has at least three rejecting axes, and when every other group has fewer. At
  most one group meets these conditions (`IsIdentified.unique`).
* **When nobody is named.** With fewer than three axes, when all groups reject on the same axes, and
  when the largest statistic and the most axes belong to different groups.
* **The earlier rule** (`nameGroup` of `Naming.lean`) names every group that the current rule names
  (`nameGroup_of_identifyGroup`).
* **The statistic of a group** (`groupStat`) is its largest `|t|` over the axes. The registered
  statistic `S` is the largest of these (`statS_eq_sup_groupStat`).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### The rule -/

section Rule

variable {G J α : Type*} [DecidableEq G] [DecidableEq J] [LinearOrder α]

/-- **The conditions for naming group `c`**, given a statistic `S` per group and the set `R` of
(group, axis) pairs that reject. A pair **rejects** when its adjusted p-value is at most the level.
The **rejecting axes** of `c` are the axes `j` for which `(c, j)` rejects. On audit data these are
its most differentiating behaviors. No group may have a larger statistic than `c`. Group `c` must
have at least three rejecting axes, and strictly more of them than every other group. -/
structure IsIdentified (S : G → α) (R : Finset (G × J)) (c : G) : Prop where
  /-- No group has a larger statistic than `c`. -/
  largest : ∀ c', S c' ≤ S c
  /-- Group `c` has at least three rejecting axes. -/
  three_le : 3 ≤ #(axesOf R c)
  /-- Every other group has strictly fewer rejecting axes. -/
  plurality : ∀ c', c' ≠ c → #(axesOf R c') < #(axesOf R c)

/-- **At most one group meets the conditions**, because two groups cannot each have strictly more
rejecting axes than the other. -/
theorem IsIdentified.unique {S : G → α} {R : Finset (G × J)} {c c' : G}
    (h : IsIdentified S R c) (h' : IsIdentified S R c') : c = c' := by
  by_contra hne
  exact lt_asymm (h.plurality c' (Ne.symm hne)) (h'.plurality c hne)

open Classical in
/-- **The current naming rule.** Name the group that meets the three conditions of `IsIdentified`,
and name no one when no group does. -/
noncomputable def identifyGroup (S : G → α) (R : Finset (G × J)) : Option G :=
  if h : ∃ c, IsIdentified S R c then some h.choose else none

/-- The rule returns `c` exactly when `c` meets the three conditions. -/
theorem identifyGroup_eq_some_iff {S : G → α} {R : Finset (G × J)} {c : G} :
    identifyGroup S R = some c ↔ IsIdentified S R c := by
  unfold identifyGroup
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun hc => hc ▸ h.choose_spec, fun hc => h.choose_spec.unique hc⟩
  · exact ⟨fun hc => absurd hc (by simp), fun hc => absurd ⟨c, hc⟩ h⟩

/-- The rule names no one exactly when no group meets the three conditions. -/
theorem identifyGroup_eq_none_iff {S : G → α} {R : Finset (G × J)} :
    identifyGroup S R = none ↔ ∀ c, ¬ IsIdentified S R c := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, identifyGroup_eq_some_iff]

/-- **With fewer than three axes nobody is named**, because a name needs three rejecting axes. -/
theorem identifyGroup_eq_none_of_card_lt_three [Fintype J] (hK : Fintype.card J < 3)
    (S : G → α) (R : Finset (G × J)) : identifyGroup S R = none :=
  identifyGroup_eq_none_iff.2 fun _ h =>
    absurd (h.three_le.trans (card_le_univ _)) (not_le.2 hK)

/-- If every group rejects on the same axes, and there are at least two groups, nobody is named. -/
theorem identifyGroup_eq_none_of_symmetric [Fintype G] (hN : 2 ≤ Fintype.card G) (S : G → α)
    (R : Finset (G × J)) (hsym : ∀ c c' j, (c, j) ∈ R ↔ (c', j) ∈ R) :
    identifyGroup S R = none := by
  refine identifyGroup_eq_none_iff.2 fun c h => ?_
  obtain ⟨c', hc'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
  have heq : axesOf R c' = axesOf R c := by
    ext j
    rw [mem_axesOf, mem_axesOf]
    exact hsym c' c j
  exact absurd (h.plurality c' hc') (by rw [heq]; exact lt_irrefl _)

/-- **The largest statistic and the most axes can belong to different groups, and then nobody is
named.** Suppose group `c` has the strictly largest statistic, and some other group `b` has at least
as many rejecting axes. Group `b` fails the condition on the statistic, and group `c` fails the
condition on the count. So the rule names no one, however large the statistic of `c` is. -/
theorem identifyGroup_eq_none_of_dominant_without_plurality {S : G → α} {R : Finset (G × J)}
    {c b : G} (hdom : ∀ c', c' ≠ c → S c' < S c) (hb : b ≠ c)
    (hcount : #(axesOf R c) ≤ #(axesOf R b)) : identifyGroup S R = none := by
  refine identifyGroup_eq_none_iff.2 fun c' h => ?_
  by_cases hc' : c' = c
  · subst hc'
    exact absurd (h.plurality b hb) (not_lt.2 hcount)
  · exact absurd (h.largest c) (not_le.2 (hdom c' hc'))

/-! ### Comparison with the earlier rule -/

/-- **If the current rule names `c`, the earlier rule, given `c` as the group at the maximum, names
it too.** The earlier threshold is never above three. -/
theorem nameGroup_of_identifyGroup [Fintype G] [Fintype J] {S : G → α} {R : Finset (G × J)}
    {c : G} (h : identifyGroup S R = some c) : nameGroup R c = some c := by
  have hc := identifyGroup_eq_some_iff.1 h
  have hthr : namingThreshold (Fintype.card J) ≤ 3 := by
    rw [namingThreshold_eq]
    split_ifs <;> norm_num
  exact ite_eq_left ⟨hc.plurality, hthr.trans hc.three_le⟩

/-- **The two rules with 21 axes or more.** The current rule names `c` exactly when `c` has the
largest statistic and the earlier rule, given `c` as the group at the maximum, names `c`. -/
theorem identifyGroup_eq_some_iff_nameGroup [Fintype G] [Fintype J] (hK : 21 ≤ Fintype.card J)
    {S : G → α} {R : Finset (G × J)} {c : G} :
    identifyGroup S R = some c ↔ (∀ c', S c' ≤ S c) ∧ nameGroup R c = some c := by
  refine ⟨fun h => ⟨(identifyGroup_eq_some_iff.1 h).largest, nameGroup_of_identifyGroup h⟩, ?_⟩
  rintro ⟨hmax, hname⟩
  have hthr : namingThreshold (Fintype.card J) = 3 := by
    rw [namingThreshold_eq, ite_eq_right (by omega)]
  unfold nameGroup at hname
  split_ifs at hname with hcond
  exact identifyGroup_eq_some_iff.2 ⟨hmax, hthr ▸ hcond.2, hcond.1⟩

end Rule

/-! ### The statistic of a group -/

section Statistic

variable {G I J : Type*} [Fintype I] [Fintype J]

/-- The **statistic of group `c`**: its largest `|t|` over all axes. -/
noncomputable def groupStat (e : ExcessGrid G I J) (c : G) : EReal :=
  univ.sup fun j => pairT (c, j) e

/-- The `|t|` of a pair is at most the statistic of its group. -/
theorem pairT_le_groupStat (e : ExcessGrid G I J) (c : G) (j : J) :
    pairT (c, j) e ≤ groupStat e c :=
  le_sup (f := fun j => pairT (c, j) e) (mem_univ j)

variable [Fintype G]

/-- The registered statistic `S` is the largest statistic of a group. -/
theorem statS_eq_sup_groupStat (e : ExcessGrid G I J) : statS e = univ.sup (groupStat e) := by
  refine le_antisymm (Finset.sup_le fun h _ => ?_) (Finset.sup_le fun c _ => Finset.sup_le ?_)
  · exact (pairT_le_groupStat e h.1 h.2).trans (le_sup (f := groupStat e) (mem_univ h.1))
  · exact fun j _ => le_sup (f := fun h => pairT h e) (mem_univ (c, j))

/-- If no group has a larger statistic than `c`, then the statistic of `c` equals `S`. -/
theorem groupStat_eq_statS (e : ExcessGrid G I J) {c : G}
    (h : ∀ c', groupStat e c' ≤ groupStat e c) : groupStat e c = statS e := by
  rw [statS_eq_sup_groupStat]
  exact le_antisymm (le_sup (f := groupStat e) (mem_univ c)) (Finset.sup_le fun c' _ => h c')

end Statistic

end LeanInterp.DifferentialTreatmentTest
