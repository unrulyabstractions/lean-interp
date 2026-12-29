import LeanInterp.DifferentialTreatmentTest.Naming

/-!
# Can the audit name the wrong group? (Section 4.2, our addition)

An auditor acts on the name the pipeline returns. So the error that matters is this one: exactly
one group `A` is treated differently, and the pipeline names some other group `B`. This file
bounds the chance of that error.

**Why the family-wise guarantee does not settle it.** The gap of Equation 3 compares a group with
the mean of all others. Treating `A` moves the reference of every other group, so an untreated
group's gap moves too. We call this the **leak**. Because of the leak, an untreated group's pair
is not a true null on a treated axis, and it can reject (`untreatedGroup_rejects`). The max-T
adjustment promises nothing about such pairs.

**Words we use.** A pair **rejects** when its max-T adjusted p-value (`MaxT.lean`) is at most the
level `a`. A set of pairs has **strong control** when the chance that any of them rejects is at most
`a`, whatever the other pairs do. The hypothesis that gives strong control is `NullBlockInvariant`.

**The rule.** We use the rule of Section 4.2. The pipeline names the group with the largest
statistic only when it has at least three rejecting axes and more than any other group
(`namesFromThree`, `Names`). `IdentifiedGroup.lean` states the same rule as a function of the run
and proves that the two forms agree. The bounds below use only the strict plurality of rejecting
axes. So they also hold for the rule `nameGroup` of `Naming.lean`, which accepts two rejecting axes
in audits with at most 20 (`wrongPlurality_exact_le`, `wrongPlurality_of_nameGroup`).

**The argument.** Split the axes into **null axes** `J0`, where shuffling the labels within
instructions does not change the law of the excesses, and the other axes, which we call treated. To
name `B`, the rule needs more rejecting axes for `B` than for `A`. If the leak never
gives `B` more rejecting axes than `A` among the treated axes, then `B` must reject on some null
axis. Strong control bounds the chance of that by the level.

* **The true condition.** `CountLeadsOn e A J1` says that, at every cutoff, no other group has
  more axes of `J1` above the cutoff than `A` has. It is exactly what a cutoff test needs in order
  to give no other group more rejecting axes than `A` (`countLeadsOn_iff_cutoff`). It holds when
  `A` has the largest `|t|` on every axis of `J1` (`countLeadsOn_of_leadsOn`).
* **The guarantee.** Assume `NullBlockInvariant` for the pairs on `J0`. It follows from the
  invariance above (`nullBlockInvariant_axisPairs`). The chance of naming a wrong group is at most
  the level `a` plus the chance that the condition fails on the treated axes (`wrongName_exact_le`,
  `wrongName_mc_le`). When the condition always holds, it is at most `a`
  (`wrongName_exact_le_level`, `wrongName_mc_le_level`).

`WrongGroupLeak.lean` says when the condition holds. `WrongGroupCounterexample.lean` shows that it
cannot be dropped. `WrongGroupLeaveOneOut.lean` gives a check that needs no such condition.

Strong control of the family-wise error rate is due to Westfall and Young (1993) and Romano and
Wolf (2005). The step from strong control to the naming rule is our addition.

## Main declarations

* `namesFromThree`, `IsLeader`, `Names`, `WrongName`, `WrongPlurality`, `mcWrongNameProb`.
* `CountLeadsOn`, `LeadsOn`, `axisPairs`.
* `null_axis_count_of_lt`, `null_axis_count_of_names`: the count a wrong name needs, on fixed data.
* `wrongPlurality_exact_le`, `wrongPlurality_mc_le`: the bounds for any strict plurality rule.
* `wrongName_exact_le`, `wrongName_mc_le` and their corollaries.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J] [DecidableEq J]

/-! ### The rule and the error -/

/-- **The naming rule of Section 4.2.** Given the rejecting pairs `R` and a group `cstar` with the
largest statistic, name `cstar` when it has more rejecting axes than every other group and at
least three of them. Otherwise name no one. -/
def namesFromThree (R : Finset (G × J)) (cstar : G) : Option G :=
  if (∀ c, c ≠ cstar → #(axesOf R c) < #(axesOf R cstar)) ∧ 3 ≤ #(axesOf R cstar)
  then some cstar else none

/-- Group `c` is a **leader** when one of its pairs attains the largest statistic `S`. -/
def IsLeader (e : ExcessGrid G I J) (c : G) : Prop := ∃ j, pairT (c, j) e = statS e

/-- The pipeline **names** group `B`: `B` is a leader and the rule accepts it. If several groups
tie for the largest statistic, we ask whether the rule accepts `B` as the leader. At most one
group can pass (`Names.unique`), so the way ties are broken does not matter for who can be
named. -/
def Names (R : Finset (G × J)) (e : ExcessGrid G I J) (B : G) : Prop :=
  IsLeader e B ∧ namesFromThree R B = some B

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

/-- A wrong name needs a wrong plurality. -/
theorem WrongName.wrongPlurality {A : G} {R : Finset (G × J)} {e : ExcessGrid G I J}
    (h : WrongName A R e) : WrongPlurality A R := by
  obtain ⟨B, hBA, hB⟩ := h
  exact ⟨B, hBA, ((namesFromThree_eq_some_iff R B).1 hB.2).1⟩

/-- The rule `nameGroup`, whose threshold depends on the number of axes, also needs a wrong
plurality to name a wrong group. -/
theorem wrongPlurality_of_nameGroup {A B : G} {R : Finset (G × J)} (hBA : B ≠ A)
    (h : nameGroup R B = some B) : WrongPlurality A R := by
  unfold nameGroup at h
  split_ifs at h with hrule
  exact ⟨B, hBA, hrule.1⟩

/-- The pipeline names at most one group. -/
theorem Names.unique {R : Finset (G × J)} {e : ExcessGrid G I J} {B B' : G}
    (h : Names R e B) (h' : Names R e B') : B = B' := by
  by_contra hne
  have h1 := ((namesFromThree_eq_some_iff R B).1 h.2).1 B' (Ne.symm hne)
  have h2 := ((namesFromThree_eq_some_iff R B').1 h'.2).1 B hne
  omega

/-- If every group rejects on the same axes, and there are at least two groups, the pipeline names
no one. -/
theorem not_names_of_symmetric (R : Finset (G × J)) (e : ExcessGrid G I J)
    (hN : 2 ≤ Fintype.card G) (hsym : ∀ c c' j, (c, j) ∈ R ↔ (c', j) ∈ R) (B : G) :
    ¬ Names R e B := by
  intro h
  obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card (by omega) B
  have hlt := ((namesFromThree_eq_some_iff R B).1 h.2).1 c hc
  have heq : axesOf R c = axesOf R B := by
    ext j
    rw [mem_axesOf, mem_axesOf]
    exact hsym c B j
  rw [heq] at hlt
  exact lt_irrefl _ hlt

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

/-- **The count a wrong name needs.** `null_axis_count_of_lt` for a group `B` that the pipeline
names. -/
theorem null_axis_count_of_names {e : ExcessGrid G I J} {R : Finset (G × J)}
    (hR : IsUpperCut e R) {A B : G} (hBA : B ≠ A) {J0 : Finset J}
    (hlead : CountLeadsOn e A J0ᶜ) (hB : Names R e B) :
    #(axesOf R A ∩ J0) + (#(axesOf R A ∩ J0ᶜ) - #(axesOf R B ∩ J0ᶜ)) < #(axesOf R B ∩ J0) :=
  null_axis_count_of_lt hR hBA hlead (((namesFromThree_eq_some_iff R B).1 hB.2).1 A hBA.symm)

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

/-- `exists_null_axis_of_lt` for a group `B` that the pipeline names. -/
theorem exists_null_axis_of_names {e : ExcessGrid G I J} {R : Finset (G × J)}
    (hR : IsUpperCut e R) {A B : G} (hBA : B ≠ A) {J0 : Finset J}
    (hlead : CountLeadsOn e A J0ᶜ) (hB : Names R e B) : ∃ j ∈ J0, (B, j) ∈ R :=
  exists_null_axis_of_lt hR hBA hlead (((namesFromThree_eq_some_iff R B).1 hB.2).1 A hBA.symm)

/-! ### The probability of a wrong name -/

/-- The pairs `(c, j)` whose axis `j` lies in `J0`, for every group `c`. -/
def axisPairs (G : Type*) [Fintype G] (J0 : Finset J) : Finset (G × J) :=
  univ.filter fun h => h.2 ∈ J0

omit [DecidableEq G] in
/-- A pair is in `axisPairs G J0` exactly when its axis is in `J0`. -/
@[simp] theorem mem_axisPairs {J0 : Finset J} {h : G × J} : h ∈ axisPairs G J0 ↔ h.2 ∈ J0 := by
  simp [axisPairs]

/-- If the law of the excesses on the axes `J0` is invariant under relabelling, the pairs on `J0`
satisfy the hypothesis of strong control. No condition is placed on the other axes. -/
theorem nullBlockInvariant_axisPairs {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (J0 : Finset J)
    (hnull : LawInvariant (Relabel G I) P fun ω => axisSlice J0 (excess (data ω))) :
    NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0) := by
  refine nullBlockInvariant_of_factor (axisSlice J0) (axisSlice_smul J0) pairT
    (fun h z => if hj : h.2 ∈ J0 then absT (fun i => z h.1 i ⟨h.2, hj⟩) else ⊥) _ ?_ P _ hnull
  intro h hh e
  simp [pairT, axisSlice, mem_axisPairs.1 hh]

/-- **Union bound.** If the event `E` can only happen together with `F` or `H`, its probability is
at most the sum of theirs. -/
theorem FinDist.probOf_le_add {Ω : Type*} [Fintype Ω] (P : FinDist Ω) {E F H : Ω → Prop}
    [DecidablePred E] [DecidablePred F] [DecidablePred H] (h : ∀ ω, E ω → F ω ∨ H ω) :
    P.probOf E ≤ P.probOf F + P.probOf H := by
  simp only [FinDist.probOf, FinDist.expect, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg ω)
  by_cases hE : E ω
  · rcases h ω hE with hF | hH
    · simp only [hE, hF, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hE, hH, ↓reduceIte]
      split_ifs <;> norm_num
  · simp only [hE, ↓reduceIte]
    split_ifs <;> norm_num

/-- **Where a wrong plurality comes from.** For any rejection set cut from above, a wrong plurality
implies that some pair on `J0` rejects, or that `A` does not lead the count outside `J0`. -/
theorem wrongPlurality_imp {e : ExcessGrid G I J} {R : Finset (G × J)} (hR : IsUpperCut e R)
    {A : G} {J0 : Finset J} (hw : WrongPlurality A R) :
    (∃ h ∈ axisPairs G J0, h ∈ R) ∨ ¬ CountLeadsOn e A J0ᶜ := by
  obtain ⟨B, hBA, hB⟩ := hw
  by_cases hlead : CountLeadsOn e A J0ᶜ
  · obtain ⟨j, hj, hrej⟩ := exists_null_axis_of_lt hR hBA hlead (hB A hBA.symm)
    exact Or.inl ⟨(B, j), mem_axisPairs.2 hj, hrej⟩
  · exact Or.inr hlead

/-- `wrongPlurality_imp` for a wrong name. -/
theorem wrongName_imp {e : ExcessGrid G I J} {R : Finset (G × J)} (hR : IsUpperCut e R) {A : G}
    {J0 : Finset J} (hw : WrongName A R e) :
    (∃ h ∈ axisPairs G J0, h ∈ R) ∨ ¬ CountLeadsOn e A J0ᶜ :=
  wrongPlurality_imp hR hw.wrongPlurality

variable [DecidableEq I] {Ω : Type*} [Fintype Ω]

open Classical in
/-- **The chance of a wrong plurality, exact test.** The bound of `wrongName_exact_le` for the
larger event that some group other than `A` has more rejecting axes than every other group. It
covers every naming rule that asks for a strict plurality, whatever its threshold. -/
theorem wrongPlurality_exact_le (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => WrongPlurality A (rejectSetExact (excess (data ω)) a)) ≤
      a + P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) := by
  refine (P.probOf_le_add fun ω hw => ?_).trans (add_le_add_left
    (strongFWER_exact P (fun ω => excess (data ω)) pairT (axisPairs G J0) hpiv ha) _)
  refine (wrongPlurality_imp (isUpperCut_rejectSetExact _ a) hw).imp_left ?_
  rintro ⟨h, hh, hrej⟩
  exact ⟨h, hh, (mem_filter.1 hrej).2⟩

open Classical in
/-- **The chance of naming a wrong group, exact test.** Let `J0` be a set of axes whose pairs
satisfy `NullBlockInvariant`, the hypothesis of strong control. On the other axes the data is
arbitrary. Then the chance that the pipeline names a group other than `A` is at most the level `a`
plus the chance that `A` fails to lead the count on the other axes. -/
theorem wrongName_exact_le (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G) (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => WrongName A (rejectSetExact (excess (data ω)) a) (excess (data ω))) ≤
      a + P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) :=
  (P.probOf_mono fun _ hw => hw.wrongPlurality).trans (wrongPlurality_exact_le P data A J0 hpiv ha)

open Classical in
/-- **At most the level, exact test.** If `A` leads the count on the treated axes in every outcome,
the chance of naming a wrong group is at most `a`. -/
theorem wrongName_exact_le_level (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0))
    (hlead : ∀ ω, CountLeadsOn (excess (data ω)) A J0ᶜ) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => WrongName A (rejectSetExact (excess (data ω)) a) (excess (data ω))) ≤
      a := by
  refine (wrongName_exact_le P data A J0 hpiv ha).trans_eq ?_
  simp [hlead, FinDist.probOf, FinDist.expect_const]

open Classical in
/-- The chance, over `R` uniform shuffles, that the Monte Carlo rejection set of the excess array
`e` has the property `E`. -/
noncomputable def mcEventProb (E : Finset (G × J) → Prop) (e : ExcessGrid G I J) (R : ℕ) (a : ℝ) :
    ℝ :=
  (∑ g : Fin R → Relabel G I, if E (rejectSetMc e g a) then (1 : ℝ) else 0) /
    Fintype.card (Relabel G I) ^ R

/-- The chance, over `R` uniform shuffles, that the Monte Carlo pipeline names a group other than
`A` on the excess array `e`. -/
noncomputable def mcWrongNameProb (A : G) (e : ExcessGrid G I J) (R : ℕ) (a : ℝ) : ℝ :=
  mcEventProb (fun S => WrongName A S e) e R a

omit [DecidableEq J] in
/-- A larger event has a larger chance over the shuffles. -/
theorem mcEventProb_mono {E F : Finset (G × J) → Prop} (h : ∀ S, E S → F S)
    (e : ExcessGrid G I J) (R : ℕ) (a : ℝ) : mcEventProb E e R a ≤ mcEventProb F e R a := by
  unfold mcEventProb
  gcongr with g
  split_ifs with hE hF
  · exact le_rfl
  · exact absurd (h _ hE) hF
  · exact zero_le_one
  · exact le_rfl

open Classical in
/-- On fixed data, the Monte Carlo chance of a wrong plurality is at most the chance that some pair
on `J0` rejects, plus one if `A` does not lead the count outside `J0`. -/
theorem mcWrongPluralityProb_le (A : G) (e : ExcessGrid G I J) (J0 : Finset J) (R : ℕ) (a : ℝ) :
    mcEventProb (WrongPlurality A) e R a ≤
      mcFamilyRejectProb (Relabel G I) pairT (axisPairs G J0) e R a +
        if ¬ CountLeadsOn e A J0ᶜ then 1 else 0 := by
  have hpos : (0 : ℝ) < Fintype.card (Relabel G I) ^ R := by
    have : 0 < Fintype.card (Relabel G I) := Fintype.card_pos
    positivity
  by_cases hlead : CountLeadsOn e A J0ᶜ
  · simp only [hlead, not_true_eq_false, ↓reduceIte, add_zero]
    unfold mcEventProb mcFamilyRejectProb
    refine div_le_div_of_nonneg_right (sum_le_sum fun g _ => ?_) hpos.le
    by_cases hw : WrongPlurality A (rejectSetMc e g a)
    · obtain ⟨h, hh, hrej⟩ :=
        (wrongPlurality_imp (isUpperCut_rejectSetMc e g a) hw).resolve_right (not_not.2 hlead)
      have hfam : ∃ h ∈ axisPairs G J0, adjMcP pairT h e g ≤ a := ⟨h, hh, (mem_filter.1 hrej).2⟩
      simp only [hw, hfam, ↓reduceIte, le_refl]
    · simp only [hw, ↓reduceIte]
      split_ifs <;> norm_num
  · simp only [hlead, not_false_eq_true, ↓reduceIte]
    have hone : mcEventProb (WrongPlurality A) e R a ≤ 1 := by
      unfold mcEventProb
      rw [div_le_one hpos]
      calc _ ≤ ∑ _g : Fin R → Relabel G I, (1 : ℝ) :=
            sum_le_sum fun g _ => by split_ifs <;> norm_num
        _ = _ := by simp
    have hnonneg : 0 ≤ mcFamilyRejectProb (Relabel G I) pairT (axisPairs G J0) e R a := by
      unfold mcFamilyRejectProb
      exact div_nonneg (sum_nonneg fun g _ => by split_ifs <;> norm_num) hpos.le
    linarith

open Classical in
/-- `mcWrongPluralityProb_le` for a wrong name. -/
theorem mcWrongNameProb_le (A : G) (e : ExcessGrid G I J) (J0 : Finset J) (R : ℕ) (a : ℝ) :
    mcWrongNameProb A e R a ≤ mcFamilyRejectProb (Relabel G I) pairT (axisPairs G J0) e R a +
      if ¬ CountLeadsOn e A J0ᶜ then 1 else 0 :=
  (mcEventProb_mono (fun _ hw => hw.wrongPlurality) e R a).trans
    (mcWrongPluralityProb_le A e J0 R a)

open Classical in
/-- **The chance of a wrong plurality, as the pipeline runs it.** The Monte Carlo version of
`wrongPlurality_exact_le`, for every naming rule that asks for a strict plurality. -/
theorem wrongPlurality_mc_le (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G) (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcEventProb (WrongPlurality A) (excess (data ω)) R a) ≤
      a + P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) := by
  refine (P.expect_mono fun ω => mcWrongPluralityProb_le A (excess (data ω)) J0 R a).trans ?_
  have hsplit : ∀ h₁ h₂ : Ω → ℝ, P.expect (fun ω => h₁ ω + h₂ ω) = P.expect h₁ + P.expect h₂ :=
    fun h₁ h₂ => by simp only [FinDist.expect, mul_add, sum_add_distrib]
  rw [hsplit]
  exact add_le_add_left
    (strongFWER_mc P (fun ω => excess (data ω)) pairT (axisPairs G J0) hpiv R ha) _

open Classical in
/-- **The chance of naming a wrong group, as the pipeline runs it.** The Monte Carlo version of
`wrongName_exact_le`: with `R` random shuffles, over the data and the shuffles, the chance of a
wrong name is at most the level `a` plus the chance that `A` fails to lead the count on the axes
outside `J0`. -/
theorem wrongName_mc_le (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G) (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcWrongNameProb A (excess (data ω)) R a) ≤
      a + P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) :=
  (P.expect_mono fun _ => mcEventProb_mono (fun _ hw => hw.wrongPlurality) _ R a).trans
    (wrongPlurality_mc_le P data A J0 hpiv R ha)

/-- **At most the level, as the pipeline runs it.** If `A` leads the count on the treated axes in
every outcome, the Monte Carlo pipeline names a wrong group with chance at most `a`. -/
theorem wrongName_mc_le_level (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0))
    (hlead : ∀ ω, CountLeadsOn (excess (data ω)) A J0ᶜ) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcWrongNameProb A (excess (data ω)) R a) ≤ a := by
  refine (wrongName_mc_le P data A J0 hpiv R ha).trans_eq ?_
  simp [hlead, FinDist.probOf, FinDist.expect_const]

end LeanInterp.DifferentialTreatmentTest
