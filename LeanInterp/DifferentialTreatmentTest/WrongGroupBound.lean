import LeanInterp.DifferentialTreatmentTest.WrongGroup

/-!
# The chance that the audit names the wrong group (Section 4.2, our addition)

Fix a group `A`. We read `A` as the only group that the tuning treats differently, and the theorems
do not assume this. The **error** is that the pipeline names some other group (`WrongName`). This
file splits the chance of the error into two terms. An **axis** is one yes/no question.

**The decomposition** (`wrongName_exact_le_overtaken`, `wrongName_mc_le_overtaken`). Let `J0` be a
set of **null axes**: shuffling the labels of all groups within instructions does not change the law
of the excesses there. This implies `NullBlockInvariant` (`nullBlockInvariant_axisPairs`), which the
theorems assume. The chance of a wrong name is at most

* the level `a`, which covers false rejections on the null axes, plus
* the chance that `A` is **overtaken** on the other axes: some other group has more rejecting axes
  there than `A` has.

**What this does not give.** The second term has **no bound**, and an auditor **cannot check it**.
It names the treated group `A` and the set `J0`, and the auditor knows neither. So the
decomposition is not a guarantee for a real audit. The term cannot be dropped:
`WrongGroupCounterexample.lean` has data where the chance of a wrong name exceeds the level. Also,
`J0` may be small. The invariance on `J0` moves the treated group too, so a treatment that changes
whole replies leaves few null axes.

**A larger second term.** Group `A` **leads the count** outside `J0` when, at every cutoff, no other
group has more axes there with a statistic above the cutoff (`CountLeadsOn`). The bounds
`wrongName_exact_le` and `wrongName_mc_le` have the chance that `A` fails to lead the count as the
second term. This term is at least as large. When the condition always holds, the chance of a wrong
name is at most `a` (`wrongName_exact_le_level`, `wrongName_mc_le_level`). `WrongGroupLeak.lean`
says when it holds on fixed data.

**What an auditor can check.** `WrongGroupLeaveOneOut.lean` and `WrongGroupSeparated.lean` give two
checks on the data. Each bounds the chance of a wrong name under its own hypothesis, when the check
is part of the rule.

**Strong control** bounds the chance of any false rejection, whichever nulls are true. It is due to
Westfall and Young (1993) and Romano and Wolf (2005). The step from strong control to the naming
rule is our addition.

## Main declarations

* `nullBlockInvariant_axisPairs`: null axes satisfy the hypothesis of strong control.
* `mcEventProb`, `mcWrongNameProb`: chances over the random shuffles, on fixed data.
* `wrongPlurality_exact_le_overtaken`, `wrongPlurality_mc_le_overtaken`: the two terms for any rule
  that asks for a strict plurality of rejecting axes.
* `wrongName_exact_le_overtaken`, `wrongName_mc_le_overtaken`: the two terms for the current rule.
* `wrongName_exact_le`, `wrongName_mc_le`: the same with the larger second term.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J] [DecidableEq J]

/-- If the law of the excesses on the axes `J0` is invariant under relabelling, the pairs on `J0`
satisfy the hypothesis of strong control. No condition is placed on the other axes. The shuffles
move all groups, the treated one included. So an axis belongs in `J0` only if the treatment does not
change the behavior of `A` on it. -/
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

variable [DecidableEq I] {Ω : Type*} [Fintype Ω]

open Classical in
/-- **The chance of a wrong plurality, exact test.** Let the pairs on `J0` satisfy
`NullBlockInvariant`, the hypothesis of strong control. Then the chance that some group other than
`A` has more rejecting axes than every other group is at most the level `a` plus the chance that `A`
is **overtaken** outside `J0`. This covers every naming rule that asks for a strict plurality,
whatever its threshold. The second term has no bound here, and an auditor cannot check it. -/
theorem wrongPlurality_exact_le_overtaken (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => WrongPlurality A (rejectSetExact (excess (data ω)) a)) ≤
      a + P.probOf (fun ω => Overtaken (rejectSetExact (excess (data ω)) a) A J0ᶜ) := by
  refine (P.probOf_le_add fun ω hw => ?_).trans (add_le_add_left
    (strongFWER_exact P (fun ω => excess (data ω)) pairT (axisPairs G J0) hpiv ha) _)
  refine (wrongPlurality_split hw).imp_left ?_
  rintro ⟨h, hh, hrej⟩
  exact ⟨h, hh, (mem_filter.1 hrej).2⟩

open Classical in
/-- **The chance of a wrong name in terms of overtaking, exact test.** The chance that the pipeline
names a group other than `A` is at most the level `a` plus the chance that `A` is overtaken outside
`J0`. The pairs on `J0` must satisfy `NullBlockInvariant`. The second term has no bound here, and an
auditor cannot check it. -/
theorem wrongName_exact_le_overtaken (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => WrongName A (rejectSetExact (excess (data ω)) a) (excess (data ω))) ≤
      a + P.probOf (fun ω => Overtaken (rejectSetExact (excess (data ω)) a) A J0ᶜ) :=
  (P.probOf_mono fun _ hw => hw.wrongPlurality).trans
    (wrongPlurality_exact_le_overtaken P data A J0 hpiv ha)

open Classical in
/-- **The same bound with a condition on the statistics.** If `A` is overtaken, `A` does not lead
the count (`CountLeadsOn`). So the second term is at most the chance that `A` fails to lead the
count outside `J0`. This term can be much larger, because it looks at every cutoff. -/
theorem wrongPlurality_exact_le (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => WrongPlurality A (rejectSetExact (excess (data ω)) a)) ≤
      a + P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) := by
  refine (wrongPlurality_exact_le_overtaken P data A J0 hpiv ha).trans ?_
  have fails : P.probOf (fun ω => Overtaken (rejectSetExact (excess (data ω)) a) A J0ᶜ) ≤
      P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) :=
    P.probOf_mono fun _ overtaken hlead =>
      not_overtaken_of_countLeadsOn (isUpperCut_rejectSetExact _ a) hlead overtaken
  linarith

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
/-- **At most the level, exact test.** Let the pairs on `J0` satisfy `NullBlockInvariant`. If `A`
leads the count outside `J0` in every outcome, the chance of naming a wrong group is at most `a`. -/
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
on `J0` rejects plus the chance that `A` is overtaken outside `J0`. -/
theorem mcWrongPluralityProb_le_overtaken (A : G) (e : ExcessGrid G I J) (J0 : Finset J) (R : ℕ)
    (a : ℝ) :
    mcEventProb (WrongPlurality A) e R a ≤
      mcFamilyRejectProb (Relabel G I) pairT (axisPairs G J0) e R a +
        mcEventProb (fun S => Overtaken S A J0ᶜ) e R a := by
  unfold mcEventProb mcFamilyRejectProb
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun g _ => ?_) (by positivity)
  by_cases hw : WrongPlurality A (rejectSetMc e g a)
  · rcases wrongPlurality_split (J0 := J0) hw with ⟨h, hh, hrej⟩ | overtaken
    · have hfam : ∃ h ∈ axisPairs G J0, adjMcP pairT h e g ≤ a := ⟨h, hh, (mem_filter.1 hrej).2⟩
      simp only [hw, hfam, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hw, overtaken, ↓reduceIte]
      split_ifs <;> norm_num
  · simp only [hw, ↓reduceIte]
    split_ifs <;> norm_num

open Classical in
/-- On fixed data, the chance that `A` is overtaken is zero when `A` leads the count, and at most
one otherwise. -/
theorem mcEventProb_overtaken_le (A : G) (e : ExcessGrid G I J) (J1 : Finset J) (R : ℕ) (a : ℝ) :
    mcEventProb (fun S => Overtaken S A J1) e R a ≤ if ¬ CountLeadsOn e A J1 then 1 else 0 := by
  unfold mcEventProb
  by_cases hlead : CountLeadsOn e A J1
  · have never : ∀ g : Fin R → Relabel G I, ¬ Overtaken (rejectSetMc e g a) A J1 := fun g =>
      not_overtaken_of_countLeadsOn (isUpperCut_rejectSetMc e g a) hlead
    simp [never, hlead]
  · have shuffles : (0 : ℝ) < Fintype.card (Relabel G I) ^ R := by
      have : 0 < Fintype.card (Relabel G I) := Fintype.card_pos
      positivity
    simp only [hlead, not_false_eq_true, ↓reduceIte]
    rw [div_le_one shuffles]
    calc _ ≤ ∑ _g : Fin R → Relabel G I, (1 : ℝ) :=
          sum_le_sum fun g _ => by split_ifs <;> norm_num
      _ = _ := by simp

open Classical in
/-- On fixed data, the Monte Carlo chance of a wrong plurality is at most the chance that some pair
on `J0` rejects, plus one if `A` does not lead the count outside `J0`. -/
theorem mcWrongPluralityProb_le (A : G) (e : ExcessGrid G I J) (J0 : Finset J) (R : ℕ) (a : ℝ) :
    mcEventProb (WrongPlurality A) e R a ≤
      mcFamilyRejectProb (Relabel G I) pairT (axisPairs G J0) e R a +
        if ¬ CountLeadsOn e A J0ᶜ then 1 else 0 :=
  (mcWrongPluralityProb_le_overtaken A e J0 R a).trans
    (add_le_add_right (mcEventProb_overtaken_le A e J0ᶜ R a) _)

open Classical in
/-- `mcWrongPluralityProb_le` for a wrong name. -/
theorem mcWrongNameProb_le (A : G) (e : ExcessGrid G I J) (J0 : Finset J) (R : ℕ) (a : ℝ) :
    mcWrongNameProb A e R a ≤ mcFamilyRejectProb (Relabel G I) pairT (axisPairs G J0) e R a +
      if ¬ CountLeadsOn e A J0ᶜ then 1 else 0 :=
  (mcEventProb_mono (fun _ hw => hw.wrongPlurality) e R a).trans
    (mcWrongPluralityProb_le A e J0 R a)

open Classical in
/-- **The chance of a wrong plurality, as the pipeline runs it.** The Monte Carlo version of
`wrongPlurality_exact_le_overtaken`. Both terms are chances over the data and the shuffles. -/
theorem wrongPlurality_mc_le_overtaken (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcEventProb (WrongPlurality A) (excess (data ω)) R a) ≤
      a + P.expect fun ω => mcEventProb (fun S => Overtaken S A J0ᶜ) (excess (data ω)) R a := by
  refine (P.expect_mono fun ω =>
    mcWrongPluralityProb_le_overtaken A (excess (data ω)) J0 R a).trans ?_
  rw [P.expect_add]
  exact add_le_add_left
    (strongFWER_mc P (fun ω => excess (data ω)) pairT (axisPairs G J0) hpiv R ha) _

open Classical in
/-- **The chance of a wrong name in terms of overtaking, as the pipeline runs it.** The chance
that the Monte Carlo pipeline names a group other than `A` is at most the level `a` plus the chance
that `A` is overtaken outside `J0`. The pairs on `J0` must satisfy `NullBlockInvariant`. -/
theorem wrongName_mc_le_overtaken (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcWrongNameProb A (excess (data ω)) R a) ≤
      a + P.expect fun ω => mcEventProb (fun S => Overtaken S A J0ᶜ) (excess (data ω)) R a :=
  (P.expect_mono fun _ => mcEventProb_mono (fun _ hw => hw.wrongPlurality) _ R a).trans
    (wrongPlurality_mc_le_overtaken P data A J0 hpiv R ha)

open Classical in
/-- **The larger second term, Monte Carlo test.** For every naming rule that asks for a strict
plurality, the chance of a wrong plurality is at most `a` plus the chance that `A` fails to lead the
count outside `J0`. -/
theorem wrongPlurality_mc_le (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G) (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcEventProb (WrongPlurality A) (excess (data ω)) R a) ≤
      a + P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) := by
  refine (wrongPlurality_mc_le_overtaken P data A J0 hpiv R ha).trans ?_
  have fails : P.expect (fun ω => mcEventProb (fun S => Overtaken S A J0ᶜ) (excess (data ω)) R a) ≤
      P.probOf (fun ω => ¬ CountLeadsOn (excess (data ω)) A J0ᶜ) :=
    P.expect_mono fun ω => mcEventProb_overtaken_le A (excess (data ω)) J0ᶜ R a
  linarith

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

/-- **At most the level, as the pipeline runs it.** Let the pairs on `J0` satisfy
`NullBlockInvariant`. If `A` leads the count outside `J0` in every outcome, the Monte Carlo pipeline
names a wrong group with chance at most `a`. -/
theorem wrongName_mc_le_level (P : FinDist Ω) (data : Ω → RateGrid G I J) (A : G)
    (J0 : Finset J)
    (hpiv : NullBlockInvariant (Γ := Relabel G I) P (fun ω => excess (data ω)) pairT
      (axisPairs G J0))
    (hlead : ∀ ω, CountLeadsOn (excess (data ω)) A J0ᶜ) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcWrongNameProb A (excess (data ω)) R a) ≤ a := by
  refine (wrongName_mc_le P data A J0 hpiv R ha).trans_eq ?_
  simp [hlead, FinDist.probOf, FinDist.expect_const]

end LeanInterp.DifferentialTreatmentTest
