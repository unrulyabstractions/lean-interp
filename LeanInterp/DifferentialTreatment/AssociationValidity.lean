import LeanInterp.DifferentialTreatment.AssociationShuffle

/-!
# When the shuffle test is valid with an association measure as its statistic

**The audit.** An audit compares a **target** model with a **reference** model on the same prompts.
A prompt combines an **instruction** (the task) with a group, and every reply gets yes or no for
each question. Eq. 2 to 5 and Section 4.2 are those of the CDT draft (see `STATUS.md`). For one
group, one instruction and one question, the gap of Eq. 3 is the group's rate of yes minus the mean
rate of the other groups. The **excess** of Eq. 4 is the target's gap minus the reference's gap.
`d̄` is the mean excess over the instructions.

**The test.** An audit with the association measure `M` takes the largest absolute gap over all
pairs of a group and a question. The gap reads the counts of all instructions together. The
statistic uses either the target's gap alone (`targetStat`) or the target's gap minus the
reference's (`beyondReferenceStat`). The test of Section 4.2 shuffles the group labels within each
instruction. Its p-value is the share of shuffles whose statistic is at least the observed one. A
test is **valid** under a null hypothesis if it rejects at level `α` with probability at most `α`
whenever the hypothesis holds.

**The full null.** It says that the shuffles leave the joint law of the counts of both models
unchanged. Under it the test is valid for every measure, with all shuffles and with random ones
(`targetStat_exact_valid`, `targetStat_mc_valid`, `beyondReference_exact_valid`,
`beyondReference_mc_valid`). These are instances of `exact_valid_of_lawInvariant` and
`mc_valid_of_lawInvariant` in `DifferentialTreatmentTest`, which hold for every statistic of the
data.

**The registered null** is the null hypothesis of the CDT draft. It says only that the shuffles
leave the law of the excess unchanged. The full null implies it (`registeredNull_of_fullNull`). It
can also hold when both models react to the group in the same way. Suppose each model gives the same
number of answers to every group and instruction. Then the registered null is enough for `dp` minus
the reference, because the statistic reads the counts only through the excess
(`beyondReference_dp_valid_of_registeredNull`).

**This follows from how the two are built.** The registered null is a statement about the excess,
and the excess is `dp` minus the reference at each instruction. So `dp` minus the reference is valid
under this null by construction (`beyondReferenceStat_dp_eq`), and the result does not rank the
measures. Each design treats a different class of shared changes as null. The excess treats a common
shift of the rates as null, and `pmi` minus the reference treats a common factor as null.
We prove both directions at the level of the test. Under a common shift the registered null holds,
and the test on each of the other nine measures minus the reference rejects
(`AssociationNull.lean`). Under a common factor the registered null fails, `dp` minus the reference
rejects, and `pmi` minus the reference is zero (`AssociationCommonFactor.lean`).

## Main declarations

* `targetPair`, `targetStat`, `beyondReferencePair`, `beyondReferenceStat`, `largestMeanExcess`.
* `targetStat_exact_valid`, `targetStat_mc_valid`, `beyondReference_exact_valid`,
  `beyondReference_mc_valid`, `beyondReferenceStat_dp_eq`, `beyondReference_dp_exactPValue_eq`,
  `registeredNull_of_fullNull`, `beyondReference_dp_valid_of_registeredNull`,
  `fullNull_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Arr ExcessGrid Relabel FinDist LawInvariant exactPValue mcRejectProb
  maxOver colMean)

variable {G I J : Type*} [Fintype G] [Fintype I] {M : AssocMeasure}

/-! ### The audit statistics and their validity -/

section Audit

/-- The absolute value of the **target's gap** for the pair `h = (group, question)`. -/
noncomputable def targetPair (M : AssocMeasure) (h : G × J) (x : AuditCounts G I J) : EReal :=
  ((|auditGap M (targetCounts x h.2) h.1| : ℝ) : EReal)

/-- The absolute value of the **target's gap minus the reference's gap** for the pair
`h = (group, question)`. -/
noncomputable def beyondReferencePair (M : AssocMeasure) (h : G × J) (x : AuditCounts G I J) :
    EReal :=
  ((|auditGap M (targetCounts x h.2) h.1 - auditGap M (referenceCounts x h.2) h.1| : ℝ) : EReal)

variable [Fintype J]

/-- The audit statistic for the **target alone**: the largest absolute gap over all pairs of a group
and a question. -/
noncomputable def targetStat (M : AssocMeasure) (x : AuditCounts G I J) : EReal :=
  maxOver (targetPair M) univ x

/-- The audit statistic **minus the reference**: the largest absolute difference between the two
models' gaps. -/
noncomputable def beyondReferenceStat (M : AssocMeasure) (x : AuditCounts G I J) : EReal :=
  maxOver (beyondReferencePair M) univ x

/-- The largest `|d̄|` over all pairs of a group and a question. -/
noncomputable def largestMeanExcess (e : ExcessGrid G I J) : EReal :=
  maxOver (fun (h : G × J) (e : ExcessGrid G I J) =>
    ((|colMean fun i => e h.1 i h.2| : ℝ) : EReal)) univ e

variable [DecidableEq G]

/-- Suppose each model gives the same number of answers to every group and instruction. Then the
statistic of demographic parity minus the reference is the largest `|d̄|`. It reads the counts only
through the excess of Eq. 4. -/
theorem beyondReferenceStat_dp_eq [Nonempty I] (two : 2 ≤ Fintype.card G) {qT qR : ℝ}
    (hT : 0 < qT) (hR : 0 < qR) {x : AuditCounts G I J}
    (equalT : ∀ j, EqualAnswers qT (targetCounts x j))
    (equalR : ∀ j, EqualAnswers qR (referenceCounts x j)) :
    beyondReferenceStat dp x = largestMeanExcess (DifferentialTreatmentTest.excess (rateGrid x)) :=
  sup_congr rfl fun h _ => by
    rw [beyondReferencePair, auditGap_dp_sub_eq_colMean_excess two hT hR (equalT h.2) (equalR h.2)]

variable [DecidableEq I] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
  (data : Ω → AuditCounts G I J)

/-- **The shuffle test on the target's gaps is valid for every measure**, when the shuffles leave
the joint law of the counts unchanged. This is the general theorem for randomization tests, which
holds for any statistic. -/
theorem targetStat_exact_valid (M : AssocMeasure)
    (null : LawInvariant (Relabel G I) P data) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) (targetStat M) (data ω) ≤ level) ≤ level :=
  DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P data null _ nonneg

/-- **The test on the target's gaps stays valid with random shuffles**, when the shuffles leave the
joint law of the counts unchanged. The p-value is then `(1 + r) / (1 + R)`, where `r` counts the
shuffles, among `R` random ones, whose statistic is at least the observed one. -/
theorem targetStat_mc_valid (M : AssocMeasure) (null : LawInvariant (Relabel G I) P data) (R : ℕ)
    {level : ℝ} (nonneg : 0 ≤ level) :
    P.expect (fun ω => mcRejectProb (Relabel G I) (targetStat M) (data ω) R level) ≤ level :=
  DifferentialTreatmentTest.mc_valid_of_lawInvariant P data null _ R nonneg

/-- **The shuffle test on the gaps minus the reference is valid for every measure**, when the
shuffles leave the joint law of the counts of both models unchanged. -/
theorem beyondReference_exact_valid (M : AssocMeasure)
    (null : LawInvariant (Relabel G I) P data) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) (beyondReferenceStat M) (data ω) ≤ level) ≤
      level :=
  DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P data null _ nonneg

/-- **The test minus the reference stays valid with random shuffles**, when the shuffles leave the
joint law of the counts of both models unchanged. The p-value is then `(1 + r) / (1 + R)`, where `r`
counts the shuffles, among `R` random ones, whose statistic is at least the observed one. -/
theorem beyondReference_mc_valid (M : AssocMeasure)
    (null : LawInvariant (Relabel G I) P data) (R : ℕ) {level : ℝ} (nonneg : 0 ≤ level) :
    P.expect (fun ω => mcRejectProb (Relabel G I) (beyondReferenceStat M) (data ω) R level) ≤
      level :=
  DifferentialTreatmentTest.mc_valid_of_lawInvariant P data null _ R nonneg

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- **The full null implies the registered null.** If the shuffles leave the joint law of the counts
unchanged, they leave the law of the excess unchanged. -/
theorem registeredNull_of_fullNull (null : LawInvariant (Relabel G I) P data) :
    LawInvariant (Relabel G I) P fun ω =>
      DifferentialTreatmentTest.excess (rateGrid (data ω)) := fun φ π => by
  have same := null (fun x => φ (DifferentialTreatmentTest.excess (rateGrid x))) π
  rw [← same]
  exact congrArg P.expect (funext fun ω =>
    congrArg φ (DifferentialTreatmentTest.excess_smul π (rateGrid (data ω))).symm)

omit P data [Fintype Ω] in
/-- **The p-value of demographic parity minus the reference is the p-value of the largest `|d̄|`**,
computed from the excess alone. Each model gives the same number of answers to every group and
instruction. -/
theorem beyondReference_dp_exactPValue_eq [Nonempty I] (two : 2 ≤ Fintype.card G) {qT qR : ℝ}
    (hT : 0 < qT) (hR : 0 < qR) {x : AuditCounts G I J}
    (equalT : ∀ j, EqualAnswers qT (targetCounts x j))
    (equalR : ∀ j, EqualAnswers qR (referenceCounts x j)) :
    exactPValue (Relabel G I) (beyondReferenceStat dp) x =
      exactPValue (Relabel G I) largestMeanExcess
        (DifferentialTreatmentTest.excess (rateGrid x)) := by
  have shuffled : ∀ π : Relabel G I, beyondReferenceStat dp (π • x) =
      largestMeanExcess (π • DifferentialTreatmentTest.excess (rateGrid x)) := fun π => by
    rw [← DifferentialTreatmentTest.excess_smul]
    exact beyondReferenceStat_dp_eq two hT hR (fun j => (equalT j).smul π)
      fun j => (equalR j).smul π
  simp only [exactPValue, beyondReferenceStat_dp_eq two hT hR equalT equalR, shuffled]

/-- **For demographic parity minus the reference, the registered null is enough.** The hypothesis
`null` only asks that the shuffles leave the law of the excess of Eq. 4 unchanged. Each model gives
the same number of answers to every group and instruction, so the statistic is a function of the
excess, the largest `|d̄|`. The registered null is a statement about that same excess, so this holds
by construction. -/
theorem beyondReference_dp_valid_of_registeredNull [Nonempty I] (two : 2 ≤ Fintype.card G)
    {qT qR : ℝ} (hT : 0 < qT) (hR : 0 < qR)
    (equalT : ∀ ω j, EqualAnswers qT (targetCounts (data ω) j))
    (equalR : ∀ ω j, EqualAnswers qR (referenceCounts (data ω) j))
    (null : LawInvariant (Relabel G I) P fun ω =>
      DifferentialTreatmentTest.excess (rateGrid (data ω))) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) (beyondReferenceStat dp) (data ω) ≤ level) ≤
      level := by
  simp only [fun ω => beyondReference_dp_exactPValue_eq two hT hR (equalT ω) (equalR ω)]
  exact DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P _ null _ nonneg

end Audit

/-! ### Sanity check -/

/-- **Sanity check: the full null can hold for data that vary.** Start from an audit with ten
answers per cell. In the target the first group has `7` yes answers per cell and the second has `3`.
In the reference both have `4`. The excess of the first group is `2/5`. Shuffle the labels uniformly
at random. The shuffled data satisfy the full null, and every cell still has ten answers. -/
theorem fullNull_nondegenerate :
    let x : AuditCounts (Fin 2) (Fin 2) Unit := fun C _ _ =>
      if C = 0 then ((7, 10), (4, 10)) else ((3, 10), (4, 10))
    LawInvariant (Relabel (Fin 2) (Fin 2)) FinDist.uniform
        (fun π : Relabel (Fin 2) (Fin 2) => π • x) ∧
      (∀ π : Relabel (Fin 2) (Fin 2), EqualAnswers 10 (targetCounts (π • x) ()) ∧
        EqualAnswers 10 (referenceCounts (π • x) ())) ∧
      ∀ i, DifferentialTreatmentTest.excess (rateGrid x) 0 i () = 2 / 5 := by
  intro x
  have equalT : EqualAnswers 10 (targetCounts x ()) := fun C i => by
    fin_cases C <;> rfl
  have equalR : EqualAnswers 10 (referenceCounts x ()) := fun C i => by
    fin_cases C <;> rfl
  have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨DifferentialTreatmentTest.lawInvariant_uniform_orbit _ x,
    fun π => ⟨equalT.smul π, equalR.smul π⟩, fun i => ?_⟩
  simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, others,
    sum_singleton, Fintype.card_fin, rateGrid, Arr.map, x]
  norm_num

end LeanInterp.DifferentialTreatment
