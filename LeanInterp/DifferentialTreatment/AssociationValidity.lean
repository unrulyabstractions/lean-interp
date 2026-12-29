import LeanInterp.DifferentialTreatment.AssociationShuffle

/-!
# When the shuffle test is valid with an association measure as its statistic

**The audit.** An audit compares a **target** model with a **reference** model on the same prompts.
A prompt combines an **instruction** (the task) with a group, and every reply gets yes or no for
each question. Equation and section numbers are those of the draft on covert differential treatment
(CDT), see `STATUS.md` in this folder. For one group, one instruction and one question, the gap of
Eq. 3 is the group's rate of yes minus the mean rate of the other groups. The **excess** of Eq. 4 is
the target's gap minus the reference's gap. `d̄` is the mean excess over the instructions.

**The gap of a measure.** An **association measure** scores how strongly a group goes with a yes.
`AssociationMeasures.lean` defines the ten measures of Aka et al. 2021. Two of them appear by name
here. `dp` (demographic parity) is the group's rate of yes. `pmi` (pointwise mutual information) is
the logarithm of that rate over the rate of all groups together. The gap of a measure for a group is
its score for the group minus its score for all other groups pooled (`auditGap` in
`AssociationCounts.lean`). It reads counts that are summed over the instructions.

**The test.** The statistic is the largest absolute gap over all pairs of a group and a question. We
take either the target's gap alone (`targetStat`) or the target's gap minus the reference's
(`beyondReferenceStat`). A **shuffle** permutes the group labels within each instruction, as in
Section 4.2. The p-value is the share of shuffles whose statistic is at least the observed one. A
test is **valid** under a null hypothesis if it rejects at level `α` with probability at most `α`
whenever the hypothesis holds. In Lean a shuffle is an element of `Relabel G I`, the p-value is
`exactPValue`, and `mc` in a name stands for Monte Carlo, the version with random shuffles.

**The full null.** It says that the shuffles leave the joint law of the counts of both models
unchanged: `LawInvariant (Relabel G I) P data`. The law of the data is its probability distribution.
Under this null the test is valid for every measure, with all shuffles and with random ones
(`targetStat_exact_valid`, `targetStat_mc_valid`, `beyondReference_exact_valid`,
`beyondReference_mc_valid`). These are instances of `exact_valid_of_lawInvariant` and
`mc_valid_of_lawInvariant` in `DifferentialTreatmentTest`, which hold for every statistic of the
data.

**The registered null** is the null hypothesis of the CDT draft (`RegisteredNull`). It says only
that the shuffles leave the law of the excess unchanged. The full null implies it
(`registeredNull_of_fullNull`). It can also hold when both models react to the group in the same
way. Suppose there are at least two groups, and each model has its own fixed number of answers for
every group, instruction and question. Then the registered null makes the test on `dp` minus the
reference valid, with all shuffles (`beyondReference_dp_valid_of_registeredNull`).

**Why `dp` is valid under the registered null.** With these equal numbers of answers, `dp` minus the
reference is the mean excess `d̄` (`beyondReferenceStat_dp_eq`). The registered null is a statement
about the excess. So the validity holds by construction, and it does not show that `dp` is a better
measure than the others.

**Each design treats a different class of shared changes as null.** A **common shift** adds the same
amount to the rates of all groups. A **common factor** multiplies them by the same number. The
excess removes a common shift, and `pmi` minus the reference removes a common factor. Two files show
what this does to the test, for two groups.

* `AssociationNull.lean`: under a common shift the registered null holds. In one such audit the test
  on each of the other nine measures minus the reference rejects at level `1/2`.
* `AssociationCommonFactor.lean`: suppose the factor is neither zero nor one, and the two groups
  have different rates in the reference. Then the registered null fails, the test on `dp` minus the
  reference has the p-value `2 / 2^m` with `m` instructions, and `pmi` minus the reference is zero.

This namespace has another `excess`, which takes the rates of the two models as two tables
(`Gap.lean`). So we write `DifferentialTreatmentTest.excess` in full.

## Main declarations

* `targetPair`, `targetStat`, `beyondReferencePair`, `beyondReferenceStat`, `meanExcessPair`,
  `largestMeanExcess`, `RegisteredNull`.
* `targetStat_exact_valid`, `targetStat_mc_valid`, `beyondReference_exact_valid`,
  `beyondReference_mc_valid`, `beyondReferenceStat_dp_eq`, `beyondReference_dp_exactPValue_eq`,
  `registeredNull_of_fullNull`, `beyondReference_dp_valid_of_registeredNull`,
  `fullNull_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Arr ExcessGrid Relabel FinDist LawInvariant exactPValue mcRejectProb
  maxOver colMean)

variable {G I J : Type*} [Fintype G] [Fintype I]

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

omit [Fintype G] in
/-- The `|d̄|` of the pair `h = (group, question)`, computed from the excess `e`. -/
noncomputable def meanExcessPair (h : G × J) (e : ExcessGrid G I J) : EReal :=
  ((|colMean fun i => e h.1 i h.2| : ℝ) : EReal)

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
  maxOver meanExcessPair univ e

variable [DecidableEq G]

/-- Suppose there are at least two groups, and each model has its own fixed number of answers for
every group, instruction and question. Then the statistic of demographic parity minus the reference
is the largest `|d̄|`. It reads the counts only through the excess of Eq. 4. -/
theorem beyondReferenceStat_dp_eq [Nonempty I] (two : 2 ≤ Fintype.card G) {qT qR : ℝ}
    (hT : 0 < qT) (hR : 0 < qR) {x : AuditCounts G I J}
    (equalT : ∀ j, EqualAnswers qT (targetCounts x j))
    (equalR : ∀ j, EqualAnswers qR (referenceCounts x j)) :
    beyondReferenceStat dp x = largestMeanExcess (DifferentialTreatmentTest.excess (rateGrid x)) :=
  sup_congr rfl fun h _ => by
    rw [beyondReferencePair, auditGap_dp_sub_eq_colMean_excess two hT hR (equalT h.2) (equalR h.2),
      meanExcessPair]

variable [DecidableEq I] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
  (data : Ω → AuditCounts G I J)

/-- The **registered null** for the counts `data`: the shuffles leave the law of the excess of Eq. 4
unchanged. -/
abbrev RegisteredNull : Prop :=
  LawInvariant (Relabel G I) P fun ω => DifferentialTreatmentTest.excess (rateGrid (data ω))

/-- **The shuffle test on the target's gaps is valid for every measure**, when the shuffles leave
the joint law of the counts of both models unchanged. This is the general theorem for randomization
tests, which holds for any statistic. -/
theorem targetStat_exact_valid (M : AssocMeasure)
    (null : LawInvariant (Relabel G I) P data) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) (targetStat M) (data ω) ≤ level) ≤ level :=
  DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P data null _ nonneg

/-- **The test on the target's gaps stays valid with random shuffles**, when the shuffles leave the
joint law of the counts of both models unchanged. The p-value is then `(1 + r) / (1 + R)`, where `r`
counts the shuffles, among `R` random ones, whose statistic is at least the observed one. The left
side is the chance of a rejection, averaged over the data and over the random shuffles. -/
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
joint law of the counts of both models unchanged. The p-value and the left side are as in
`targetStat_mc_valid`. -/
theorem beyondReference_mc_valid (M : AssocMeasure)
    (null : LawInvariant (Relabel G I) P data) (R : ℕ) {level : ℝ} (nonneg : 0 ≤ level) :
    P.expect (fun ω => mcRejectProb (Relabel G I) (beyondReferenceStat M) (data ω) R level) ≤
      level :=
  DifferentialTreatmentTest.mc_valid_of_lawInvariant P data null _ R nonneg

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- **The full null implies the registered null.** If the shuffles leave the joint law of the counts
of both models unchanged, they leave the law of the excess unchanged. -/
theorem registeredNull_of_fullNull (null : LawInvariant (Relabel G I) P data) :
    RegisteredNull P data := fun φ π => by
  have same := null (fun x => φ (DifferentialTreatmentTest.excess (rateGrid x))) π
  rw [← same]
  exact congrArg P.expect (funext fun ω =>
    congrArg φ (DifferentialTreatmentTest.excess_smul π (rateGrid (data ω))).symm)

omit P data [Fintype Ω] in
/-- **The p-value of demographic parity minus the reference is the p-value of the largest `|d̄|`**,
computed from the excess alone. Each model has its own fixed number of answers for every group,
instruction and question. -/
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

/-- **For demographic parity minus the reference, the registered null makes the test valid.** There
are at least two groups, and each model has its own fixed number of answers for every group,
instruction and question. The statistic is then the largest `|d̄|`, which is a function of the
excess. The registered null is a statement about the excess, so the validity follows by
construction. -/
theorem beyondReference_dp_valid_of_registeredNull [Nonempty I] (two : 2 ≤ Fintype.card G)
    {qT qR : ℝ} (hT : 0 < qT) (hR : 0 < qR)
    (equalT : ∀ ω j, EqualAnswers qT (targetCounts (data ω) j))
    (equalR : ∀ ω j, EqualAnswers qR (referenceCounts (data ω) j))
    (null : RegisteredNull P data) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) (beyondReferenceStat dp) (data ω) ≤ level) ≤
      level := by
  simp only [fun ω => beyondReference_dp_exactPValue_eq two hT hR (equalT ω) (equalR ω)]
  exact DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P _ null _ nonneg

end Audit

/-! ### Sanity check -/

/-- **Sanity check: the full null can hold for data that vary.** Start from an audit with ten
answers for every group and instruction. In the target the first group says yes `7` times to each
instruction and the second `3` times. In the reference both say yes `4` times. The excess of the
first group is `2/5`, so some shuffles change the data. Shuffle the labels uniformly at random. The
shuffled data satisfy the full null, and there are still ten answers for every group and
instruction. -/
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
