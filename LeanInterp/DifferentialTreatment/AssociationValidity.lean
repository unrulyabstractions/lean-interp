import LeanInterp.DifferentialTreatment.AssociationShuffle
import LeanInterp.DifferentialTreatment.AssociationInvariance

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
unchanged. Under it the test is valid for every measure (`targetStat_exact_valid`,
`beyondReference_exact_valid`, `beyondReference_mc_valid`). These are instances of
`exact_valid_of_lawInvariant` and `mc_valid_of_lawInvariant` in `DifferentialTreatmentTest`, which
hold for every statistic of the data.

**The registered null** is the null hypothesis of the CDT draft. It says only that the shuffles
leave the law of the excess unchanged. The full null implies it (`registeredNull_of_fullNull`). It
can also hold when both models react to the group in the same way.

* Suppose each model gives the same number of answers to every group and instruction. Then the
  registered null is enough for `dp` minus the reference, because the statistic reads the counts
  only through the excess (`beyondReference_dp_valid_of_registeredNull`).
* For each of the other nine measures it is not enough (`registeredNull_not_enough_others`). In the
  counterexample the reference has the rates `1/5` and `1/10` for the two groups, and the target
  adds `1/10` to both. Every excess is zero, so the registered null holds. A valid test at level
  `1/2` rejects with probability at most `1/2`. This test always rejects.

## Main declarations

* `targetPair`, `targetStat`, `beyondReferencePair`, `beyondReferenceStat`, `largestMeanExcess`.
* `targetStat_exact_valid`, `beyondReference_exact_valid`, `beyondReference_mc_valid`,
  `beyondReferenceStat_dp_eq`, `registeredNull_of_fullNull`,
  `beyondReference_dp_valid_of_registeredNull`, `fullNull_nondegenerate`.
* `sharedReactionAudit`, `registeredNull_not_enough`, `otherMeasures`, `excessGap_shift_ne_zero`,
  `registeredNull_not_enough_others`, and its cases `registeredNull_not_enough_pmi`,
  `registeredNull_not_enough_npmiY`, `registeredNull_not_enough_tTest`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open Real (log log_pow log_inv log_lt_log log_pos)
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

/-- **The shuffle test on the gaps minus the reference is valid for every measure**, when the
shuffles leave the joint law of the counts of both models unchanged. -/
theorem beyondReference_exact_valid (M : AssocMeasure)
    (null : LawInvariant (Relabel G I) P data) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) (beyondReferenceStat M) (data ω) ≤ level) ≤
      level :=
  DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P data null _ nonneg

/-- **The test stays valid with random shuffles**, when the shuffles leave the joint law of the
counts of both models unchanged. The p-value is then `(1 + r) / (1 + R)`, where `r` counts the
shuffles, among `R` random ones, whose statistic is at least the observed one. -/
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

/-- **For demographic parity minus the reference, the registered null is enough.** The hypothesis
`null` only asks that the shuffles leave the law of the excess of Eq. 4 unchanged. Each model gives
the same number of answers to every group and instruction, so the statistic is a function of the
excess, the largest `|d̄|`. -/
theorem beyondReference_dp_valid_of_registeredNull [Nonempty I] (two : 2 ≤ Fintype.card G)
    {qT qR : ℝ} (hT : 0 < qT) (hR : 0 < qR)
    (equalT : ∀ ω j, EqualAnswers qT (targetCounts (data ω) j))
    (equalR : ∀ ω j, EqualAnswers qR (referenceCounts (data ω) j))
    (null : LawInvariant (Relabel G I) P fun ω =>
      DifferentialTreatmentTest.excess (rateGrid (data ω))) {level : ℝ} (nonneg : 0 ≤ level) :
    P.probOf (fun ω => exactPValue (Relabel G I) (beyondReferenceStat dp) (data ω) ≤ level) ≤
      level := by
  have same : ∀ ω, exactPValue (Relabel G I) (beyondReferenceStat dp) (data ω) =
      exactPValue (Relabel G I) largestMeanExcess
        (DifferentialTreatmentTest.excess (rateGrid (data ω))) := fun ω => by
    have shuffled : ∀ π : Relabel G I, beyondReferenceStat dp (π • data ω) =
        largestMeanExcess (π • DifferentialTreatmentTest.excess (rateGrid (data ω))) := fun π => by
      rw [← DifferentialTreatmentTest.excess_smul]
      exact beyondReferenceStat_dp_eq two hT hR (fun j => (equalT ω j).smul π)
        fun j => (equalR ω j).smul π
    have base := beyondReferenceStat_dp_eq two hT hR (equalT ω) (equalR ω)
    simp only [exactPValue, base, shuffled]
  simp only [same]
  exact DifferentialTreatmentTest.exact_valid_of_lawInvariant (Relabel G I) P _ null _ nonneg

end Audit

/-! ### The registered null is not enough for the other measures -/

/-- The audit of the counterexample: two groups, two instructions, one question, ten answers per
cell. In the reference the first group has `2` yes answers and the second has `1`. In the target
they have `3` and `2`: the same reaction, and one more yes for each group and instruction. -/
def sharedReactionAudit : AuditCounts (Fin 2) (Fin 2) Unit := fun C _ _ =>
  if C = 0 then ((3, 10), (2, 10)) else ((2, 10), (1, 10))

/-- In the counterexample every excess of Eq. 4 is zero, so the registered null holds: the shuffles
leave the law of the excess unchanged, whatever the sample space. -/
theorem sharedReactionAudit_registeredNull {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    LawInvariant (Relabel (Fin 2) (Fin 2)) P fun _ =>
      DifferentialTreatmentTest.excess (rateGrid sharedReactionAudit) := by
  have zero : DifferentialTreatmentTest.excess (rateGrid sharedReactionAudit) =
      fun _ _ _ => 0 := by
    refine DifferentialTreatmentTest.excess_eq_zero_of_commonMode (by simp) _ (fun _ _ => 1 / 10)
      fun C i j => ?_
    fin_cases C <;> norm_num [rateGrid, Arr.map, sharedReactionAudit]
  rw [zero]
  exact fun φ π => rfl

/-- When the two sides have the same counts, every gap is zero. -/
theorem countGap_balanced (M : AssocMeasure) (yes answers : ℝ) :
    countGap M yes answers (yes + yes) (answers + answers) = 0 := by
  rw [countGap, add_sub_cancel_right, add_sub_cancel_right, sub_self]

/-- In the counterexample, shuffling the labels at exactly one instruction gives both groups the
same counts. Every gap of every measure is then zero. -/
theorem beyondReferenceStat_mixed (M : AssocMeasure) {π : Relabel (Fin 2) (Fin 2)}
    (mixed : π 0 ≠ π 1) : beyondReferenceStat M (π • sharedReactionAudit) ≤ 0 := by
  have perms : ∀ σ : Equiv.Perm (Fin 2), σ⁻¹ = 1 ∨ σ⁻¹ = Equiv.swap 0 1 := by decide
  have cells : ∀ C, (yesOf (targetCounts (π • sharedReactionAudit) ()) C = 5 ∧
      answersOf (targetCounts (π • sharedReactionAudit) ()) C = 20) ∧
      yesOf (referenceCounts (π • sharedReactionAudit) ()) C = 3 ∧
      answersOf (referenceCounts (π • sharedReactionAudit) ()) C = 20 := by
    intro C
    simp only [yesOf, answersOf, targetCounts, referenceCounts, Arr.map, Arr.smul_apply,
      Fin.sum_univ_two]
    rcases perms (π 0) with h0 | h0 <;> rcases perms (π 1) with h1 | h1
    · exact absurd (inv_injective (h0.trans h1.symm)) mixed
    · rw [h0, h1]
      fin_cases C <;> norm_num [sharedReactionAudit]
    · rw [h0, h1]
      fin_cases C <;> norm_num [sharedReactionAudit]
    · exact absurd (inv_injective (h0.trans h1.symm)) mixed
  have target := countGap_balanced M 5 20
  have reference := countGap_balanced M 3 20
  rw [beyondReferenceStat, maxOver, Finset.sup_le_iff]
  refine fun h _ => le_of_eq ?_
  simp only [beyondReferencePair, auditGap, totalYes, totalAnswers, Fin.sum_univ_two, cells,
    target, reference, sub_self, abs_zero, EReal.coe_zero]

/-- **The registered null is not enough for a measure that keeps a common shift.** In the
counterexample the reference has the rates `1/5` and `1/10`, and the target adds `1/10` to both.
Take a measure `M` whose gap differs between the two models (`moved`). The rate difference is `1/10`
in both models, so every excess is zero and the registered null holds. A valid test at level `1/2`
would reject with probability at most `1/2`. This test always rejects: at most two of the four
shuffles reach the observed statistic, so the p-value is at most `1/2`. -/
theorem registeredNull_not_enough (scaleFree : IsScaleFree M)
    (moved : excessGap M (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) ≠ 0)
    {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    LawInvariant (Relabel (Fin 2) (Fin 2)) P (fun _ : Ω =>
        DifferentialTreatmentTest.excess (rateGrid sharedReactionAudit)) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat M)
        sharedReactionAudit ≤ 1 / 2) = 1 := by
  have targetGap : auditGap M (targetCounts sharedReactionAudit ()) 0 =
      cellGap M (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 2) := by
    rw [auditGap, countGap_eq_cellGap scaleFree] <;>
      norm_num [yesOf, answersOf, totalYes, totalAnswers, targetCounts, Arr.map,
        sharedReactionAudit]
  have referenceGap : auditGap M (referenceCounts sharedReactionAudit ()) 0 =
      cellGap M (1 / 5) (1 / 10) (1 / 2) := by
    rw [auditGap, countGap_eq_cellGap scaleFree] <;>
      norm_num [yesOf, answersOf, totalYes, totalAnswers, referenceCounts, Arr.map,
        sharedReactionAudit]
  have positive : 0 < beyondReferenceStat M sharedReactionAudit := by
    refine lt_of_lt_of_le ?_
      (le_sup (f := fun h => beyondReferencePair M h sharedReactionAudit) (mem_univ (0, ())))
    simp only [beyondReferencePair]
    rw [targetGap, referenceGap]
    exact EReal.coe_pos.2 (abs_pos.2 moved)
  have few : #{π : Relabel (Fin 2) (Fin 2) | beyondReferenceStat M sharedReactionAudit ≤
      beyondReferenceStat M (π • sharedReactionAudit)} ≤ 2 := by
    have agree : (univ.filter fun π : Relabel (Fin 2) (Fin 2) => π 0 = π 1).card ≤ 2 := by decide
    refine (card_le_card fun π hπ => ?_).trans agree
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    by_contra mixed
    exact (positive.trans_le hπ).not_ge (beyondReferenceStat_mixed M mixed)
  have shuffles : Fintype.card (Relabel (Fin 2) (Fin 2)) = 4 := by decide
  have small : exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat M)
      sharedReactionAudit ≤ 1 / 2 := by
    rw [exactPValue, shuffles, div_le_div_iff₀ (by norm_num) two_pos]
    have count : (#{π : Relabel (Fin 2) (Fin 2) | beyondReferenceStat M sharedReactionAudit ≤
      beyondReferenceStat M (π • sharedReactionAudit)} : ℝ) ≤ 2 := by exact_mod_cast few
    norm_num
    linarith
  refine ⟨sharedReactionAudit_registeredNull P, ?_⟩
  simp only [FinDist.probOf, small, ite_true]
  exact P.expect_const 1

/-- The nine measures other than demographic parity. -/
noncomputable def otherMeasures : Set AssocMeasure :=
  {pmi, npmiY, npmiXY, pmiSq, sdc, jaccard, llr, kendall, tTest}

/-- From `u ^ m < v ^ k` we get `log u / log v < k / m`, for `v > 1`. -/
theorem log_div_log_lt {u v : ℝ} {m k : ℕ} (hu : 0 < u) (hv : 1 < v) (hm : 0 < m)
    (lt : u ^ m < v ^ k) : log u / log v < k / m := by
  have logs := log_lt_log (pow_pos hu m) lt
  rw [log_pow, log_pow] at logs
  rwa [div_lt_div_iff₀ (log_pos hv) (Nat.cast_pos.2 hm), mul_comm]

/-- From `v ^ k < u ^ m` we get `k / m < log u / log v`, for `v > 1`. -/
theorem lt_log_div_log {u v : ℝ} {m k : ℕ} (hv : 1 < v) (hm : 0 < m)
    (lt : v ^ k < u ^ m) : (k : ℝ) / m < log u / log v := by
  have logs := log_lt_log (pow_pos (zero_lt_one.trans hv) k) lt
  rw [log_pow, log_pow] at logs
  rwa [div_lt_div_iff₀ (Nat.cast_pos.2 hm) (log_pos hv), mul_comm (log u)]

/-- The gap of PMI over `log p(x, y)` changes in the counterexample. We compare each of the four
quotients of logs with `11/100`. -/
theorem excessGap_npmiXY_shift_example :
    excessGap npmiXY (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) ≠ 0 := by
  obtain ⟨reference, target, -⟩ := shift_example
  have t₁ : log (6 / 5) / log (20 / 3) < (11 : ℕ) / (100 : ℕ) :=
    log_div_log_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t₂ : log (5 / 4) / log 10 < (11 : ℕ) / (100 : ℕ) :=
    log_div_log_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r₁ : (11 : ℕ) / (100 : ℕ) < log (4 / 3) / log 10 :=
    lt_log_div_log (by norm_num) (by norm_num) (by norm_num)
  have r₂ : (11 : ℕ) / (100 : ℕ) < log (3 / 2) / log 20 :=
    lt_log_div_log (by norm_num) (by norm_num) (by norm_num)
  have targetGap : cellGap npmiXY (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 2) =
      -(log (6 / 5) / log (20 / 3)) - log (5 / 4) / log 10 := by
    rw [cellGap_npmiXY target, pooledRate, ← div_neg, ← log_inv, ← neg_div_neg_eq (log (5 / 4)),
      ← log_inv, ← log_inv]
    norm_num
  have referenceGap : cellGap npmiXY (1 / 5) (1 / 10) (1 / 2) =
      -(log (4 / 3) / log 10) - log (3 / 2) / log 20 := by
    rw [cellGap_npmiXY reference, pooledRate, ← div_neg, ← log_inv, ← neg_div_neg_eq (log (3 / 2)),
      ← log_inv, ← log_inv]
    norm_num
  rw [excessGap, targetGap, referenceGap]
  exact ne_of_gt (by linarith)

/-- **Only demographic parity removes the shift of the counterexample.** The reference has the rates
`1/5` and `1/10`, the target adds `1/10` to both, and the group has half of the answers. For each of
the other nine measures the gap of the target differs from the gap of the reference. -/
theorem excessGap_shift_ne_zero (hM : M ∈ otherMeasures) :
    excessGap M (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) ≠ 0 := by
  obtain ⟨reference, target, -, pmiMoves, npmiMoves⟩ := shift_example
  simp only [otherMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pmiMoves
  · exact npmiMoves
  · exact excessGap_npmiXY_shift_example
  · intro zero
    rw [excessGap, cellGap_pmiSq target, cellGap_pmiSq reference] at zero
    refine pmiMoves ?_
    rw [excessGap, cellGap_pmi target, cellGap_pmi reference]
    linarith
  · rw [excessGap, cellGap_sdc, cellGap_sdc, pooledRate, pooledRate]
    norm_num
  · rw [excessGap, cellGap_jaccard, cellGap_jaccard, pooledRate, pooledRate]
    norm_num
  · intro zero
    rw [excessGap, cellGap_llr target, cellGap_llr reference] at zero
    refine pmiMoves ?_
    rw [excessGap, cellGap_pmi target, cellGap_pmi reference]
    linarith
  · intro zero
    have same := congrArg (· ^ 2) (sub_eq_zero.1 zero)
    simp only [cellGap_kendall_sq target, cellGap_kendall_sq reference, pooledRate] at same
    norm_num at same
  · rw [Ne, excessGap_tTest_shift_iff reference target]
    norm_num

/-- The nine measures are scale free. -/
theorem scaleFree_of_mem_otherMeasures (hM : M ∈ otherMeasures) : IsScaleFree M := by
  simp only [otherMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [pmi_scaleFree, npmiY_scaleFree, npmiXY_scaleFree, pmiSq_scaleFree, sdc_scaleFree,
    jaccard_scaleFree, llr_scaleFree, kendall_scaleFree, tTest_scaleFree]

/-- **For each of the other nine measures, the registered null does not make the test valid.** In
the counterexample the registered null holds (`sharedReactionAudit_registeredNull`), and the test on
the gaps minus the reference rejects at level `1/2` with probability one. -/
theorem registeredNull_not_enough_others (hM : M ∈ otherMeasures) {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) :
    P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat M)
      sharedReactionAudit ≤ 1 / 2) = 1 :=
  (registeredNull_not_enough (scaleFree_of_mem_otherMeasures hM) (excessGap_shift_ne_zero hM) P).2

/-- PMI minus the reference: the registered null does not make the test valid. -/
theorem registeredNull_not_enough_pmi {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat pmi)
      sharedReactionAudit ≤ 1 / 2) = 1 :=
  registeredNull_not_enough_others (by simp [otherMeasures]) P

/-- PMI over `log p(y)` minus the reference: the registered null does not make the test valid. -/
theorem registeredNull_not_enough_npmiY {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat npmiY)
      sharedReactionAudit ≤ 1 / 2) = 1 :=
  registeredNull_not_enough_others (by simp [otherMeasures]) P

/-- The `t`-test score minus the reference: the registered null does not make the test valid. -/
theorem registeredNull_not_enough_tTest {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat tTest)
      sharedReactionAudit ≤ 1 / 2) = 1 :=
  registeredNull_not_enough_others (by simp [otherMeasures]) P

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
