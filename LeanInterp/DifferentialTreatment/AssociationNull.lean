import LeanInterp.DifferentialTreatment.AssociationTwoGroups
import LeanInterp.DifferentialTreatment.AssociationInvariance

/-!
# A common shift: the registered null holds, and the tests on nine measures can reject

`AssociationValidity.lean` defines the audit, the shuffle test and the registered null of the CDT
draft: the shuffles leave the law of the excess of Eq. 4 unchanged. This file takes a **common
shift**: the target adds the same amount to the rates of both groups. Every excess is then zero, so
the registered null holds (`registeredNull_of_commonShift`).

**The shared reaction** is one such audit (`sharedReactionFamily`). It has two groups, one question
and `m` instructions. The reference has the rates `1/5` and `1/10`, and the target has `3/10` and
`1/5`. The counts are fixed: every point of the sample space gives the same data. So a test rejects
with probability one when its p-value is at most the level, and never otherwise. A valid test at a
level below one may not always reject.

* `dp` minus the reference stays valid (`beyondReference_dp_valid_of_registeredNull`).
* For each of the other nine measures minus the reference, the test always rejects at level `1/2`
  with two instructions (`registeredNull_not_enough_others`). `AssociationNullFamily.lean` gives the
  p-value `2 / 2^m` for `m` instructions.
* For the target alone, the test always rejects at level `2 / 2^m` for all ten measures, `dp`
  included (`registeredNull_not_enough_targetAlone`,
  `registeredNull_not_enough_targetAlone_family`). The two groups differ in the same way in the
  reference, and this statistic does not read the reference.

These results do not rank the measures. `AssociationCommonFactor.lean` has the mirror image. There
the target multiplies both rates by a factor other than zero and one, and the two groups have
different rates in the reference. Then `pmi` minus the reference is zero, and the test on `dp` minus
the reference has the p-value `2 / 2^m`.

`AssociationTwoGroups.lean` defines `twoGroupAudit I q t r`: two groups, one question, `q` answers
for every group and instruction, the target rates `t` and the reference rates `r`.

## Main declarations

* `registeredNull_of_commonShift`, `sharedReactionFamily`, `sharedReactionAudit`,
  `sharedReferenceRates`, `sharedTargetRates`, `sharedReactionFamily_registeredNull`,
  `sharedReactionAudit_registeredNull`.
* `registeredNull_not_enough`, `otherMeasures`, `excessGap_shift_ne_zero`,
  `registeredNull_not_enough_others`, and its cases `registeredNull_not_enough_pmi`,
  `registeredNull_not_enough_npmiY`, `registeredNull_not_enough_tTest`.
* `tenMeasures`, `targetAlone_exactPValue_eq`, `registeredNull_not_enough_targetAlone`,
  `registeredNull_not_enough_targetAlone_family`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open Real (log log_pow log_inv log_lt_log log_pos)
open DifferentialTreatmentTest (Arr Relabel FinDist exactPValue maxOver)

variable {I : Type*} {M : AssocMeasure} {q : ℝ}

/-! ### A common shift: the registered null holds -/

/-- The rates computed from the counts of `twoGroupAudit I q t r` are `t` and `r`. -/
theorem rateGrid_twoGroupAudit (hq : q ≠ 0) (t r : Fin 2 → ℝ) (C : Fin 2) (i : I) (j : Unit) :
    rateGrid (twoGroupAudit I q t r) C i j = (t C, r C) := by
  simp only [rateGrid, Arr.map, twoGroupAudit, mul_div_cancel_left₀ _ hq]

/-- **Under a common shift the registered null holds.** The target adds `c` to the rate of both
groups, so every excess of Eq. 4 is zero, and the shuffles leave the law of the excess unchanged. -/
theorem registeredNull_of_commonShift (I : Type*) (hq : q ≠ 0) (r : Fin 2 → ℝ) (c : ℝ)
    {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P fun _ => twoGroupAudit I q (fun C => r C + c) r := by
  have zero := DifferentialTreatmentTest.excess_eq_zero_of_commonMode (by simp)
    (rateGrid (twoGroupAudit I q (fun C => r C + c) r)) (fun _ _ => c) fun C i j => by
      rw [rateGrid_twoGroupAudit hq]
  rw [RegisteredNull, zero]
  exact fun φ π => rfl

/-- The **shared reaction** with any set of instructions: two groups, one question, ten answers for
every group and instruction. At each instruction of the reference the first group has `2` yes
answers and the second has `1`. In the target they have `3` and `2`. The difference between the
groups is the same, and each group has one more yes. -/
def sharedReactionFamily (I : Type*) : AuditCounts (Fin 2) I Unit := fun C _ _ =>
  if C = 0 then ((3, 10), (2, 10)) else ((2, 10), (1, 10))

/-- The shared reaction with two instructions. -/
def sharedReactionAudit : AuditCounts (Fin 2) (Fin 2) Unit := sharedReactionFamily (Fin 2)

/-- The rates of the reference model in the shared reaction: `1/5` and `1/10`. -/
noncomputable def sharedReferenceRates : Fin 2 → ℝ := ![1 / 5, 1 / 10]

/-- The rates of the target in the shared reaction: `1/10` more for each group. -/
noncomputable def sharedTargetRates : Fin 2 → ℝ := fun C => sharedReferenceRates C + 1 / 10

/-- The shared reaction is a two-group audit. -/
theorem sharedReactionFamily_eq (I : Type*) : sharedReactionFamily I =
    twoGroupAudit I 10 sharedTargetRates sharedReferenceRates := by
  funext C i j
  fin_cases C <;> norm_num [sharedReactionFamily, twoGroupAudit, sharedTargetRates,
    sharedReferenceRates]

/-- In the shared reaction every excess of Eq. 4 is zero, so the registered null holds, for any
instructions and any sample space. -/
theorem sharedReactionFamily_registeredNull (I : Type*) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P fun _ => sharedReactionFamily I := by
  rw [sharedReactionFamily_eq]
  exact registeredNull_of_commonShift I (by norm_num) sharedReferenceRates (1 / 10) P

/-- The registered null holds in the shared reaction with two instructions. -/
theorem sharedReactionAudit_registeredNull {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P fun _ => sharedReactionAudit :=
  sharedReactionFamily_registeredNull (Fin 2) P

/-! ### A common shift: the other nine measures minus the reference -/

/-- If the group and the rest have the same counts, the gap of every measure is zero. -/
theorem countGap_balanced (M : AssocMeasure) (yes answers : ℝ) :
    countGap M yes answers (yes + yes) (answers + answers) = 0 := by
  rw [countGap, add_sub_cancel_right, add_sub_cancel_right, sub_self]

/-- In the shared reaction with two instructions, shuffling the labels at exactly one instruction
gives both groups the same counts. Each group then has its own yes answers once and those of the
other group once: `3 + 2 = 5` for the target and `2 + 1 = 3` for the reference, among `20` answers.
So every gap of every measure is zero. -/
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
      fin_cases C <;> norm_num [sharedReactionAudit, sharedReactionFamily]
    · rw [h0, h1]
      fin_cases C <;> norm_num [sharedReactionAudit, sharedReactionFamily]
    · exact absurd (inv_injective (h0.trans h1.symm)) mixed
  have target := countGap_balanced M 5 20
  have reference := countGap_balanced M 3 20
  rw [beyondReferenceStat, maxOver, Finset.sup_le_iff]
  refine fun h _ => le_of_eq ?_
  simp only [beyondReferencePair, auditGap, totalYes, totalAnswers, Fin.sum_univ_two, cells,
    target, reference, sub_self, abs_zero, EReal.coe_zero]

/-- **The registered null does not make the test valid for a measure that keeps this shift.** In the
shared reaction the reference has the rates `1/5` and `1/10`, and the target adds `1/10` to both.
Take a scale-free measure `M`, which does not change when all counts are multiplied by one number.
Suppose its gap differs between the two models (`moved`; `excessGap M` is the gap of `M` for the
target minus the gap for the reference). Every excess of Eq. 4 is zero, so the registered null
holds. A valid test at level `1/2` rejects with probability at most `1/2`. This test always rejects:
at most two of the four shuffles reach the observed statistic, so the p-value is at most `1/2`. -/
theorem registeredNull_not_enough (scaleFree : IsScaleFree M)
    (moved : excessGap M (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) ≠ 0)
    {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P (fun _ : Ω => sharedReactionAudit) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat M)
        sharedReactionAudit ≤ 1 / 2) = 1 := by
  have targetGap : auditGap M (targetCounts sharedReactionAudit ()) 0 =
      cellGap M (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 2) := by
    rw [auditGap, countGap_eq_cellGap scaleFree] <;>
      norm_num [yesOf, answersOf, totalYes, totalAnswers, targetCounts, Arr.map,
        sharedReactionAudit, sharedReactionFamily]
  have referenceGap : auditGap M (referenceCounts sharedReactionAudit ()) 0 =
      cellGap M (1 / 5) (1 / 10) (1 / 2) := by
    rw [auditGap, countGap_eq_cellGap scaleFree] <;>
      norm_num [yesOf, answersOf, totalYes, totalAnswers, referenceCounts, Arr.map,
        sharedReactionAudit, sharedReactionFamily]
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

/-- In the shared reaction the `npmiXY` gap of the target is larger than that of the reference. Each
gap is minus the sum of two quotients of logarithms. The quotients of the target are below `11/100`,
and those of the reference are above. -/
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

/-- **Each of the other nine measures keeps the shift of the shared reaction.** The reference has
the rates `1/5` and `1/10`, the target adds `1/10` to both, and the group has half of the answers.
The gap of the target then differs from the gap of the reference. For `dp` the two gaps are equal
(`excessGap_dp_shift`). -/
theorem excessGap_shift_ne_zero (hM : M ∈ otherMeasures) :
    excessGap M (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) ≠ 0 := by
  obtain ⟨reference, target, -, pmiMoves, npmiMoves⟩ := shift_example
  simp only [otherMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pmiMoves
  · exact npmiMoves
  · exact excessGap_npmiXY_shift_example
  · -- For a group with half of the answers the gap of `pmiSq` is twice the gap of `pmi`.
    intro zero
    rw [excessGap, cellGap_pmiSq target, cellGap_pmiSq reference] at zero
    refine pmiMoves ?_
    rw [excessGap, cellGap_pmi target, cellGap_pmi reference]
    linarith
  · rw [excessGap, cellGap_sdc, cellGap_sdc, pooledRate, pooledRate]
    norm_num
  · rw [excessGap, cellGap_jaccard, cellGap_jaccard, pooledRate, pooledRate]
    norm_num
  · -- For a group with half of the answers the gap of `llr` is the gap of `pmi`.
    intro zero
    rw [excessGap, cellGap_llr target, cellGap_llr reference] at zero
    refine pmiMoves ?_
    rw [excessGap, cellGap_pmi target, cellGap_pmi reference]
    linarith
  · -- The gap of `kendall` contains a square root, so we compare squares.
    intro zero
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

/-- **For each of the other nine measures minus the reference, the registered null does not make the
test valid.** In the shared reaction with two instructions the registered null holds, and the test
rejects at level `1/2` with probability one. `registeredNull_not_enough_family` in
`AssociationNullFamily.lean` covers `m` instructions. -/
theorem registeredNull_not_enough_others (hM : M ∈ otherMeasures) {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) :
    RegisteredNull P (fun _ : Ω => sharedReactionAudit) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat M)
        sharedReactionAudit ≤ 1 / 2) = 1 :=
  registeredNull_not_enough (scaleFree_of_mem_otherMeasures hM) (excessGap_shift_ne_zero hM) P

/-- The case `pmi` of `registeredNull_not_enough_others`. -/
theorem registeredNull_not_enough_pmi {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P (fun _ : Ω => sharedReactionAudit) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat pmi)
        sharedReactionAudit ≤ 1 / 2) = 1 :=
  registeredNull_not_enough_others (by simp [otherMeasures]) P

/-- The case `npmiY` of `registeredNull_not_enough_others`. -/
theorem registeredNull_not_enough_npmiY {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P (fun _ : Ω => sharedReactionAudit) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat npmiY)
        sharedReactionAudit ≤ 1 / 2) = 1 :=
  registeredNull_not_enough_others (by simp [otherMeasures]) P

/-- The case `tTest` of `registeredNull_not_enough_others`. -/
theorem registeredNull_not_enough_tTest {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P (fun _ : Ω => sharedReactionAudit) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat tTest)
        sharedReactionAudit ≤ 1 / 2) = 1 :=
  registeredNull_not_enough_others (by simp [otherMeasures]) P

/-! ### A common shift: all ten measures for the target alone -/

/-- The ten measures of Aka et al. 2021, Appendix A (`AssociationMeasures.lean`). -/
noncomputable def tenMeasures : Set AssocMeasure := insert dp otherMeasures

/-- Each of the ten measures, or its negative, has a gap that rises with the group's rate
(`orientedMeasures`). The two normalized PMIs need the negative. -/
theorem oriented_of_mem_tenMeasures (hM : M ∈ tenMeasures) :
    M ∈ orientedMeasures ∨ -M ∈ orientedMeasures := by
  simp only [tenMeasures, otherMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [orientedMeasures]

/-- Each of the ten measures is scale free. -/
theorem scaleFree_of_mem_tenMeasures (hM : M ∈ tenMeasures) : IsScaleFree M := by
  rcases hM with rfl | other
  exacts [dp_scaleFree, scaleFree_of_mem_otherMeasures other]

/-- **The p-value of the target alone in a two-group audit.** Suppose the target's rates lie
strictly between `0` and `1`, and the first group has the higher rate. Then for each of the ten
measures the test on the target alone has the p-value `2 / 2^m`. The reference rates are
arbitrary. -/
theorem targetAlone_exactPValue_eq [Fintype I] [DecidableEq I] [Nonempty I] (hM : M ∈ tenMeasures)
    (hq : 0 < q) {t : Fin 2 → ℝ} (inside : ∀ C, 0 < t C ∧ t C < 1) (higher : t 1 < t 0)
    (r : Fin 2 → ℝ) :
    exactPValue (Relabel (Fin 2) I) (targetStat M) (twoGroupAudit I q t r) =
      2 / 2 ^ Fintype.card I := by
  refine exactPValue_eq_two_div
    (targetStat_twoGroupAudit (scaleFree_of_mem_tenMeasures hM) hq t r) (twoGroupGap_one_sub M t) ?_
  rcases oriented_of_mem_tenMeasures hM with rising | falling
  · exact Or.inl fun s h0 h1 =>
      twoGroupGap_lt (increasing_of_mem_orientedMeasures rising) inside higher h0 h1
  · refine Or.inr fun s h0 h1 => ?_
    have lower := twoGroupGap_lt (increasing_of_mem_orientedMeasures falling) inside higher h0 h1
    rwa [twoGroupGap_neg, twoGroupGap_neg, neg_lt_neg_iff] at lower

/-- The target's rates in the shared reaction lie strictly between `0` and `1`. -/
theorem sharedTargetRates_inside (C : Fin 2) :
    0 < sharedTargetRates C ∧ sharedTargetRates C < 1 := by
  fin_cases C <;> norm_num [sharedTargetRates, sharedReferenceRates]

/-- **For the target alone the registered null does not make the test valid, for any of the ten
measures and any number `m ≥ 2` of instructions.** In the shared reaction with `m` instructions the
registered null holds, and the test rejects at level `2 / 2^m` with probability one. For `m = 1` the
statement also holds, but the level is then `1` and every test rejects. -/
theorem registeredNull_not_enough_targetAlone_family [Fintype I] [DecidableEq I] [Nonempty I]
    (hM : M ∈ tenMeasures) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    RegisteredNull P (fun _ : Ω => sharedReactionFamily I) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) I) (targetStat M)
        (sharedReactionFamily I) ≤ 2 / 2 ^ Fintype.card I) = 1 := by
  refine ⟨sharedReactionFamily_registeredNull I P, ?_⟩
  have value := targetAlone_exactPValue_eq (I := I) hM (q := 10) (by norm_num)
    sharedTargetRates_inside (by norm_num [sharedTargetRates, sharedReferenceRates])
    sharedReferenceRates
  simp only [FinDist.probOf, sharedReactionFamily_eq, value, le_refl, ite_true]
  exact P.expect_const 1

/-- **For the target alone the registered null does not make the test valid, for any of the ten
measures.** With two instructions the registered null holds, the `dp` gap of the target is `1/10`,
and the test rejects at level `1/2` with probability one. -/
theorem registeredNull_not_enough_targetAlone (hM : M ∈ tenMeasures) {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) :
    RegisteredNull P (fun _ : Ω => sharedReactionAudit) ∧
      auditGap dp (targetCounts sharedReactionAudit ()) 0 = 1 / 10 ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) (Fin 2)) (targetStat M)
        sharedReactionAudit ≤ 1 / 2) = 1 := by
  obtain ⟨null, rejects⟩ := registeredNull_not_enough_targetAlone_family (I := Fin 2) hM P
  refine ⟨null, ?_, ?_⟩
  · norm_num [auditGap, countGap, dp, totalYes, totalAnswers, yesOf, answersOf, Fin.sum_univ_two,
      targetCounts, Arr.map, sharedReactionAudit, sharedReactionFamily]
  · rwa [Fintype.card_fin, show (2 : ℝ) / 2 ^ 2 = 1 / 2 by norm_num] at rejects

end LeanInterp.DifferentialTreatment
