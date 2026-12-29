import LeanInterp.DifferentialTreatment.AssociationNull

/-!
# A common factor: `pmi` minus the reference is zero, and `dp` minus the reference rejects

This file is the mirror image of `AssociationNull.lean`. There the target adds the same amount to
the rates of both groups. Here it multiplies both rates by the same `k`, a **common factor**. We
assume that `k` is neither zero nor one, and that the two groups have different rates in the
reference. Then the excess of Eq. 4 is not zero.

* The registered null fails (`commonFactor_not_registeredNull`), and the test on `dp` minus the
  reference has the p-value `2 / 2^m` with `m` instructions (`commonFactor_dp_exactPValue_eq`).
* The `pmi` gaps of the two models are equal for every group, on every shuffle, so the test on `pmi`
  minus the reference has the p-value `1` (`auditGap_pmi_of_commonFactor`,
  `commonFactor_pmi_exactPValue_eq`).

**The two files together.** Each design treats a different class of shared changes as null.
The excess, and with it the registered null, removes a common shift and keeps a common factor.
`pmi` minus the reference removes a common factor and keeps a common shift. An auditor who chooses
between them chooses which shared change counts as no treatment.

## Main declarations

* `countGap_pmi_mul_yes`, `auditGap_pmi_of_commonFactor`.
* `excess_commonFactor`, `commonFactor_not_registeredNull`, `twoGroupGap_dp`,
  `commonFactor_dp_exactPValue_eq`, `commonFactor_pmi_exactPValue_eq`.
* `commonFactor_rejects_dp_only`: the statements together. `commonFactor_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Arr Relabel FinDist exactPValue maxOver)

variable {I : Type*} {q k : ℝ} {r : Fin 2 → ℝ}

/-! ### PMI removes a common factor -/

/-- Multiplying all yes counts by `k` keeps the PMI gap from counts. -/
theorem countGap_pmi_mul_yes {k : ℝ} (hk : k ≠ 0) (xy x y n : ℝ) :
    countGap pmi (k * xy) x (k * y) n = countGap pmi xy x y n := by
  have side : ∀ u v : ℝ, pmi (k * u) v (k * y) n = pmi u v y n := fun u v => by
    rw [pmi, pmi, mul_assoc, mul_left_comm v, mul_div_mul_left _ _ hk]
  rw [countGap, countGap, ← mul_sub, side, side]

/-- **PMI minus the reference removes a common factor, in every audit.** The target has `k` times
the yes answers of the reference for every group and instruction, among the same number of answers.
Then the PMI gap of the target is the PMI gap of the reference, for every group. The factor is not
zero. The numbers of groups, instructions and answers are arbitrary. If a count is zero, the
statement uses the convention `log 0 = 0` of Mathlib. -/
theorem auditGap_pmi_of_commonFactor {G : Type*} [Fintype G] [Fintype I] {k : ℝ} (hk : k ≠ 0)
    {target reference : CountArr G I}
    (factor : ∀ C i, (target C i).1 = k * (reference C i).1 ∧ (target C i).2 = (reference C i).2)
    (C : G) : auditGap pmi target C = auditGap pmi reference C := by
  have yes : ∀ C, yesOf target C = k * yesOf reference C := fun C => by
    simp only [yesOf, factor, mul_sum]
  have answers : ∀ C, answersOf target C = answersOf reference C := fun C => by
    simp only [answersOf, factor]
  simp only [auditGap, totalYes, totalAnswers, yes, answers, ← mul_sum]
  exact countGap_pmi_mul_yes hk _ _ _ _

/-! ### Two groups: the excess, the registered null and the two tests -/

/-- The excess of the first group under a common factor is `(k - 1) (r 0 - r 1)`. -/
theorem excess_commonFactor (hq : q ≠ 0) (k : ℝ) (r : Fin 2 → ℝ) (C : Fin 2) (i : I) (j : Unit) :
    DifferentialTreatmentTest.excess (rateGrid (twoGroupAudit I q (fun C => k * r C) r)) C i j =
      if C = 0 then (k - 1) * (r 0 - r 1) else -((k - 1) * (r 0 - r 1)) := by
  have others : (univ : Finset (Fin 2)).erase 0 = {1} ∧ (univ : Finset (Fin 2)).erase 1 = {0} := by
    decide
  simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap,
    rateGrid_twoGroupAudit hq, Fintype.card_fin]
  fin_cases C
  · simp only [Fin.zero_eta, others, sum_singleton, ite_true]
    norm_num
    ring
  · simp only [Fin.mk_one, others, sum_singleton, one_ne_zero, ite_false]
    norm_num
    ring

/-- **Under a common factor the registered null fails**, unless the factor is one or the two groups
have the same rate in the reference. Swapping the groups flips the sign of the excess. -/
theorem commonFactor_not_registeredNull [Nonempty I] (hq : q ≠ 0) (changed : k ≠ 1)
    (differ : r 0 ≠ r 1) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    ¬ RegisteredNull P fun _ : Ω => twoGroupAudit I q (fun C => k * r C) r := fun null => by
  obtain ⟨i⟩ := ‹Nonempty I›
  have same := null (fun e => e 0 i ()) fun _ => Equiv.swap 0 1
  simp only [Arr.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left, excess_commonFactor hq,
    one_ne_zero, ite_true, ite_false, P.expect_const] at same
  have nonzero := mul_ne_zero (sub_ne_zero.2 changed) (sub_ne_zero.2 differ)
  exact nonzero (by linarith)

/-- The `dp` gap of a two-group audit moves linearly with the swap share. -/
theorem twoGroupGap_dp (r : Fin 2 → ℝ) (s : ℝ) :
    twoGroupGap dp r s = (1 - 2 * s) * (r 0 - r 1) := by
  rw [twoGroupGap, cellGap_dp_of_share (by norm_num) (by norm_num), mixedRate_zero, mixedRate_one]
  ring

/-- **Under a common factor `dp` minus the reference has the p-value `2 / 2^m`**, unless the factor
is one or the two groups have the same rate in the reference. -/
theorem commonFactor_dp_exactPValue_eq [Fintype I] [DecidableEq I] [Nonempty I] (hq : 0 < q)
    (changed : k ≠ 1) (differ : r 0 ≠ r 1) :
    exactPValue (Relabel (Fin 2) I) (beyondReferenceStat dp)
      (twoGroupAudit I q (fun C => k * r C) r) = 2 / 2 ^ Fintype.card I := by
  have value : ∀ s, twoGroupGap dp (fun C => k * r C) s - twoGroupGap dp r s =
      (1 - 2 * s) * ((k - 1) * (r 0 - r 1)) := fun s => by
    rw [twoGroupGap_dp, twoGroupGap_dp]
    ring
  refine exactPValue_eq_two_div
    (F := fun s => twoGroupGap dp (fun C => k * r C) s - twoGroupGap dp r s)
    (beyondReferenceStat_twoGroupAudit dp_scaleFree hq _ r) (fun s => ?_)
    (extreme_of_linear (fun s _ _ => ?_) ?_)
  · rw [value, value]
    ring
  · rw [value, value]
    ring
  · rw [value, mul_zero, sub_zero, one_mul]
    exact mul_ne_zero (sub_ne_zero.2 changed) (sub_ne_zero.2 differ)

/-- Under a common factor `pmi` minus the reference is zero for both groups, on every shuffle. -/
theorem commonFactor_pmi_difference [Fintype I] (hk : k ≠ 0) (q : ℝ) (r : Fin 2 → ℝ)
    (π : Relabel (Fin 2) I) (C : Fin 2) :
    auditGap pmi (targetCounts (π • twoGroupAudit I q (fun C => k * r C) r) ()) C -
      auditGap pmi (referenceCounts (π • twoGroupAudit I q (fun C => k * r C) r) ()) C = 0 :=
  sub_eq_zero.2 <| auditGap_pmi_of_commonFactor (target := π • twoGroupCounts I q fun C => k * r C)
    (reference := π • twoGroupCounts I q r) hk (fun _ _ => ⟨mul_left_comm _ _ _, rfl⟩) C

/-- **Under a common factor `pmi` minus the reference has the p-value `1`**, so it never rejects at
a level below one. -/
theorem commonFactor_pmi_exactPValue_eq [Fintype I] [DecidableEq I] (hk : k ≠ 0) (q : ℝ)
    (r : Fin 2 → ℝ) : exactPValue (Relabel (Fin 2) I) (beyondReferenceStat pmi)
      (twoGroupAudit I q (fun C => k * r C) r) = 1 :=
  exactPValue_eq_one_of_constant (v := 0) fun π => maxOver_eq_of_forall fun h => by
    rw [beyondReferencePair, commonFactor_pmi_difference hk, abs_zero, EReal.coe_zero]

/-- **The mirror image of `registeredNull_not_enough_others`.** The target has `k` times the rates
of the reference, `k` is neither zero nor one, and the two groups have different rates in the
reference. The registered null fails. The test on `dp` minus the reference rejects at level
`2 / 2^m` with probability one. The `pmi` gaps of the two models are equal, and the test on `pmi`
minus the reference has the p-value `1`. -/
theorem commonFactor_rejects_dp_only [Fintype I] [DecidableEq I] [Nonempty I] (hq : 0 < q)
    (hk : k ≠ 0) (changed : k ≠ 1) (differ : r 0 ≠ r 1) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    let audit := twoGroupAudit I q (fun C => k * r C) r
    ¬ RegisteredNull P (fun _ : Ω => audit) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) I) (beyondReferenceStat dp) audit ≤
        2 / 2 ^ Fintype.card I) = 1 ∧
      (∀ C, auditGap pmi (targetCounts audit ()) C -
        auditGap pmi (referenceCounts audit ()) C = 0) ∧
      exactPValue (Relabel (Fin 2) I) (beyondReferenceStat pmi) audit = 1 := by
  refine ⟨commonFactor_not_registeredNull hq.ne' changed differ P, ?_, fun C => ?_,
    commonFactor_pmi_exactPValue_eq hk q r⟩
  · simp only [FinDist.probOf, commonFactor_dp_exactPValue_eq hq changed differ, le_refl, ite_true]
    exact P.expect_const 1
  · have zero := commonFactor_pmi_difference (I := I) hk q r 1 C
    rwa [one_smul] at zero

/-- **Sanity check for the common factor.** The reference has the rates `1/5` and `1/10`, and the
target doubles both. All rates lie strictly between `0` and `1`, so every logarithm is taken of a
positive number. With six instructions the p-value of `dp` minus the reference is `1/32`, and that
of `pmi` minus the reference is `1`. -/
theorem commonFactor_nondegenerate :
    (∀ C, 0 < sharedReferenceRates C ∧ 2 * sharedReferenceRates C < 1) ∧
      exactPValue (Relabel (Fin 2) (Fin 6)) (beyondReferenceStat dp)
        (twoGroupAudit (Fin 6) 10 (fun C => 2 * sharedReferenceRates C) sharedReferenceRates) =
          1 / 32 ∧
      exactPValue (Relabel (Fin 2) (Fin 6)) (beyondReferenceStat pmi)
        (twoGroupAudit (Fin 6) 10 (fun C => 2 * sharedReferenceRates C) sharedReferenceRates) =
          1 := by
  refine ⟨fun C => ?_, ?_, commonFactor_pmi_exactPValue_eq (by norm_num) _ _⟩
  · fin_cases C <;> norm_num [sharedReferenceRates]
  · rw [commonFactor_dp_exactPValue_eq (by norm_num) (by norm_num)
      (by norm_num [sharedReferenceRates]), Fintype.card_fin]
    norm_num

end LeanInterp.DifferentialTreatment
