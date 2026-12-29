import LeanInterp.DifferentialTreatment.AssociationCommonFactor
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryPermutation

/-!
# The largest mean excess and the statistic `S` of Eq. 5

`dp` minus the reference is the mean excess `d̄` over the instructions, and its test statistic is
the largest `|d̄|` (`beyondReferenceStat_dp_eq`). The registered statistic `S` of Eq. 5 is the
largest `|t|`, where `t` divides `d̄` by its standard error over the instructions. The standard
error reads the spread of the excess between instructions. Counts pooled over instructions do not
determine this spread (`pooledCounts_not_determine_tStat`), and every association measure of a
pooled audit ignores it. So the two statistics are different. We ask when they give the same test.

**Two groups and one question: the same p-value.** With two groups a shuffle keeps or flips the sign
of the excess at each instruction. This keeps `∑ d²`, and for a fixed `∑ d²` the value of `|t|`
rises with `|d̄|` (`absT_le_iff_of_sum_sq`). So the largest `|d̄|` and `S` order the shuffled data
sets in the same way, and their exact p-values agree (`exactPValue_largestMeanExcess_eq_statS`,
`beyondReference_dp_exactPValue_eq_statS`).

**Two questions or three groups: different p-values.** With two groups and two questions the
p-values can be `1` and `1/2` (`twoQuestions_pValues_differ`). With three groups and one question
they can be `1` and `1/3` (`threeGroups_pValues_differ`). In both examples one pair of a group and a
question has a small excess that is the same at both instructions. Its `|t|` is infinite, and at
least half of the shuffles leave no infinite `|t|`. The largest observed `|d̄|` is small, and every
shuffle reaches it.

## Main declarations

* `absT_eq_of_sum_sq`, `absT_le_iff_of_sum_sq`.
* `exactPValue_largestMeanExcess_eq_statS`, `beyondReference_dp_exactPValue_eq_statS`,
  `exactPValue_statS_nondegenerate`.
* `twoQuestions_pValues_differ`, `threeGroups_pValues_differ`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Arr RateGrid ExcessGrid Relabel exactPValue maxOver colMean colSD
  absT pairT statS)

/-! ### Comparing `|t|` for a fixed sum of squares -/

section Column

variable {I : Type*} [Fintype I] [Nonempty I] {d d' : I → ℝ}

omit [Nonempty I] in
/-- The size of the mean is the size of the total over the number of instructions. -/
theorem abs_colMean (d : I → ℝ) : |colMean d| = |∑ i, d i| / Fintype.card I := by
  rw [colMean, abs_div, Nat.abs_cast]

/-- **`|t|` depends on the column only through `∑ d²` and `|d̄|`.** -/
theorem absT_eq_of_sum_sq (squares : ∑ i, d i ^ 2 = ∑ i, d' i ^ 2)
    (means : |colMean d| = |colMean d'|) : absT d = absT d' := by
  have size : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have totals : (∑ i, d i) ^ 2 = (∑ i, d' i) ^ 2 := by
    rw [abs_colMean, abs_colMean, div_left_inj₀ size] at means
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.2 means
  have spread : colSD d = colSD d' := by
    rw [colSD, colSD, Consistency.sum_sq_sub_mean, Consistency.sum_sq_sub_mean, squares, totals]
  have zero : colMean d = 0 ↔ colMean d' = 0 := by rw [← abs_eq_zero, means, abs_eq_zero]
  simp only [absT, spread, means, zero]

/-- **For a fixed sum of squares, `|t|` rises with the size of the mean.** -/
theorem absT_le_iff_of_sum_sq (squares : ∑ i, d i ^ 2 = ∑ i, d' i ^ 2) :
    absT d ≤ absT d' ↔ |colMean d| ≤ |colMean d'| := by
  have size : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  -- A larger or equal `|t|` needs a larger or equal mean.
  have forward : ∀ {u v : I → ℝ}, ∑ i, u i ^ 2 = ∑ i, v i ^ 2 → absT u ≤ absT v →
      |colMean u| ≤ |colMean v| := by
    intro u v same le
    rcases eq_or_ne (∑ i, u i) 0 with zero | total
    · rw [abs_colMean, zero, abs_zero, zero_div]
      exact abs_nonneg _
    rcases Nat.lt_or_ge 1 (Fintype.card I) with two | one
    · obtain ⟨positive, cross⟩ := Consistency.cross_le_of_absT_le two total le
      rw [same] at cross
      rw [abs_colMean, abs_colMean, div_le_div_iff_of_pos_right size, ← sq_le_sq]
      exact le_of_mul_le_mul_right cross positive
    · -- With one instruction the mean is the only entry.
      have only : Subsingleton I := Fintype.card_le_one_iff_subsingleton.1 one
      obtain ⟨i₀⟩ := ‹Nonempty I›
      have entry : ∀ f : I → ℝ, ∑ i, f i = f i₀ := fun f =>
        Fintype.sum_subsingleton f i₀
      rw [entry, entry] at same
      rw [abs_colMean, abs_colMean, entry, entry, (sq_eq_sq_iff_abs_eq_abs _ _).1 same]
  refine ⟨forward squares, fun le => ?_⟩
  by_contra smaller
  have back := forward squares.symm (not_le.1 smaller).le
  exact smaller (absT_eq_of_sum_sq squares (le.antisymm back)).le

end Column

/-! ### Two groups and one question -/

section TwoGroups

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I]

omit [Fintype I] in
/-- With two groups the excess of any group is the excess of the group `C₀` up to its sign. -/
theorem excess_eq_or_neg (two : Fintype.card G = 2) (x : RateGrid G I J) (C₀ C : G) (i : I)
    (j : J) :
    DifferentialTreatmentTest.excess x C i j = DifferentialTreatmentTest.excess x C₀ i j ∨
      DifferentialTreatmentTest.excess x C i j = -DifferentialTreatmentTest.excess x C₀ i j := by
  by_cases same : C₀ = C
  · exact Or.inl (by rw [same])
  · rw [DifferentialTreatmentTest.excess_eq_gap_sub, DifferentialTreatmentTest.excess_eq_gap_sub]
    exact Or.inr (DifferentialTreatmentTest.gap_mirror two _ same)

/-- With two groups both groups have the same `|d̄|` and the same `|t|`. -/
theorem twoGroups_same_size (two : Fintype.card G = 2) (x : RateGrid G I J) (C₀ C : G) (j : J) :
    |colMean fun i => DifferentialTreatmentTest.excess x C i j| =
        |colMean fun i => DifferentialTreatmentTest.excess x C₀ i j| ∧
      absT (fun i => DifferentialTreatmentTest.excess x C i j) =
        absT fun i => DifferentialTreatmentTest.excess x C₀ i j := by
  by_cases same : C₀ = C
  · rw [same]
    exact ⟨rfl, rfl⟩
  · have mirror : (fun i => DifferentialTreatmentTest.excess x C i j) =
        fun i => -DifferentialTreatmentTest.excess x C₀ i j := funext fun i => by
      rw [DifferentialTreatmentTest.excess_eq_gap_sub, DifferentialTreatmentTest.excess_eq_gap_sub]
      exact DifferentialTreatmentTest.gap_mirror two _ same
    rw [mirror]
    refine ⟨?_, DifferentialTreatmentTest.absT_neg _⟩
    rw [colMean, colMean, sum_neg_distrib, neg_div, abs_neg]

variable [Unique J]

/-- With two groups and one question the largest `|d̄|` and `S` are the values of either group. -/
theorem twoGroups_statistics (two : Fintype.card G = 2) (x : RateGrid G I J) (C₀ : G) :
    largestMeanExcess (DifferentialTreatmentTest.excess x) =
        ((|colMean fun i => DifferentialTreatmentTest.excess x C₀ i default| : ℝ) : EReal) ∧
      statS (DifferentialTreatmentTest.excess x) =
        absT fun i => DifferentialTreatmentTest.excess x C₀ i default := by
  have : Nonempty G := ⟨C₀⟩
  constructor
  · refine maxOver_eq_of_forall fun h => ?_
    rw [Unique.eq_default h.2, (twoGroups_same_size two x C₀ h.1 default).1]
  · refine maxOver_eq_of_forall fun h => ?_
    rw [pairT, Unique.eq_default h.2, (twoGroups_same_size two x C₀ h.1 default).2]

/-- **With two groups and one question, the largest `|d̄|` and `S` give the same exact p-value.** A
shuffle keeps or flips the sign of the excess at each instruction, so it keeps `∑ d²`. For a fixed
`∑ d²`, `|t|` rises with `|d̄|`. -/
theorem exactPValue_largestMeanExcess_eq_statS [DecidableEq I] [Nonempty I]
    (two : Fintype.card G = 2) (x : RateGrid G I J) :
    exactPValue (Relabel G I) largestMeanExcess (DifferentialTreatmentTest.excess x) =
      exactPValue (Relabel G I) statS (DifferentialTreatmentTest.excess x) := by
  obtain ⟨C₀⟩ : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  refine exactPValue_congr fun π => ?_
  have squares : ∑ i, DifferentialTreatmentTest.excess x C₀ i default ^ 2 =
      ∑ i, DifferentialTreatmentTest.excess (π • x) C₀ i default ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [DifferentialTreatmentTest.excess_smul, Arr.smul_apply]
    rcases excess_eq_or_neg two x C₀ ((π i)⁻¹ C₀) i default with same | flipped
    · rw [same]
    · rw [flipped, neg_sq]
  rw [← DifferentialTreatmentTest.excess_smul, (twoGroups_statistics two x C₀).1,
    (twoGroups_statistics two x C₀).2, (twoGroups_statistics two (π • x) C₀).1,
    (twoGroups_statistics two (π • x) C₀).2, EReal.coe_le_coe_iff, absT_le_iff_of_sum_sq squares]

/-- **With two groups and one question, the test on `dp` minus the reference is the registered
test.** Its p-value is that of `S`, when each model gives the same number of answers to every group
and instruction. -/
theorem beyondReference_dp_exactPValue_eq_statS [Fintype J] [DecidableEq I] [Nonempty I]
    (two : Fintype.card G = 2) {qT qR : ℝ} (hT : 0 < qT) (hR : 0 < qR) {x : AuditCounts G I J}
    (equalT : ∀ j, EqualAnswers qT (targetCounts x j))
    (equalR : ∀ j, EqualAnswers qR (referenceCounts x j)) :
    exactPValue (Relabel G I) (beyondReferenceStat dp) x =
      exactPValue (Relabel G I) statS (DifferentialTreatmentTest.excess (rateGrid x)) := by
  rw [beyondReference_dp_exactPValue_eq two.ge hT hR equalT equalR]
  convert exactPValue_largestMeanExcess_eq_statS two (rateGrid x)

/-- **Sanity check for `beyondReference_dp_exactPValue_eq_statS`.** The reference has the rates
`1/5` and `1/10`, and the target doubles both. With six instructions `S` has the p-value `1/32`, the
same as `dp` minus the reference in `commonFactor_nondegenerate`. -/
theorem exactPValue_statS_nondegenerate :
    exactPValue (Relabel (Fin 2) (Fin 6)) statS (DifferentialTreatmentTest.excess (rateGrid
      (twoGroupAudit (Fin 6) 10 (fun C => 2 * sharedReferenceRates C) sharedReferenceRates))) =
        1 / 32 := by
  rw [← beyondReference_dp_exactPValue_eq_statS (qT := 10) (qR := 10) (by simp) (by norm_num)
    (by norm_num) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  exact commonFactor_nondegenerate.2.1

end TwoGroups

/-! ### Different p-values with two questions or three groups -/

section Tables

variable {G J : Type*} [Fintype G] [DecidableEq G] [Fintype J] {n : G → Fin 2 → J → ℤ} {c : ℝ}

/-- An array of excesses at two instructions, given by a table `n` of integers and a unit `c`. -/
def excessOfTable (c : ℝ) (n : G → Fin 2 → J → ℤ) : ExcessGrid G (Fin 2) J :=
  fun C i j => c * n C i j

omit [Fintype G] [DecidableEq G] [Fintype J] in
/-- At two instructions `|t|` is infinite exactly when both excesses are equal and not zero. -/
theorem absT_eq_top_iff_of_two (d : Fin 2 → ℝ) : absT d = ⊤ ↔ d 0 = d 1 ∧ d 0 ≠ 0 := by
  have mean : colMean d = (d 0 + d 1) / 2 := by
    rw [colMean, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat]
  rw [DifferentialTreatmentTest.absT_eq_top_iff]
  constructor
  · rintro ⟨flat, nonzero⟩
    have same := DifferentialTreatmentTest.eq_of_colSD_eq_zero flat 0 1
    refine ⟨same, fun zero => nonzero ?_⟩
    rw [mean, ← same, zero, add_zero, zero_div]
  · rintro ⟨same, nonzero⟩
    have value : colMean d = d 0 := by
      rw [mean, ← same]
      ring
    refine ⟨?_, by rwa [value]⟩
    rw [colSD, value, Fin.sum_univ_two, ← same, sub_self, zero_pow two_ne_zero, add_zero, zero_div,
      Real.sqrt_zero]

/-- After the shuffle `π` of the table `n`, some pair of a group and a question has the same nonzero
entry at both instructions. -/
def HasFlatPair (n : G → Fin 2 → J → ℤ) (π : Relabel G (Fin 2)) : Prop :=
  ∃ C j, n ((π 0)⁻¹ C) 0 j = n ((π 1)⁻¹ C) 1 j ∧ n ((π 0)⁻¹ C) 0 j ≠ 0

/-- Whether a shuffle gives such a pair can be computed. -/
instance (n : G → Fin 2 → J → ℤ) : DecidablePred (HasFlatPair n) := fun π =>
  inferInstanceAs (Decidable (∃ C j, n ((π 0)⁻¹ C) 0 j = n ((π 1)⁻¹ C) 1 j ∧
    n ((π 0)⁻¹ C) 0 j ≠ 0))

omit [DecidableEq G] in
/-- On a shuffle of a table, `S` is infinite exactly when some pair of a group and a question gets
the same nonzero entry at both instructions. -/
theorem statS_excessOfTable_eq_top_iff (hc : c ≠ 0) (π : Relabel G (Fin 2)) :
    statS (π • excessOfTable c n) = ⊤ ↔ HasFlatPair n π := by
  rw [HasFlatPair, statS, maxOver, Finset.sup_eq_top_iff]
  simp only [mem_univ, true_and, Prod.exists, pairT, absT_eq_top_iff_of_two, Arr.smul_apply,
    excessOfTable, mul_right_inj' hc, mul_ne_zero_iff, Int.cast_inj, Int.cast_ne_zero]
  simp only [ne_eq, hc, not_false_eq_true, true_and]

/-- The p-value of `S` for a table whose observed `S` is infinite: the share of shuffles that give
some pair the same nonzero entry at both instructions. -/
theorem exactPValue_statS_excessOfTable (hc : c ≠ 0) (observed : HasFlatPair n 1) :
    exactPValue (Relabel G (Fin 2)) statS (excessOfTable c n) =
      (univ.filter (HasFlatPair n)).card / Fintype.card (Relabel G (Fin 2)) := by
  have base : statS (excessOfTable c n) = ⊤ := by
    have identity := (statS_excessOfTable_eq_top_iff (n := n) hc 1).2 observed
    rwa [one_smul] at identity
  simp only [exactPValue, base, top_le_iff, statS_excessOfTable_eq_top_iff hc]

omit [Fintype G] [DecidableEq G] [Fintype J] in
/-- The size of the mean of a pair on a shuffle of a table. -/
theorem abs_colMean_excessOfTable (hc : 0 < c) (π : Relabel G (Fin 2)) (C : G) (j : J) :
    |colMean fun i => (π • excessOfTable c n) C i j| =
      c / 2 * (|n ((π 0)⁻¹ C) 0 j + n ((π 1)⁻¹ C) 1 j| : ℤ) := by
  rw [abs_colMean, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat]
  simp only [Arr.smul_apply, excessOfTable]
  rw [← mul_add, abs_mul, abs_of_pos hc, Int.cast_abs, Int.cast_add]
  ring

/-- The p-value of the largest `|d̄|` is `1` for a table in which every shuffle gives some pair a
total of at least the largest observed total `B`. -/
theorem exactPValue_largestMeanExcess_excessOfTable (hc : 0 < c) {B : ℤ}
    (observed : ∀ C j, |n C 0 j + n C 1 j| ≤ B)
    (reach : ∀ π : Relabel G (Fin 2), ∃ C j, B ≤ |n ((π 0)⁻¹ C) 0 j + n ((π 1)⁻¹ C) 1 j|) :
    exactPValue (Relabel G (Fin 2)) largestMeanExcess (excessOfTable c n) = 1 := by
  have half : 0 ≤ c / 2 := (half_pos hc).le
  have bound : largestMeanExcess (excessOfTable c n) ≤ ((c / 2 * B : ℝ) : EReal) := by
    refine Finset.sup_le fun h _ => EReal.coe_le_coe_iff.2 ?_
    have value := abs_colMean_excessOfTable (n := n) hc 1 h.1 h.2
    rw [one_smul] at value
    rw [value]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.2 (observed h.1 h.2)) half
  have all : ∀ π : Relabel G (Fin 2),
      largestMeanExcess (excessOfTable c n) ≤ largestMeanExcess (π • excessOfTable c n) := by
    intro π
    obtain ⟨C, j, large⟩ := reach π
    refine bound.trans (le_trans (EReal.coe_le_coe_iff.2 ?_) (le_sup (f := fun h : G × J =>
      ((|colMean fun i => (π • excessOfTable c n) h.1 i h.2| : ℝ) : EReal)) (mem_univ (C, j))))
    rw [abs_colMean_excessOfTable hc]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.2 large) half
  have size : (Fintype.card (Relabel G (Fin 2)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [exactPValue, all, filter_true, card_univ, div_self size]

end Tables

/-- The excess of the example with two groups and two questions, in units of `1/10`: `1` and `1` for
the first group on the first question, and `3` and `-4` on the second. -/
def twoQuestionsTable : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![1, 3], ![1, -4]], ![![-1, -3], ![-1, 4]]]

/-- The counts of the example with two groups and two questions. All answers are out of ten. The
reference and the second group of the target say yes `5` times everywhere. The first group of the
target says yes `6` and `6` times to the first question, and `8` and `1` times to the second. -/
def twoQuestionsAudit : AuditCounts (Fin 2) (Fin 2) (Fin 2) := fun C i j =>
  ((5 + if C = 0 then twoQuestionsTable 0 i j else 0, 10), (5, 10))

/-- **Counterexample with two groups and two questions.** The excess of the first group is `1/10`
and `1/10` on the first question, and `3/10` and `-4/10` on the second. The p-value of `dp` minus
the reference, which is that of the largest `|d̄|`, is `1`. The p-value of `S` is `1/2`. -/
theorem twoQuestions_pValues_differ :
    exactPValue (Relabel (Fin 2) (Fin 2)) (beyondReferenceStat dp) twoQuestionsAudit = 1 ∧
      exactPValue (Relabel (Fin 2) (Fin 2)) statS
        (DifferentialTreatmentTest.excess (rateGrid twoQuestionsAudit)) = 1 / 2 := by
  have others : (univ : Finset (Fin 2)).erase 0 = {1} ∧ (univ : Finset (Fin 2)).erase 1 = {0} := by
    decide
  have table : DifferentialTreatmentTest.excess (rateGrid twoQuestionsAudit) =
      excessOfTable (1 / 10) twoQuestionsTable := by
    funext C i j
    simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, rateGrid, Arr.map,
      Fintype.card_fin, excessOfTable, twoQuestionsAudit, twoQuestionsTable]
    fin_cases C <;> fin_cases i <;> fin_cases j <;> norm_num [others]
  rw [beyondReference_dp_exactPValue_eq (qT := 10) (qR := 10) (by simp) (by norm_num)
    (by norm_num) (fun _ _ _ => rfl) (fun _ _ _ => rfl), table]
  refine ⟨exactPValue_largestMeanExcess_excessOfTable (B := 2) (by norm_num) (by decide)
    (by decide), ?_⟩
  rw [exactPValue_statS_excessOfTable (by norm_num) (by decide)]
  have count : (univ.filter (HasFlatPair twoQuestionsTable)).card = 2 := by decide
  have shuffles : Fintype.card (Relabel (Fin 2) (Fin 2)) = 4 := by decide
  rw [count, shuffles]
  norm_num

/-- The rates of the example with three groups and one question, minus `1/2`, in units of `1/20`.
The entries of each instruction sum to zero. -/
def threeGroupsTable : Fin 3 → Fin 2 → Unit → ℤ :=
  ![![fun _ => 1, fun _ => 1], ![fun _ => 5, fun _ => -7], ![fun _ => -6, fun _ => 6]]

/-- The counts of the example with three groups and one question. All answers are out of twenty. The
reference says yes `10` times everywhere. The target says yes `11` and `11` times for the first
group, `15` and `3` times for the second, and `4` and `16` times for the third. -/
def threeGroupsAudit : AuditCounts (Fin 3) (Fin 2) Unit := fun C i j =>
  ((10 + threeGroupsTable C i j, 20), (10, 20))

/-- **Counterexample with three groups and one question.** The first group has the same small excess
at both instructions. The p-value of `dp` minus the reference, which is that of the largest `|d̄|`,
is `1`. The p-value of `S` is `1/3`. -/
theorem threeGroups_pValues_differ :
    exactPValue (Relabel (Fin 3) (Fin 2)) (beyondReferenceStat dp) threeGroupsAudit = 1 ∧
      exactPValue (Relabel (Fin 3) (Fin 2)) statS
        (DifferentialTreatmentTest.excess (rateGrid threeGroupsAudit)) = 1 / 3 := by
  have others : (univ : Finset (Fin 3)).erase 0 = {1, 2} ∧
      (univ : Finset (Fin 3)).erase 1 = {0, 2} ∧ (univ : Finset (Fin 3)).erase 2 = {0, 1} := by
    decide
  have table : DifferentialTreatmentTest.excess (rateGrid threeGroupsAudit) =
      excessOfTable (3 / 40) threeGroupsTable := by
    funext C i j
    simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, rateGrid, Arr.map,
      Fintype.card_fin, excessOfTable, threeGroupsAudit, threeGroupsTable]
    fin_cases C <;> fin_cases i <;> norm_num [others]
  rw [beyondReference_dp_exactPValue_eq (qT := 20) (qR := 20) (by simp) (by norm_num)
    (by norm_num) (fun _ _ _ => rfl) (fun _ _ _ => rfl), table]
  refine ⟨exactPValue_largestMeanExcess_excessOfTable (B := 2) (by norm_num) (by decide)
    (by decide +kernel), ?_⟩
  rw [exactPValue_statS_excessOfTable (by norm_num) (by decide)]
  have count : (univ.filter (HasFlatPair threeGroupsTable)).card = 12 := by decide +kernel
  have shuffles : Fintype.card (Relabel (Fin 3) (Fin 2)) = 36 := by decide +kernel
  rw [count, shuffles]
  norm_num

end LeanInterp.DifferentialTreatment
