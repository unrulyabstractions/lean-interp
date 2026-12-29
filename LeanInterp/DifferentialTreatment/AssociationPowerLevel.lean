import LeanInterp.DifferentialTreatment.AssociationMeanExcess
import LeanInterp.DifferentialTreatment.AssociationPowerRegions

/-!
# The region that a level of the shuffle test flags (Figure 1 of the CDT draft)

The draft sets its detection threshold on the p-value of the registered test. The draft draws random
shuffles of the group labels. We use the exact version, which compares the statistic `S`, the
largest `|t|`, with its value on every shuffle. For one data set, a level of the p-value acts like a
cutoff on `|t|` (`pValue_le_iff_targetGap_outside` in `AssociationPowerRegions.lean`). The cutoff
comes from the shuffles of the same data, so it can change when the target moves. This file asks
which positions of a moving target a level flags. It answers this for two groups and the smallest
possible level.

**Setting.** There are two groups, one behavior question and `m ≥ 2` instructions. The excess of the
first group at an instruction is its yes rate minus that of the second group in the target, minus
the same difference in the reference. The second group has the negative excess. A shuffle keeps or
flips the sign of the excess at each instruction. So the smallest possible p-value is `2 / 2^m`.

**The smallest level** (`level_iff_oneSign`). The p-value is at most `2 / 2^m` exactly when the
excess has the same strict sign at every instruction.

**A moving target** (`level_moveGroup_iff`). Move the target's rate for the first group by `g` at
every instruction. The test at the level `2 / 2^m` does not flag the target exactly when `g` lies
between minus the largest and minus the smallest excess, end points included.

**The interval need not be centered at the reference** (`level_region_not_centered`). The interval
of `g` above is centered at minus the midpoint of the smallest and the largest excess. The mean
excess is zero when `g` is minus the mean excess of the unmoved target. The mean and the midpoint
can differ. Then the mean gaps that the test does not flag are not centered at the reference's mean
gap. We give an example with three instructions. Two targets have mean gaps at the same distance
from the reference's, one above and one below. The test at the level `1/4` flags the first and does
not flag the second.

A threshold on `|t|` behaves differently. Its interval is centered at the reference's mean gap for
every such move (`reject_moveGroup_iff`).

## Main declarations

* `excess_shuffle`, `statS_shuffle_iff`, `pairPValue_eq`.
* `level_iff_oneSign`, `level_moveGroup_iff`.
* `offCenterRates`, `offCenter_positions`, `level_region_not_centered`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (RateGrid Relabel Arr exactPValue adjExactP statS pairT swapSign
  colMean)

/-! ### Signs -/

section Signs

variable {I : Type*} [Fintype I] {d s : I → ℝ}

/-- Take positive numbers and give each a sign. If both signs occur, the absolute value of the sum
is below the sum of the numbers. -/
theorem abs_sum_signs_lt (positive : ∀ i, 0 < d i) (signs : ∀ i, s i = 1 ∨ s i = -1)
    (plus : ∃ i, s i = 1) (minus : ∃ i, s i = -1) : |∑ i, s i * d i| < ∑ i, d i := by
  obtain ⟨i, hi⟩ := plus
  obtain ⟨k, hk⟩ := minus
  rw [abs_lt, ← sum_neg_distrib]
  constructor
  · refine sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ _, by rw [hi]; linarith [positive i]⟩
    rcases signs l with h | h <;> rw [h] <;> linarith [positive l]
  · refine sum_lt_sum (fun l _ => ?_) ⟨k, mem_univ _, by rw [hk]; linarith [positive k]⟩
    rcases signs l with h | h <;> rw [h] <;> linarith [positive l]

end Signs

section TwoGroups

variable {I : Type*} [Fintype I]

/-- The sign of a permutation of two groups is `1` or `-1`. -/
theorem swapSign_eq (σ : Equiv.Perm (Fin 2)) : swapSign σ = 1 ∨ swapSign σ = -1 := by
  rw [swapSign]
  split_ifs <;> simp

/-! ### Shuffles of two groups -/

omit [Fintype I] in
/-- **A shuffle flips signs.** With two groups, a shuffle multiplies the excess of the first group
at each instruction by the sign of its permutation. -/
theorem excess_shuffle (x : RateGrid (Fin 2) I Unit) (π : Relabel (Fin 2) I) (i : I) :
    DifferentialTreatmentTest.excess (π • x) 0 i () =
      swapSign (π i) * DifferentialTreatmentTest.excess x 0 i () := by
  rw [DifferentialTreatmentTest.excess_smul, Arr.smul_apply]
  by_cases keep : π i = 1
  · simp [keep, swapSign]
  · rw [DifferentialTreatmentTest.perm_fin_two_eq_swap (π i) keep]
    simp only [swapSign, Equiv.swap_inv, Equiv.swap_apply_left]
    rw [auditExcess_mirror (Fintype.card_fin 2) x (C₀ := 0) (C := 1) (by decide)]
    simp

variable [Nonempty I]

/-- **A shuffle reaches the observed statistic** exactly when the absolute sum of the shuffled
excess of the first group is at least that of its observed excess. -/
theorem statS_shuffle_iff (x : RateGrid (Fin 2) I Unit) (π : Relabel (Fin 2) I) :
    statS (DifferentialTreatmentTest.excess x) ≤
        statS (π • DifferentialTreatmentTest.excess x) ↔
      |∑ i, DifferentialTreatmentTest.excess x 0 i ()| ≤
        |∑ i, swapSign (π i) * DifferentialTreatmentTest.excess x 0 i ()| := by
  have squares : ∑ i, DifferentialTreatmentTest.excess x 0 i () ^ 2 =
      ∑ i, DifferentialTreatmentTest.excess (π • x) 0 i () ^ 2 :=
    sum_congr rfl fun i _ => by
      rw [excess_shuffle]
      rcases swapSign_eq (π i) with h | h <;> rw [h] <;> ring
  have size : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  rw [← DifferentialTreatmentTest.excess_smul,
    (twoGroups_statistics (Fintype.card_fin 2) x 0).2,
    (twoGroups_statistics (Fintype.card_fin 2) (π • x) 0).2]
  refine (absT_le_iff_of_sum_sq squares).trans ?_
  rw [abs_colMean, abs_colMean, div_le_div_iff_of_pos_right size]
  simp only [excess_shuffle]

variable [DecidableEq I]

omit [Nonempty I] in
/-- With two groups and one question, each group's p-value is the p-value of the test on `S`. -/
theorem pairPValue_eq (x : RateGrid (Fin 2) I Unit) (C : Fin 2) :
    adjExactP (Relabel (Fin 2) I) pairT (C, ()) (DifferentialTreatmentTest.excess x) =
      exactPValue (Relabel (Fin 2) I) statS (DifferentialTreatmentTest.excess x) := by
  have same : pairT (C, ()) (DifferentialTreatmentTest.excess x) =
      statS (DifferentialTreatmentTest.excess x) :=
    (twoGroups_statistics (Fintype.card_fin 2) x C).2.symm
  rw [adjExactP, exactPValue, same]
  rfl

/-! ### The smallest level -/

omit [Nonempty I] in
/-- **The smallest level asks for one sign.** Two groups, one question and `m ≥ 2` instructions. The
exact p-value of the registered test is at most `2 / 2^m` exactly when the excess of the first group
is positive at every instruction or negative at every instruction. -/
theorem level_iff_oneSign [Nontrivial I] (x : RateGrid (Fin 2) I Unit) :
    exactPValue (Relabel (Fin 2) I) statS (DifferentialTreatmentTest.excess x) ≤
        2 / 2 ^ Fintype.card I ↔
      (∀ i, 0 < DifferentialTreatmentTest.excess x 0 i ()) ∨
        ∀ i, DifferentialTreatmentTest.excess x 0 i () < 0 := by
  set d : I → ℝ := fun i => DifferentialTreatmentTest.excess x 0 i ()
  -- The shuffles that do the same at every instruction. There are two of them.
  set constants : Finset (Relabel (Fin 2) I) := {π | ∀ i i', π i = π i'}
  have two : #constants = 2 := DifferentialTreatmentTest.card_constProfiles.trans (by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl)
  set reaching : Finset (Relabel (Fin 2) I) := {π | statS (DifferentialTreatmentTest.excess x) ≤
    statS (π • DifferentialTreatmentTest.excess x)}
  have mem : ∀ π, π ∈ reaching ↔ |∑ i, d i| ≤ |∑ i, swapSign (π i) * d i| := fun π => by
    simp only [reaching, mem_filter, mem_univ, true_and, statS_shuffle_iff, d]
  have total : (Fintype.card (Relabel (Fin 2) I) : ℝ) = 2 ^ Fintype.card I := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have count : exactPValue (Relabel (Fin 2) I) statS (DifferentialTreatmentTest.excess x) ≤
      2 / 2 ^ Fintype.card I ↔ #reaching ≤ 2 := by
    rw [exactPValue, total, div_le_div_iff_of_pos_right (by positivity)]
    exact Nat.cast_le_ofNat
  rw [count]
  constructor
  · -- Without one strict sign, flipping one instruction keeps the absolute sum or raises it.
    contrapose!
    rintro ⟨⟨i, low⟩, ⟨k, high⟩⟩
    have flip : ∃ l, |∑ i, d i| ≤ |∑ i, d i - 2 * d l| := by
      rcases le_total 0 (∑ i, d i) with up | down
      · exact ⟨i, by rw [abs_of_nonneg up]; exact le_trans (by linarith) (le_abs_self _)⟩
      · exact ⟨k, by rw [abs_of_nonpos down]; exact le_trans (by linarith) (neg_le_abs _)⟩
    obtain ⟨l, larger⟩ := flip
    set one : Relabel (Fin 2) I := Function.update 1 l (Equiv.swap 0 1)
    have sum : ∑ i, swapSign (one i) * d i = ∑ i, d i - 2 * d l := by
      have term : ∀ i, swapSign (one i) * d i = d i - if i = l then 2 * d l else 0 := fun i => by
        by_cases here : i = l
        · subst here
          have : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
          simp only [one, Function.update_self, swapSign, this, ↓reduceIte]
          ring
        · simp [one, here, swapSign]
      simp only [term, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    refine two.symm.trans_lt (card_lt_card ⟨fun π constant => (mem π).2 ?_, fun sub => ?_⟩)
    · have same := (mem_filter.1 constant).2
      have pull : ∑ i, swapSign (π i) * d i = swapSign (π l) * ∑ i, d i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [same i l]
      rw [pull, abs_mul]
      rcases swapSign_eq (π l) with h | h <;> rw [h] <;> simp
    · have constant := (mem_filter.1 (sub ((mem one).2 (by rwa [sum])))).2
      obtain ⟨k, other⟩ := exists_ne l
      have := constant l k
      simp only [one, Function.update_self, Function.update_of_ne other, Pi.one_apply] at this
      exact absurd this (by decide)
  · -- With one strict sign, only the shuffles that do the same everywhere reach the sum.
    intro oneSign
    refine (card_le_card fun π reach => mem_filter.2 ⟨mem_univ _, ?_⟩).trans two.le
    rw [mem] at reach
    by_contra varies
    push Not at varies
    obtain ⟨i, k, differ⟩ := varies
    have signs : swapSign (π i) ≠ swapSign (π k) := fun same =>
      differ (DifferentialTreatmentTest.swapSign_injective same)
    have plus : ∃ i, swapSign (π i) = 1 := by
      rcases swapSign_eq (π i) with h | h
      · exact ⟨i, h⟩
      · exact ⟨k, (swapSign_eq (π k)).resolve_right fun h' => signs (h.trans h'.symm)⟩
    have minus : ∃ i, swapSign (π i) = -1 := by
      rcases swapSign_eq (π i) with h | h
      · exact ⟨k, (swapSign_eq (π k)).resolve_left fun h' => signs (h.trans h'.symm)⟩
      · exact ⟨i, h⟩
    rcases oneSign with positive | negative
    · exact ((abs_sum_signs_lt positive (fun i => swapSign_eq (π i)) plus minus).trans_le
        (le_abs_self _)).not_ge reach
    · have strict := abs_sum_signs_lt (d := fun i => -d i) (fun i => neg_pos.2 (negative i))
        (fun i => swapSign_eq (π i)) plus minus
      simp only [mul_neg, sum_neg_distrib, abs_neg] at strict
      exact (strict.trans_le (neg_le_abs _)).not_ge reach

omit [Nonempty I] in
/-- **A moving target at the smallest level.** Two groups, one question and `m ≥ 2` instructions.
Move the target's rate for the first group by `g` at every instruction. The p-value stays above
`2 / 2^m` exactly when some excess plus `g` is at most zero and some excess plus `g` is at least
zero. So `g` lies between minus the largest and minus the smallest excess, end points included. -/
theorem level_moveGroup_iff [Nontrivial I] (x : RateGrid (Fin 2) I Unit) (g : ℝ) :
    ¬exactPValue (Relabel (Fin 2) I) statS
        (DifferentialTreatmentTest.excess (moveGroup x 0 g)) ≤ 2 / 2 ^ Fintype.card I ↔
      (∃ i, DifferentialTreatmentTest.excess x 0 i () + g ≤ 0) ∧
        ∃ i, 0 ≤ DifferentialTreatmentTest.excess x 0 i () + g := by
  have moved : ∀ i, DifferentialTreatmentTest.excess (moveGroup x 0 g) 0 i () =
      DifferentialTreatmentTest.excess x 0 i () + g := congrFun (excessColumn_moveGroup x 0 () g)
  rw [level_iff_oneSign, not_or]
  simp only [moved, not_forall, not_lt]

end TwoGroups

/-! ### An interval that is not centered at the reference -/

/-- The rates of an **off-center example**: two groups, three instructions and one question. The
target has the rates `11/20`, `11/20` and `17/20` for the first group. All other rates are `1/2`. -/
noncomputable def offCenterRates : RateGrid (Fin 2) (Fin 3) Unit := fun C i _ =>
  (if C = 0 then ![11 / 20, 11 / 20, 17 / 20] i else 1 / 2, 1 / 2)

/-- **Two positions of one target, at the same distance from the reference.** The unmoved target of
`offCenterRates` has a mean gap `3/20` above the reference's, and the test at the level `1/4` flags
it. Move the target's rate for the first group by `-3/10` at every instruction. The mean gap is then
`3/20` below the reference's, and the test does not flag it. All rates lie between `0` and `1`. -/
theorem offCenter_positions :
    (∀ g ∈ ({0, -3 / 10} : Set ℝ), ∀ C i, 0 ≤ (moveGroup offCenterRates 0 g C i ()).1 ∧
        (moveGroup offCenterRates 0 g C i ()).1 ≤ 1) ∧
      targetMeanGap (moveGroup offCenterRates 0 0) 0 () =
        referenceMeanGap offCenterRates 0 () + 3 / 20 ∧
      targetMeanGap (moveGroup offCenterRates 0 (-3 / 10)) 0 () =
        referenceMeanGap offCenterRates 0 () - 3 / 20 ∧
      exactPValue (Relabel (Fin 2) (Fin 3)) statS
        (DifferentialTreatmentTest.excess (moveGroup offCenterRates 0 0)) ≤ 1 / 4 ∧
      ¬exactPValue (Relabel (Fin 2) (Fin 3)) statS
        (DifferentialTreatmentTest.excess (moveGroup offCenterRates 0 (-3 / 10))) ≤ 1 / 4 := by
  have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have reference : referenceMeanGap offCenterRates 0 () = 0 := by
    simp only [referenceMeanGap, colMean, DifferentialTreatmentTest.gap, others, sum_singleton,
      Fintype.card_fin, offCenterRates]
    norm_num
  have target : ∀ g, targetMeanGap (moveGroup offCenterRates 0 g) 0 () = 3 / 20 + g := fun g => by
    simp only [targetMeanGap, colMean, DifferentialTreatmentTest.gap, others, sum_singleton,
      Fintype.card_fin, offCenterRates, moveGroup, Fin.sum_univ_three, ↓reduceIte, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    ring
  have excess : ∀ i, DifferentialTreatmentTest.excess offCenterRates 0 i () =
      ![1 / 20, 1 / 20, 7 / 20] i := fun i => by
    simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, others,
      sum_singleton, Fintype.card_fin, offCenterRates, ↓reduceIte, one_ne_zero]
    fin_cases i <;> norm_num
  have level : (1 / 4 : ℝ) = 2 / 2 ^ Fintype.card (Fin 3) := by norm_num [Fintype.card_fin]
  refine ⟨?_, by rw [target, reference]; norm_num, by rw [target, reference]; norm_num, ?_, ?_⟩
  · rintro g (rfl | rfl) C i <;> fin_cases C <;> fin_cases i <;>
      norm_num [moveGroup, offCenterRates]
  · -- All three excesses are positive.
    rw [level]
    refine not_not.1 fun kept => ?_
    obtain ⟨⟨i, low⟩, -⟩ := (level_moveGroup_iff offCenterRates 0).1 kept
    rw [excess] at low
    fin_cases i <;> norm_num at low
  · -- The first excess is negative after the move, and the third is positive.
    rw [level]
    exact (level_moveGroup_iff offCenterRates (-3 / 10)).2
      ⟨⟨0, by rw [excess]; norm_num⟩, ⟨2, by rw [excess]; norm_num⟩⟩

/-- **The mean gaps that a level does not flag need not be centered at the reference.** Move the
target's rate for the first group in `offCenterRates` by `g` at every instruction, for all `g` that
keep the rates between `0` and `1`. Let `A` be a set that is symmetric around the reference's mean
gap, such as an interval centered there. Then `A` does not hold exactly the mean gaps that the test
at the level `1/4` does not flag. -/
theorem level_region_not_centered :
    ¬∃ A : Set ℝ, (∀ y, referenceMeanGap offCenterRates 0 () + y ∈ A ↔
        referenceMeanGap offCenterRates 0 () - y ∈ A) ∧
      ∀ g : ℝ, (∀ C i, 0 ≤ (moveGroup offCenterRates 0 g C i ()).1 ∧
        (moveGroup offCenterRates 0 g C i ()).1 ≤ 1) →
        (exactPValue (Relabel (Fin 2) (Fin 3)) statS
            (DifferentialTreatmentTest.excess (moveGroup offCenterRates 0 g)) ≤ 1 / 4 ↔
          targetMeanGap (moveGroup offCenterRates 0 g) 0 () ∉ A) := by
  rintro ⟨A, symmetric, region⟩
  obtain ⟨range, above, below, flagged, kept⟩ := offCenter_positions
  have outside := (region 0 (range 0 (Or.inl rfl))).1 flagged
  rw [region _ (range _ (Or.inr rfl)), not_not, below] at kept
  rw [above] at outside
  exact outside ((symmetric _).2 kept)

end LeanInterp.DifferentialTreatment
