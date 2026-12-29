import LeanInterp.DifferentialTreatment.AssociationValidity
import LeanInterp.DifferentialTreatmentTest.TwoGroups

/-!
# The shuffle test on two groups with constant rates

`AssociationNull.lean` needs audits whose p-value we can compute for every association measure.
This file provides them. In a **two-group audit** (`twoGroupAudit`) there are two groups, `m`
instructions and one question. Each model gives `q` answers to every group and instruction, and its
rate of yes for a group is the same at every instruction.

A shuffle either swaps the two groups at an instruction or leaves them. So it enters the statistic
only through the **swap share** `s`, the share of instructions at which it swaps (`swapShare`).
After the shuffle the pooled rate of a group is `(1 - s)` times its own rate plus `s` times the rate
of the other group (`mixedRate`). The gap of the first group is then a function of `s`
(`twoGroupGap`). Swapping everywhere flips its sign, and swapping at half of the instructions makes
it zero.

**The p-value.** Suppose the gap has its largest size only at `s = 0` and `s = 1`. Of the `2^m`
shuffles, two reach the observed statistic: the one that never swaps and the one that always does.
So the p-value is `2 / 2^m` (`exactPValue_eq_two_div`).

## Main declarations

* `twoGroupAudit`, `swapShare`, `mixedRate`, `twoGroupGap`.
* `auditGap_twoGroupCounts`, `targetStat_twoGroupAudit`, `beyondReferenceStat_twoGroupAudit`.
* `exactPValue_eq_two_div`, `exactPValue_eq_one_of_constant`, `extreme_of_linear`,
  `twoGroupGap_lt`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Arr Relabel exactPValue maxOver)

variable {I : Type*} [Fintype I] {M : AssocMeasure} {q s : ℝ} {r : Fin 2 → ℝ}

/-! ### The audit -/

/-- The counts of one model in a two-group audit: `q` answers for every group and instruction, of
which the share `r C` is yes for the group `C`. -/
def twoGroupCounts (I : Type*) (q : ℝ) (r : Fin 2 → ℝ) : CountArr (Fin 2) I :=
  fun C _ => (q * r C, q)

/-- The **two-group audit**: the target has the rates `target 0` and `target 1`, and the reference
model has the rates `reference 0` and `reference 1`, at every instruction. -/
def twoGroupAudit (I : Type*) (q : ℝ) (target reference : Fin 2 → ℝ) :
    AuditCounts (Fin 2) I Unit := fun C _ _ => ((q * target C, q), (q * reference C, q))

/-- The **swap share** of a shuffle: the share of instructions at which it swaps the two groups. -/
noncomputable def swapShare (π : Relabel (Fin 2) I) : ℝ :=
  (univ.filter fun i => π i ≠ 1).card / Fintype.card I

/-- The rate of the group `C` after swapping the groups at the share `s` of the instructions. -/
def mixedRate (r : Fin 2 → ℝ) (s : ℝ) (C : Fin 2) : ℝ := (1 - s) * r C + s * r (Equiv.swap 0 1 C)

/-- The **gap of the first group** after swapping at the share `s` of the instructions. Each group
has half of the answers. -/
noncomputable def twoGroupGap (M : AssocMeasure) (r : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  cellGap M (mixedRate r s 0) (mixedRate r s 1) (1 / 2)

/-- The mixed rate of the first group. -/
theorem mixedRate_zero (r : Fin 2 → ℝ) (s : ℝ) : mixedRate r s 0 = (1 - s) * r 0 + s * r 1 := by
  rw [mixedRate, Equiv.swap_apply_left]

/-- The mixed rate of the second group. -/
theorem mixedRate_one (r : Fin 2 → ℝ) (s : ℝ) : mixedRate r s 1 = (1 - s) * r 1 + s * r 0 := by
  rw [mixedRate, Equiv.swap_apply_right]

/-- Without swaps the gap is the gap of the two rates. -/
theorem twoGroupGap_zero (M : AssocMeasure) (r : Fin 2 → ℝ) :
    twoGroupGap M r 0 = cellGap M (r 0) (r 1) (1 / 2) := by
  rw [twoGroupGap, mixedRate_zero, mixedRate_one]
  simp only [sub_zero, one_mul, zero_mul, add_zero]

/-- Swapping at the other instructions instead flips the sign of the gap. -/
theorem twoGroupGap_one_sub (M : AssocMeasure) (r : Fin 2 → ℝ) (s : ℝ) :
    twoGroupGap M r (1 - s) = -twoGroupGap M r s := by
  have first : mixedRate r (1 - s) 0 = mixedRate r s 1 := by
    rw [mixedRate_zero, mixedRate_one]
    ring
  have second : mixedRate r (1 - s) 1 = mixedRate r s 0 := by
    rw [mixedRate_zero, mixedRate_one]
    ring
  rw [twoGroupGap, first, second, twoGroupGap, ← cellGap_swap]
  norm_num

/-- Negating a measure negates its two-group gap. -/
theorem twoGroupGap_neg (M : AssocMeasure) (r : Fin 2 → ℝ) (s : ℝ) :
    twoGroupGap (-M) r s = -twoGroupGap M r s := cellGap_neg _ _ _ _

/-- Swapping keeps the pooled rate: it is the mean of the two rates. -/
theorem pooledRate_mixedRate (r : Fin 2 → ℝ) (s : ℝ) :
    pooledRate (mixedRate r s 0) (mixedRate r s 1) (1 / 2) = (r 0 + r 1) / 2 := by
  rw [pooledRate, mixedRate_zero, mixedRate_one]
  ring

/-- Rates strictly between `0` and `1` give an interior cell after every shuffle. -/
theorem isCell_mixedRate (inside : ∀ C, 0 < r C ∧ r C < 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    IsCell (mixedRate r s 0) (mixedRate r s 1) (1 / 2) := by
  have mix : ∀ {u v : ℝ}, 0 < u ∧ u < 1 → 0 < v ∧ v < 1 →
      0 < (1 - s) * u + s * v ∧ (1 - s) * u + s * v < 1 := by
    intro u v hu hv
    have rest := sub_nonneg.2 h1
    rcases h0.eq_or_lt with rfl | positive
    · simpa using hu
    · constructor
      · linarith [mul_nonneg rest hu.1.le, mul_pos positive hv.1]
      · linarith [mul_le_mul_of_nonneg_left hu.2.le rest, mul_lt_mul_of_pos_left hv.2 positive]
  rw [mixedRate_zero, mixedRate_one]
  have first := mix (inside 0) (inside 1)
  have second := mix (inside 1) (inside 0)
  exact ⟨first.1, first.2, second.1, second.2, by norm_num, by norm_num⟩

/-! ### What a shuffle does to the counts -/

/-- A shuffle that swaps nowhere has the swap share `0`. -/
theorem swapShare_one : swapShare (1 : Relabel (Fin 2) I) = 0 := by
  simp [swapShare]

/-- A swap share is at least `0`. -/
theorem swapShare_nonneg (π : Relabel (Fin 2) I) : 0 ≤ swapShare π := by
  unfold swapShare
  positivity

/-- A swap share is at most `1`. -/
theorem swapShare_le_one (π : Relabel (Fin 2) I) : swapShare π ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (card_le_univ _)) (Nat.cast_nonneg _)

/-- **Two shuffles have the swap share `0` or `1`**: those that do the same at every instruction. -/
theorem swapShare_extreme_iff [Nonempty I] (π : Relabel (Fin 2) I) :
    swapShare π = 0 ∨ swapShare π = 1 ↔ ∀ i i', π i = π i' := by
  have size : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have none : swapShare π = 0 ↔ ∀ i, π i = 1 := by
    rw [swapShare, div_eq_zero_iff, or_iff_left size, Nat.cast_eq_zero, card_eq_zero,
      filter_eq_empty_iff]
    simp only [mem_univ, true_implies, not_not]
  have all : swapShare π = 1 ↔ ∀ i, π i ≠ 1 := by
    rw [swapShare, div_eq_one_iff_eq size, Nat.cast_inj, ← card_univ, card_filter_eq_iff]
    simp only [mem_univ, true_implies]
  rw [none, all]
  constructor
  · rintro (same | same) i i'
    · rw [same i, same i']
    · rw [DifferentialTreatmentTest.perm_fin_two_eq_swap _ (same i),
        DifferentialTreatmentTest.perm_fin_two_eq_swap _ (same i')]
  · intro constant
    obtain ⟨i₀⟩ := ‹Nonempty I›
    by_cases h : π i₀ = 1
    · exact Or.inl fun i => (constant i i₀).trans h
    · exact Or.inr fun i => constant i i₀ ▸ h

/-- **The yes answers after a shuffle.** The group `C` has the mixed rate over all `m q` answers. -/
theorem yesOf_twoGroupCounts [Nonempty I] (q : ℝ) (r : Fin 2 → ℝ) (π : Relabel (Fin 2) I)
    (C : Fin 2) : yesOf (π • twoGroupCounts I q r) C =
      Fintype.card I * q * mixedRate r (swapShare π) C := by
  have size : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have entry : ∀ i, ((π • twoGroupCounts I q r) C i).1 =
      q * r C + if π i ≠ 1 then q * (r (Equiv.swap 0 1 C) - r C) else 0 := fun i => by
    rw [Arr.smul_apply]
    split_ifs with swapped
    · rw [DifferentialTreatmentTest.perm_fin_two_eq_swap _ swapped, Equiv.swap_inv]
      simp only [twoGroupCounts]
      ring
    · rw [not_not.1 swapped, inv_one, Equiv.Perm.one_apply, add_zero, twoGroupCounts]
  rw [yesOf, sum_congr rfl fun i _ => entry i, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul, mixedRate, swapShare]
  field_simp
  ring

/-- In a two-group audit every group gives `q` answers to every instruction. -/
theorem equalAnswers_twoGroupCounts (I : Type*) (q : ℝ) (r : Fin 2 → ℝ) :
    EqualAnswers q (twoGroupCounts I q r) := fun _ _ => rfl

/-- **The gap after a shuffle depends on the swap share only.** The second group has the opposite
gap. -/
theorem auditGap_twoGroupCounts [Nonempty I] (scaleFree : IsScaleFree M) (hq : 0 < q)
    (r : Fin 2 → ℝ) (π : Relabel (Fin 2) I) (C : Fin 2) :
    auditGap M (π • twoGroupCounts I q r) C =
      if C = 0 then twoGroupGap M r (swapShare π) else -twoGroupGap M r (swapShare π) := by
  have equal := (equalAnswers_twoGroupCounts I q r).smul π
  have size : 0 < (Fintype.card I : ℝ) * q :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) hq
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo (by simp) hq equal C
  have gap : auditGap M (π • twoGroupCounts I q r) C =
      cellGap M (mixedRate r (swapShare π) C) (mixedRate r (swapShare π) (Equiv.swap 0 1 C))
        (1 / 2) := by
    rw [auditGap, countGap_eq_cellGap scaleFree group rest, totalYes, Fin.sum_univ_two]
    simp only [yesOf_twoGroupCounts, answersOf_eq equal, totalAnswers_eq equal, Fintype.card_fin]
    congr 1
    · field_simp
    · fin_cases C <;> simp only [Fin.zero_eta, Fin.mk_one, Equiv.swap_apply_left,
        Equiv.swap_apply_right, add_sub_cancel_left, add_sub_cancel_right] <;> field_simp <;>
        norm_num
    · field_simp
      norm_num
  rw [gap]
  fin_cases C
  · simp only [Fin.zero_eta, Equiv.swap_apply_left, ite_true]
    rfl
  · simp only [Fin.mk_one, Equiv.swap_apply_right, one_ne_zero, ite_false]
    rw [twoGroupGap, ← cellGap_swap]
    norm_num

/-- If all pairs have the same value, the largest value is that value. -/
theorem maxOver_eq_of_forall {H Y : Type*} [Fintype H] [Nonempty H] {T : H → Y → EReal} {y : Y}
    {v : EReal} (same : ∀ h, T h y = v) : maxOver T univ y = v :=
  (sup_congr rfl fun h _ => same h).trans (sup_const univ_nonempty v)

/-- The statistic for the target alone, on a shuffle of a two-group audit: the size of the gap at
the swap share. -/
theorem targetStat_twoGroupAudit [Nonempty I] (scaleFree : IsScaleFree M) (hq : 0 < q)
    (t r : Fin 2 → ℝ) (π : Relabel (Fin 2) I) : targetStat M (π • twoGroupAudit I q t r) =
      ((|twoGroupGap M t (swapShare π)| : ℝ) : EReal) := by
  refine maxOver_eq_of_forall fun h => ?_
  change ((|auditGap M (π • twoGroupCounts I q t) h.1| : ℝ) : EReal) = _
  rw [auditGap_twoGroupCounts scaleFree hq]
  split_ifs
  · rfl
  · rw [abs_neg]

/-- The statistic minus the reference, on a shuffle of a two-group audit: the size of the difference
of the two gaps at the swap share. -/
theorem beyondReferenceStat_twoGroupAudit [Nonempty I] (scaleFree : IsScaleFree M) (hq : 0 < q)
    (t r : Fin 2 → ℝ) (π : Relabel (Fin 2) I) : beyondReferenceStat M (π • twoGroupAudit I q t r) =
      ((|twoGroupGap M t (swapShare π) - twoGroupGap M r (swapShare π)| : ℝ) : EReal) := by
  refine maxOver_eq_of_forall fun h => ?_
  change ((|auditGap M (π • twoGroupCounts I q t) h.1 -
    auditGap M (π • twoGroupCounts I q r) h.1| : ℝ) : EReal) = _
  rw [auditGap_twoGroupCounts scaleFree hq, auditGap_twoGroupCounts scaleFree hq]
  split_ifs
  · rfl
  · rw [neg_sub_neg, abs_sub_comm]

/-! ### The p-value -/

/-- **The p-value `2 / 2^m`.** On every shuffle `π` the statistic is `|F s|` at the swap share `s`
of `π`. The function `F` changes its sign from `s` to `1 - s`, and it is largest at `0` only, or
smallest at `0` only. Then only the two shuffles that do the same at every instruction reach the
observed statistic. -/
theorem exactPValue_eq_two_div [Nonempty I] [DecidableEq I] {Y : Type*}
    [MulAction (Relabel (Fin 2) I) Y] {T : Y → EReal} {x : Y} {F : ℝ → ℝ}
    (value : ∀ π : Relabel (Fin 2) I, T (π • x) = ((|F (swapShare π)| : ℝ) : EReal))
    (odd : ∀ s, F (1 - s) = -F s)
    (extreme : (∀ s, 0 < s → s ≤ 1 → F s < F 0) ∨ ∀ s, 0 < s → s ≤ 1 → F 0 < F s) :
    exactPValue (Relabel (Fin 2) I) T x = 2 / 2 ^ Fintype.card I := by
  have last : F 1 = -F 0 := by rw [← odd, sub_zero]
  have smaller : ∀ s, 0 < s → s < 1 → |F s| < |F 0| := fun s h0 h1 => by
    have mirrored := odd s
    rcases extreme with top | bottom
    · have here := top s h0 h1.le
      have there := top (1 - s) (sub_pos.2 h1) (by linarith)
      exact (abs_lt.2 ⟨by linarith, here⟩).trans_le (le_abs_self _)
    · have here := bottom s h0 h1.le
      have there := bottom (1 - s) (sub_pos.2 h1) (by linarith)
      exact (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (neg_le_abs _)
  have base : T x = ((|F 0| : ℝ) : EReal) := by
    have identity := value 1
    rwa [one_smul, swapShare_one] at identity
  have reach : ∀ π : Relabel (Fin 2) I, T x ≤ T (π • x) ↔ ∀ i i', π i = π i' := fun π => by
    rw [base, value, EReal.coe_le_coe_iff, ← swapShare_extreme_iff]
    constructor
    · intro reached
      by_contra inner
      rw [not_or] at inner
      exact (smaller _ ((swapShare_nonneg π).lt_of_ne' inner.1)
        ((swapShare_le_one π).lt_of_ne inner.2)).not_ge reached
    · rintro (zero | one)
      · rw [zero]
      · rw [one, last, abs_neg]
  have count := DifferentialTreatmentTest.card_constProfiles (I := I) (Γ₀ := Equiv.Perm (Fin 2))
  rw [exactPValue, filter_congr fun π _ => reach π, count, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_perm]
  simp

/-- If the statistic is the same on every shuffle, the p-value is `1`. -/
theorem exactPValue_eq_one_of_constant {Γ Y α : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Y]
    [LinearOrder α] {T : Y → α} {x : Y} {v : α} (constant : ∀ γ : Γ, T (γ • x) = v) :
    exactPValue Γ T x = 1 := by
  have base := constant 1
  rw [one_smul] at base
  have size : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [exactPValue, base, constant, le_refl, filter_true, card_univ, div_self size]

/-- A function that moves linearly from `F 0` to `-F 0` on `[0, 1]` is extreme at `0` only, unless
`F 0` is zero. -/
theorem extreme_of_linear {F : ℝ → ℝ} (linear : ∀ s, 0 < s → s ≤ 1 → F s = (1 - 2 * s) * F 0)
    (ne : F 0 ≠ 0) :
    (∀ s, 0 < s → s ≤ 1 → F s < F 0) ∨ ∀ s, 0 < s → s ≤ 1 → F 0 < F s := by
  have change : ∀ s, 0 < s → s ≤ 1 → F s = F 0 - 2 * (s * F 0) := fun s h0 h1 => by
    rw [linear s h0 h1]
    ring
  rcases ne.lt_or_gt with negative | positive
  · refine Or.inr fun s h0 h1 => ?_
    linarith [change s h0 h1, mul_neg_of_pos_of_neg h0 negative]
  · refine Or.inl fun s h0 h1 => ?_
    linarith [change s h0 h1, mul_pos h0 positive]

/-- **Swapping lowers a rising gap.** The first group has the higher rate. For a measure whose gap
rises with the group's rate, every shuffle that swaps somewhere gives a smaller gap. -/
theorem twoGroupGap_lt (inc : IncreasingInGroupRate M) (inside : ∀ C, 0 < r C ∧ r C < 1)
    (higher : r 1 < r 0) (h0 : 0 < s) (h1 : s ≤ 1) : twoGroupGap M r s < twoGroupGap M r 0 := by
  refine cellGap_lt_of_fixedMargins inc (isCell_mixedRate inside h0.le h1)
    (isCell_mixedRate inside le_rfl zero_le_one) ?_ ?_
  · rw [pooledRate_mixedRate, pooledRate_mixedRate]
  · rw [mixedRate_zero, mixedRate_zero]
    linarith [mul_lt_mul_of_pos_left higher h0]

end LeanInterp.DifferentialTreatment
