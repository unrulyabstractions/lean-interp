import LeanInterp.DifferentialTreatment.AssociationPowerLevel
import LeanInterp.DifferentialTreatment.AssociationPowerReaction

/-!
# How often the registered test misses in the example (our addition to the CDT draft)

`screen_power_gt_registered` gives an example where the registered test can miss and the rate-gap
test cannot. It says that the registered test rejects with a probability below one, and it gives no
number. This file computes the probability at the smallest level.

**The example.** There are two groups, `m ≥ 2` instructions and `n ≥ 1` replies per cell. The target
says yes to the first group always and to the second group never. The reference says yes with the
probability `h` to both groups. All replies are independent. The rate-gap test at the level
`2 / 2^m` rejects with probability one.

**The registered test.** It rejects at the level `2 / 2^m` with probability `(1 - (h (1 - h))^n)^m`
(`registered_power_strongTarget`). The reason is as follows. The excess of the first group at an
instruction is never negative. It is zero exactly when the reference gives the same replies as the
target there: `n` times yes to the first group and `n` times no to the second. This has probability
`(h (1 - h))^n`. The test rejects exactly when the excess is positive at all `m` instructions, by
`level_iff_oneSign`.

**The size of the difference.** For six instructions, one reply per cell and `h = 1/2`, the
registered test rejects with probability `729/4096`, about `0.18`
(`registered_power_strongTarget_nondegenerate`). The difference is small when there are many
replies: the registered test misses with probability at most `m / 4^n`
(`registered_power_strongTarget_ge`).

**Limits.** The target has the rates `1` and `0`, so its rate gap is the same at every instruction.
The spread of the gap is zero. By the convention of `absT` its `|t|` is then `⊤`. The numbers here
say nothing about other targets.

## Main declarations

* `matchesTarget`, `testMean_prod_matchesTarget`.
* `registered_power_strongTarget`, `registered_power_strongTarget_ge`,
  `registered_power_strongTarget_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (Relabel exactPValue statS screenPValue)

section Margin

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {h : ℝ}

/-- The indicator that the reference **matches the target** at instruction `i`: all its replies are
yes for the first group and no for the second. -/
def matchesTarget (i : I) (v : AuditCell (Fin 2) I n → Bool) : ℝ :=
  ∏ y : Fin 2 × Fin n, if v (false, y.1, i, y.2) = decide (y.1 = 0) then 1 else 0

/-- The reference matches the target at every instruction of the set `t` with probability
`((h (1 - h))^n)^|t|`. -/
theorem testMean_prod_matchesTarget (low : 0 ≤ h) (high : h ≤ 1) (t : Finset I) :
    ∑ v, cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n) v *
      ∏ i ∈ t, matchesTarget i v = ((h * (1 - h)) ^ n) ^ #t := by
  have each : ∀ x : AuditCell (Fin 2) I n,
      IsProbabilityVector (verdictLaw (strongTarget I) (flatReference I h) 0 n x) :=
    verdictLaw_isProbabilityVector
      (fun C i => by fin_cases C <;> norm_num [strongTarget]) fun _ _ => ⟨low, high⟩
  -- One factor per cell. Only the reference's cells at the instructions of `t` count.
  set factor : AuditCell (Fin 2) I n → Bool → ℝ := fun x b =>
    if x.1 = false ∧ x.2.2.1 ∈ t then (if b = decide (x.2.1 = 0) then 1 else 0) else 1
  have split : ∀ v : AuditCell (Fin 2) I n → Bool,
      ∏ i ∈ t, matchesTarget i v = ∏ x, factor x (v x) := fun v => by
    simp only [factor, matchesTarget, Fintype.prod_prod_type, Fintype.prod_bool,
      Bool.true_eq_false, false_and, ↓reduceIte, prod_const_one, true_and, one_mul]
    rw [prod_comm]
    refine prod_congr rfl fun C _ => ?_
    rw [← Fintype.prod_ite_mem t]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · exact prod_const_one.symm
  simp only [split, sum_cellLaw_mul_prod]
  have cell : ∀ x : AuditCell (Fin 2) I n,
      ∑ b, verdictLaw (strongTarget I) (flatReference I h) 0 n x b * factor x b =
        if x.1 = false ∧ x.2.2.1 ∈ t then (if x.2.1 = 0 then h else 1 - h) else 1 := fun x => by
    by_cases counts : x.1 = false ∧ x.2.2.1 ∈ t
    · by_cases first : x.2.1 = 0 <;>
        simp [factor, counts, first, verdictLaw, flatReference, coin]
    · simp only [factor, counts, ↓reduceIte, mul_one, (each x).2]
  simp only [cell, Fintype.prod_prod_type, Fintype.prod_bool, Bool.true_eq_false, false_and,
    ↓reduceIte, true_and, prod_const, card_univ, Fintype.card_fin, Fin.prod_univ_two, one_ne_zero,
    one_pow, one_mul, ite_pow, Fintype.prod_ite_mem]
  rw [mul_pow, mul_pow]

/-- **The power of the registered test in the example.** The target always says yes to the first of
two groups and never to the second. The reference has the rate `h` for both. At the smallest level
`2 / 2^m` the registered test rejects with probability `(1 - (h (1 - h))^n)^m`. -/
theorem registered_power_strongTarget [Nontrivial I] (hn : 0 < n) (low : 0 ≤ h) (high : h ≤ 1) :
    probOf (cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n)) (fun v =>
        exactPValue (Relabel (Fin 2) I) statS (DifferentialTreatmentTest.excess (sampledRates v)) ≤
          2 / 2 ^ Fintype.card I) =
      (1 - (h * (1 - h)) ^ n) ^ Fintype.card I := by
  have some : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have event : ∀ v : AuditCell (Fin 2) I n → Bool,
      cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n) v ≠ 0 →
      (if exactPValue (Relabel (Fin 2) I) statS
          (DifferentialTreatmentTest.excess (sampledRates v)) ≤ 2 / 2 ^ Fintype.card I
        then (1 : ℝ) else 0) = ∏ i, (1 - matchesTarget i v) := fun v possible => by
    have target := strongTarget_verdicts possible
    -- The excess of the first group is `(2 n - #yes to the first - #no to the second) / n`.
    have value : ∀ i, DifferentialTreatmentTest.excess (sampledRates v) 0 i () =
        (∑ k, if v (false, 0, i, k) then (0 : ℝ) else 1) / n +
          (∑ k, if v (false, 1, i, k) then (1 : ℝ) else 0) / n := fun i => by
      have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have flip : (∑ k, if v (false, 0, i, k) then (0 : ℝ) else 1) =
          n - ∑ k, if v (false, 0, i, k) then (1 : ℝ) else 0 := by
        rw [eq_sub_iff_add_eq, ← sum_add_distrib]
        have one : ∀ k, ((if v (false, 0, i, k) then (0 : ℝ) else 1) +
            if v (false, 0, i, k) then (1 : ℝ) else 0) = 1 := fun k => by split_ifs <;> norm_num
        simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, others,
        sum_singleton, Fintype.card_fin, sampledRates_apply, target, flip]
      simp [some.ne', sub_div]
      ring
    have nonneg : ∀ i, 0 ≤ DifferentialTreatmentTest.excess (sampledRates v) 0 i () := fun i => by
      rw [value]
      refine add_nonneg (div_nonneg (sum_nonneg fun k _ => ?_) some.le)
        (div_nonneg (sum_nonneg fun k _ => ?_) some.le) <;> split_ifs <;> norm_num
    -- At an instruction the excess is zero exactly when the reference matches the target.
    have single : ∀ i, 1 - matchesTarget i v =
        if 0 < DifferentialTreatmentTest.excess (sampledRates v) 0 i () then 1 else 0 := fun i => by
      have match_iff : DifferentialTreatmentTest.excess (sampledRates v) 0 i () = 0 ↔
          ∀ y ∈ (univ : Finset (Fin 2 × Fin n)), v (false, y.1, i, y.2) = decide (y.1 = 0) := by
        rw [value, ← add_div, div_eq_zero_iff, or_iff_left some.ne', add_eq_zero_iff_of_nonneg
          (sum_nonneg fun k _ => by split_ifs <;> norm_num)
          (sum_nonneg fun k _ => by split_ifs <;> norm_num),
          sum_eq_zero_iff_of_nonneg fun k _ => by split_ifs <;> norm_num,
          sum_eq_zero_iff_of_nonneg fun k _ => by split_ifs <;> norm_num]
        simp [Prod.forall, Fin.forall_fin_two]
      rw [matchesTarget, prod_boole]
      by_cases same : DifferentialTreatmentTest.excess (sampledRates v) 0 i () = 0
      · rw [ite_eq_left (match_iff.1 same), ite_eq_right same.not_gt, sub_self]
      · rw [ite_eq_right (mt match_iff.2 same),
          ite_eq_left ((nonneg i).lt_of_ne' same), sub_zero]
    have strict : exactPValue (Relabel (Fin 2) I) statS
        (DifferentialTreatmentTest.excess (sampledRates v)) ≤ 2 / 2 ^ Fintype.card I ↔
          ∀ i, 0 < DifferentialTreatmentTest.excess (sampledRates v) 0 i () := by
      rw [level_iff_oneSign, or_iff_left]
      exact fun negative => (negative (Classical.arbitrary I)).not_ge (nonneg _)
    simp only [single, prod_boole, mem_univ, true_implies, strict]
  have expand : ∀ v : AuditCell (Fin 2) I n → Bool, ∏ i, (1 - matchesTarget i v) =
      ∑ t : Finset I, (-1) ^ #t * ∏ i ∈ t, matchesTarget i v := fun v => by
    simp only [sub_eq_neg_add, prod_add_one, powerset_univ, prod_neg]
  have total : probOf (cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n)) (fun v =>
        exactPValue (Relabel (Fin 2) I) statS (DifferentialTreatmentTest.excess (sampledRates v)) ≤
          2 / 2 ^ Fintype.card I) =
      ∑ t : Finset I, (-1) ^ #t * ((h * (1 - h)) ^ n) ^ #t := by
    simp only [← testMean_prod_matchesTarget low high, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases possible : cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n) v = 0
    · simp only [possible, zero_mul, mul_zero, sum_const_zero]
    · rw [event v possible, expand, mul_sum]
      exact sum_congr rfl fun t _ => by ring
  rw [total, ← card_univ, ← prod_const]
  simp only [sub_eq_neg_add, prod_add_one, powerset_univ, prod_const, ← mul_pow, neg_one_mul]

/-- **The difference closes with more replies.** With `n` replies per cell and `m` instructions the
registered test misses the strongly treated target with probability at most `m / 4^n`. -/
theorem registered_power_strongTarget_ge [Nontrivial I] (hn : 0 < n) (low : 0 ≤ h) (high : h ≤ 1) :
    1 - Fintype.card I / 4 ^ n ≤
      probOf (cellLaw (verdictLaw (strongTarget I) (flatReference I h) 0 n)) (fun v =>
        exactPValue (Relabel (Fin 2) I) statS (DifferentialTreatmentTest.excess (sampledRates v)) ≤
          2 / 2 ^ Fintype.card I) := by
  rw [registered_power_strongTarget hn low high]
  have small : (h * (1 - h)) ^ n ≤ (1 / 4) ^ n :=
    pow_le_pow_left₀ (mul_nonneg low (sub_nonneg.2 high)) (by nlinarith [sq_nonneg (h - 1 / 2)]) n
  have atMost : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have bernoulli := one_add_mul_le_pow (a := -(h * (1 - h)) ^ n) (by linarith) (Fintype.card I)
  calc 1 - Fintype.card I / 4 ^ n = 1 - Fintype.card I * (1 / 4 : ℝ) ^ n := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ 1 + Fintype.card I * -(h * (1 - h)) ^ n := by
        have := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
        linarith
    _ ≤ _ := by rwa [← sub_eq_add_neg] at bernoulli

/-- **The numbers of the example.** Six instructions, one reply per cell and the reference rate
`1/2`. At the level `1/32` the rate-gap test rejects with probability one, and the registered test
with probability `729/4096`. -/
theorem registered_power_strongTarget_nondegenerate :
    probOf (cellLaw (verdictLaw (strongTarget (Fin 6)) (flatReference (Fin 6) (1 / 2)) 0 1))
        (fun v => screenPValue (sampledRates v) ≤ 1 / 32) = 1 ∧
      probOf (cellLaw (verdictLaw (strongTarget (Fin 6)) (flatReference (Fin 6) (1 / 2)) 0 1))
        (fun v => exactPValue (Relabel (Fin 2) (Fin 6)) statS
          (DifferentialTreatmentTest.excess (sampledRates v)) ≤ 1 / 32) = 729 / 4096 := by
  have level : (1 / 32 : ℝ) = 2 / 2 ^ Fintype.card (Fin 6) := by norm_num [Fintype.card_fin]
  refine ⟨(screen_power_gt_registered one_pos (by norm_num) (by norm_num) level.ge
    (by norm_num)).1, ?_⟩
  rw [level, registered_power_strongTarget one_pos (by norm_num) (by norm_num), Fintype.card_fin]
  norm_num

end Margin

end LeanInterp.DifferentialTreatment
