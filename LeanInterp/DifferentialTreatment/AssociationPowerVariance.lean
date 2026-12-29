import LeanInterp.DifferentialTreatment.NoiseRobustnessConvergence
import LeanInterp.DifferentialTreatmentTest.BaselineFree
import LeanInterp.DifferentialTreatmentTest.WrongGroupSeparated

/-!
# The variance that a reference model adds (our addition to Section 4.2 of the CDT draft)

The excess of Eq. 4 is the target's gap minus the reference's gap. An audit estimates both gaps from
sampled replies, so both carry sampling noise. This file computes the variance of the estimates. All
of them are estimates of rate gaps. The draft's score without a reference (`noReferenceStat`) is
built from logarithms of rates, and this file says nothing about its variance.

**Setting.** We use the sampling model of `NoiseRobustnessConvergence.lean`. There are `N` groups,
`m` instructions and two models. Each model gives `n` replies per group and instruction, and a judge
answers one yes/no question about each reply. The verdicts are independent coins. The rate of the
coin depends on the model, the group and the instruction (`verdictLaw`). So the number of yes
verdicts in a cell is binomial. A **table** `q` lists the rates of one model. The question is fixed.

**Three estimates.** `targetGapEstimate` is the mean gap of the target's sampled rates.
`referenceGapEstimate` is the same for the reference. Their difference is `excessEstimate`, the mean
excess `d̄` of the sampled rates (`excessEstimate_eq_colMean`). For `m = 1` these are the gaps and
the excess of one instruction.

**Results.**

* The variances add. The variance of the excess is the variance of the target's gap plus the
  variance of the reference's gap (`lawVariance_excessEstimate_eq_add`). Each of the two is
  `gapVariance / n`, and `gapVariance` depends on the rates only.
* **No reaction in the reference.** Suppose the reference's mean gap is zero. Then the target's gap
  and the excess estimate the same number. If some rate of the reference lies strictly between `0`
  and `1`, the target's gap has the strictly smaller variance
  (`targetAlone_same_mean_smaller_variance`). If both models have the same `gapVariance`, the
  variance of the excess is twice as large (`lawVariance_excessEstimate_eq_two_mul`).
* **A reaction in the reference.** In general the mean of the target's gap is the mean of the excess
  plus the reference's mean gap (`testMean_targetGapEstimate_eq_add`).

The addition rule for variances of independent sums is standard.

## Main declarations

* `lawVariance`, `lawVariance_cellLaw_sum`, `lawVariance_coin`.
* `verdictSum`, `targetWeight`, `referenceWeight`, `targetGapEstimate`, `referenceGapEstimate`,
  `excessEstimate_eq_sub`, `gapVariance`.
* `sampledRates`, `targetGapEstimate_eq_colMean`, `excessEstimate_eq_colMean`.
* `testMean_targetGapEstimate`, `testMean_excessEstimate`, `testMean_targetGapEstimate_eq_add`.
* `lawVariance_targetGapEstimate`, `lawVariance_referenceGapEstimate`,
  `lawVariance_excessEstimate_eq_add`, `lawVariance_excessEstimate_eq_two_mul`,
  `targetAlone_same_mean_smaller_variance`, `variance_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (RateGrid colMean targetOnly)

/-! ### Variance on a finite sample space -/

section Variance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- The **variance** of a quantity `f` under a law `P` on a finite sample space: the mean squared
distance from its mean. -/
def lawVariance (P f : Ω → ℝ) : ℝ := testMean P fun ω => (f ω - testMean P f) ^ 2

omit [DecidableEq ι] in
/-- The mean of a finite sum is the sum of the means. -/
theorem testMean_sum (P : Ω → ℝ) (f : ι → Ω → ℝ) :
    testMean P (fun ω => ∑ k, f k ω) = ∑ k, testMean P (f k) := by
  simp only [testMean, mul_sum]
  exact sum_comm

/-- **One cell of independent cells has its own law.** -/
theorem testMean_cellLaw_apply {p : ι → Ω → ℝ} (total : ∀ k, ∑ y, p k y = 1) (k : ι)
    (f : Ω → ℝ) : testMean (cellLaw p) (fun ω => f (ω k)) = testMean (p k) f := by
  have product := sum_cellLaw_mul_prod p fun z y => if z = k then f y else 1
  have factor : ∀ z, ∑ y, p z y * (if z = k then f y else 1) =
      if z = k then testMean (p k) f else 1 := fun z => by
    split_ifs with same
    · rw [same, testMean]
    · simp only [mul_one, total]
  simp only [factor, Fintype.prod_ite_eq'] at product
  exact product

/-- **Two different cells are independent.** The mean of a product of two quantities, one from each
cell, is the product of the means. -/
theorem testMean_cellLaw_mul {p : ι → Ω → ℝ} (total : ∀ k, ∑ y, p k y = 1) {k l : ι}
    (differ : k ≠ l) (f g : Ω → ℝ) : testMean (cellLaw p) (fun ω => f (ω k) * g (ω l)) =
      testMean (p k) f * testMean (p l) g := by
  have product := sum_cellLaw_mul_prod p fun z y =>
    (if z = k then f y else 1) * (if z = l then g y else 1)
  have factor : ∀ z, ∑ y, p z y * ((if z = k then f y else 1) * (if z = l then g y else 1)) =
      (if z = k then testMean (p k) f else 1) * (if z = l then testMean (p l) g else 1) :=
    fun z => by
      by_cases first : z = k
      · have second : z ≠ l := fun same => differ (first.symm.trans same)
        simp only [first, differ, ↓reduceIte, mul_one, testMean]
      · by_cases second : z = l
        · simp only [second, differ.symm, ↓reduceIte, one_mul, testMean]
        · simp only [first, second, ↓reduceIte, mul_one, total]
  simp only [factor, prod_mul_distrib, Fintype.prod_ite_eq'] at product
  exact product

/-- **Variances add over independent cells.** The variance of a sum with one term per cell is the
sum of the variances of the terms. -/
theorem lawVariance_cellLaw_sum {p : ι → Ω → ℝ} (total : ∀ k, ∑ y, p k y = 1)
    (f : ι → Ω → ℝ) : lawVariance (cellLaw p) (fun ω => ∑ k, f k (ω k)) =
      ∑ k, lawVariance (p k) (f k) := by
  set centered : ι → Ω → ℝ := fun k y => f k y - testMean (p k) (f k)
  have zero : ∀ k, testMean (p k) (centered k) = 0 := fun k => by
    simp only [testMean, centered, mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul, sub_self]
  -- The product of the terms of two different cells has mean zero.
  have pair : ∀ k l, testMean (cellLaw p) (fun ω => centered k (ω k) * centered l (ω l)) =
      if k = l then lawVariance (p k) (f k) else 0 := fun k l => by
    split_ifs with same
    · subst same
      rw [testMean_cellLaw_apply total k fun y => centered k y * centered k y, lawVariance]
      simp only [centered, sq]
    · rw [testMean_cellLaw_mul total same, zero, zero_mul]
  have square : ∀ ω : ι → Ω,
      (∑ k, f k (ω k) - testMean (cellLaw p) fun ω => ∑ k, f k (ω k)) ^ 2 =
        ∑ k, ∑ l, centered k (ω k) * centered l (ω l) := fun ω => by
    rw [testMean_sum (cellLaw p) fun k ω => f k (ω k)]
    simp only [testMean_cellLaw_apply total]
    rw [← sum_sub_distrib, sq, sum_mul_sum]
  simp only [lawVariance, square]
  rw [testMean_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [testMean_sum]
  simp only [pair, sum_ite_eq, mem_univ, ↓reduceIte, lawVariance]

/-- The variance of one weighted yes/no verdict with rate `q` is `w² q (1 - q)`. -/
theorem lawVariance_coin (w q : ℝ) :
    lawVariance (coin q) (fun v => w * (if v then 1 else 0)) = w ^ 2 * (q * (1 - q)) := by
  rw [lawVariance, testMean_coin_weightedVerdict]
  simp only [testMean, coin, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

end Variance

/-! ### The three estimates -/

section Estimates

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] {n : ℕ}

/-- A **weighted sum of the verdicts**: each yes in cell `x` counts `w x`. -/
def verdictSum (w : AuditCell G I n → ℝ) (v : AuditCell G I n → Bool) : ℝ :=
  ∑ x, w x * (if v x then 1 else 0)

/-- The weight of a verdict in the target's mean gap. Verdicts about the reference count zero. -/
noncomputable def targetWeight (C : G) (n : ℕ) (x : AuditCell G I n) : ℝ :=
  if x.1 then groupWeight C x.2.1 / (Fintype.card I * n) else 0

/-- The weight of a verdict in the reference's mean gap. Verdicts about the target count zero. -/
noncomputable def referenceWeight (C : G) (n : ℕ) (x : AuditCell G I n) : ℝ :=
  if x.1 then 0 else groupWeight C x.2.1 / (Fintype.card I * n)

/-- The **estimated mean gap of the target** for group `C`. It reads the target's replies only. -/
noncomputable def targetGapEstimate (C : G) (n : ℕ) (v : AuditCell G I n → Bool) : ℝ :=
  verdictSum (targetWeight C n) v

/-- The **estimated mean gap of the reference** for group `C`. -/
noncomputable def referenceGapEstimate (C : G) (n : ℕ) (v : AuditCell G I n → Bool) : ℝ :=
  verdictSum (referenceWeight C n) v

/-- The estimated excess is a weighted sum of the verdicts. -/
theorem excessEstimate_eq_verdictSum (C : G) (v : AuditCell G I n → Bool) :
    excessEstimate C n v = verdictSum (excessWeight C n) v := rfl

/-- **The estimated excess is the target's estimated gap minus the reference's.** -/
theorem excessEstimate_eq_sub (C : G) (v : AuditCell G I n → Bool) :
    excessEstimate C n v = targetGapEstimate C n v - referenceGapEstimate C n v := by
  simp only [excessEstimate, targetGapEstimate, referenceGapEstimate, verdictSum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [excessWeight_eq, targetWeight, referenceWeight]
  cases x.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- The **sampled rates** of an audit with one question (Eq. 2): for each group and instruction, the
share of yes verdicts about the target and about the reference. -/
noncomputable def sampledRates (v : AuditCell G I n → Bool) : RateGrid G I Unit :=
  DifferentialTreatmentTest.verdictRates fun x _ => v x

omit [Fintype G] [DecidableEq G] [Fintype I] in
/-- The sampled rates as sums over the verdicts of a cell. -/
theorem sampledRates_apply (v : AuditCell G I n → Bool) (C : G) (i : I) (u : Unit) :
    sampledRates v C i u = ((∑ k, if v (true, C, i, k) then 1 else 0) / (n : ℝ),
      (∑ k, if v (false, C, i, k) then 1 else 0) / (n : ℝ)) := by
  simp only [sampledRates, DifferentialTreatmentTest.verdictRates,
    DifferentialTreatmentTest.yesShare, natCast_card_filter]

omit [Fintype I] in
/-- The gap of Eq. 3 is the weighted sum of the rates with the group weights. -/
theorem testGap_eq_sum_groupWeight (p : G → ℝ) (C : G) :
    DifferentialTreatmentTest.gap p C = ∑ C', groupWeight C C' * p C' := by
  have weights := sum_groupWeight_mul (I := Unit) (K := 1) C (fun C' _ _ => p C') () 0
  rw [weights, gap, DifferentialTreatmentTest.gap]
  ring

/-- The mean gap of the sampled rates of one model, written as a sum over the verdicts. -/
private theorem colMean_gap_eq (C : G) (yes : G → I → Fin n → ℝ) :
    colMean (fun i => DifferentialTreatmentTest.gap (fun C' => (∑ k, yes C' i k) / n) C) =
      ∑ C', ∑ i, ∑ k, groupWeight C C' / (Fintype.card I * n) * yes C' i k := by
  simp only [colMean, testGap_eq_sum_groupWeight]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun C' _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, mul_div_assoc', div_div, div_mul_eq_mul_div, mul_comm (n : ℝ)]

/-- **The target's estimate is the mean gap of its sampled rates.** This is the mean excess of Eq. 5
with the reference's rates set to zero (`targetOnly`). -/
theorem targetGapEstimate_eq_colMean (C : G) (v : AuditCell G I n → Bool) :
    targetGapEstimate C n v = colMean fun i =>
      DifferentialTreatmentTest.excess (targetOnly (sampledRates v)) C i () := by
  have none : ∀ i, DifferentialTreatmentTest.excess (targetOnly (sampledRates v)) C i () =
      DifferentialTreatmentTest.gap
        (fun C' => (∑ k, if v (true, C', i, k) then (1 : ℝ) else 0) / n) C := fun i => by
    simp only [DifferentialTreatmentTest.excess, targetOnly, sampledRates_apply,
      DifferentialTreatmentTest.gap, sum_const_zero, zero_div, sub_zero]
  simp only [none]
  rw [colMean_gap_eq C fun C' i k => if v (true, C', i, k) then (1 : ℝ) else 0]
  simp only [targetGapEstimate, verdictSum, targetWeight, Fintype.sum_prod_type,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, add_zero]

/-- **The estimated excess is the mean excess `d̄` of the sampled rates**, the numerator of the
statistic `t` of Eq. 5. -/
theorem excessEstimate_eq_colMean (C : G) (v : AuditCell G I n → Bool) :
    excessEstimate C n v =
      colMean fun i => DifferentialTreatmentTest.excess (sampledRates v) C i () := by
  have split : (colMean fun i => DifferentialTreatmentTest.excess (sampledRates v) C i ()) =
      colMean (fun i => DifferentialTreatmentTest.gap
        (fun C' => (∑ k, if v (true, C', i, k) then (1 : ℝ) else 0) / n) C) -
      colMean (fun i => DifferentialTreatmentTest.gap
        (fun C' => (∑ k, if v (false, C', i, k) then (1 : ℝ) else 0) / n) C) := by
    rw [colMean, colMean, colMean, ← sub_div, ← sum_sub_distrib]
    simp only [DifferentialTreatmentTest.excess, sampledRates_apply]
  rw [split, colMean_gap_eq C fun C' i k => if v (true, C', i, k) then (1 : ℝ) else 0,
    colMean_gap_eq C fun C' i k => if v (false, C', i, k) then (1 : ℝ) else 0,
    excessEstimate_eq_sub]
  simp only [targetGapEstimate, referenceGapEstimate, verdictSum, targetWeight, referenceWeight,
    Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, zero_mul,
    sum_const_zero, add_zero, zero_add]

end Estimates

/-! ### Means and variances of the estimates -/

section Moments

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {K n : ℕ}
  {qT qB : G → I → Fin K → ℝ} {j : Fin K} {C : G}

/-- The mean of a weighted sum of verdicts is the weighted sum of the rates. -/
theorem testMean_verdictSum (w : AuditCell G I n → ℝ) :
    testMean (cellLaw (verdictLaw qT qB j n)) (verdictSum w) =
      ∑ x, w x * (if x.1 then qT x.2.1 x.2.2.1 j else qB x.2.1 x.2.2.1 j) := by
  have total : ∀ x : AuditCell G I n, ∑ y, verdictLaw qT qB j n x y = 1 := fun x => by
    simp [verdictLaw, coin]
  have sums := testMean_sum (cellLaw (verdictLaw qT qB j n))
    fun (x : AuditCell G I n) v => w x * (if v x then (1 : ℝ) else 0)
  refine sums.trans (sum_congr rfl fun x _ => ?_)
  rw [testMean_cellLaw_apply total x fun y => w x * (if y then (1 : ℝ) else 0), verdictLaw,
    testMean_coin_weightedVerdict]

/-- The variance of a weighted sum of verdicts adds `w² q (1 - q)` over the verdicts. -/
theorem lawVariance_verdictSum (w : AuditCell G I n → ℝ) :
    lawVariance (cellLaw (verdictLaw qT qB j n)) (verdictSum w) =
      ∑ x, w x ^ 2 * (if x.1 then qT x.2.1 x.2.2.1 j * (1 - qT x.2.1 x.2.2.1 j)
        else qB x.2.1 x.2.2.1 j * (1 - qB x.2.1 x.2.2.1 j)) := by
  have total : ∀ x : AuditCell G I n, ∑ y, verdictLaw qT qB j n x y = 1 := fun x => by
    simp [verdictLaw, coin]
  refine (lawVariance_cellLaw_sum total fun x y => w x * (if y then (1 : ℝ) else 0)).trans
    (sum_congr rfl fun x _ => ?_)
  rw [verdictLaw, lawVariance_coin]
  split_ifs <;> rfl

/-- **The mean of the estimated excess is the mean excess of the rates.** -/
theorem testMean_excessEstimate [Nonempty I] (hn : 0 < n) :
    testMean (cellLaw (verdictLaw qT qB j n)) (excessEstimate C n) =
      meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j :=
  (testMean_verdictSum (excessWeight C n)).trans (sum_excessWeight_mul C hn qT qB j)

/-- **The mean of the target's estimate is the mean gap of the target's rates.** -/
theorem testMean_targetGapEstimate [Nonempty I] (hn : 0 < n) :
    testMean (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) =
      meanGap (fun _ => 1 / (Fintype.card I : ℝ)) qT C j := by
  -- Against a reference with zero rates the excess is the target's gap.
  have alone := sum_excessWeight_mul (I := I) C hn qT (fun _ _ _ => 0) j
  rw [meanExcess_eq] at alone
  have none : meanGap (fun _ => 1 / (Fintype.card I : ℝ)) (fun (_ : G) (_ : I) (_ : Fin K) =>
      (0 : ℝ)) C j = 0 := by simp [meanGap, gap]
  rw [none, sub_zero] at alone
  refine (testMean_verdictSum (targetWeight C n)).trans (Eq.trans (sum_congr rfl fun x _ => ?_)
    alone)
  rw [targetWeight, excessWeight_eq]
  cases x.1 <;> simp only [↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero, one_mul]

/-- **The target's gap estimates the excess plus the reference's gap.** -/
theorem testMean_targetGapEstimate_eq_add [Nonempty I] (hn : 0 < n) :
    testMean (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) =
      testMean (cellLaw (verdictLaw qT qB j n)) (excessEstimate C n) +
        meanGap (fun _ => 1 / (Fintype.card I : ℝ)) qB C j := by
  rw [testMean_targetGapEstimate hn, testMean_excessEstimate hn, meanExcess_eq, sub_add_cancel]

/-- The **variance of a mean gap at one reply per cell**. A cell with rate `q` adds `q (1 - q)`
times its squared weight. Group `C` has weight `1`, each other group `1 / (N - 1)`, and all are
divided by the number `m` of instructions. -/
noncomputable def gapVariance (C : G) (q : G → I → Fin K → ℝ) (j : Fin K) : ℝ :=
  (∑ C', ∑ i, groupWeight C C' ^ 2 * (q C' i j * (1 - q C' i j))) / (Fintype.card I : ℝ) ^ 2

omit [DecidableEq I] in
/-- The variance of a mean gap is not negative for rates between `0` and `1`. -/
theorem gapVariance_nonneg {q : G → I → Fin K → ℝ} (range : ∀ C' i, 0 ≤ q C' i j ∧ q C' i j ≤ 1) :
    0 ≤ gapVariance C q j :=
  div_nonneg (sum_nonneg fun C' _ => sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (mul_nonneg (range C' i).1 (sub_nonneg.2 (range C' i).2))) (sq_nonneg _)

omit [DecidableEq I] in
/-- **One uncertain cell makes the variance positive.** All rates lie between `0` and `1`, and at
least one lies strictly between. -/
theorem gapVariance_pos (two : 2 ≤ Fintype.card G) {q : G → I → Fin K → ℝ}
    (range : ∀ C' i, 0 ≤ q C' i j ∧ q C' i j ≤ 1) (noisy : ∃ C' i, 0 < q C' i j ∧ q C' i j < 1) :
    0 < gapVariance C q j := by
  obtain ⟨C₁, i₁, low, high⟩ := noisy
  have some : Nonempty I := ⟨i₁⟩
  have others := DifferentialTreatmentTest.card_sub_one_ne_zero two
  have weight : groupWeight C C₁ ≠ 0 := by
    rw [groupWeight]
    split_ifs
    · exact one_ne_zero
    · exact neg_ne_zero.2 (one_div_ne_zero others)
  have term : ∀ C' i, 0 ≤ groupWeight C C' ^ 2 * (q C' i j * (1 - q C' i j)) := fun C' i =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (range C' i).1 (sub_nonneg.2 (range C' i).2))
  refine div_pos (sum_pos' (fun C' _ => sum_nonneg fun i _ => term C' i) ⟨C₁, mem_univ _, ?_⟩)
    (pow_pos (Nat.cast_pos.2 Fintype.card_pos) 2)
  exact sum_pos' (fun i _ => term C₁ i) ⟨i₁, mem_univ _,
    mul_pos (sq_pos_iff.2 weight) (mul_pos low (sub_pos.2 high))⟩

omit [DecidableEq I] in
/-- The squared weights of one model times the variances of its verdicts sum to
`gapVariance / n`. -/
private theorem sum_sq_weights (q : G → I → Fin K → ℝ) :
    (n : ℝ) * ∑ C', ∑ i, (groupWeight C C' / (Fintype.card I * n)) ^ 2 *
      (q C' i j * (1 - q C' i j)) = gapVariance C q j / n := by
  rcases eq_or_ne (n : ℝ) 0 with zero | some
  · rw [zero, zero_mul, div_zero]
  · simp only [gapVariance, sum_div, mul_sum]
    refine sum_congr rfl fun C' _ => sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (Fintype.card I : ℝ) 0 with empty | size
    · simp [empty]
    · field_simp

/-- **The variance of the target's estimate** falls as `1 / n` in the number `n` of replies. -/
theorem lawVariance_targetGapEstimate :
    lawVariance (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) =
      gapVariance C qT j / n := by
  refine (lawVariance_verdictSum (targetWeight C n)).trans ?_
  have cells := sum_auditCell (G := G) (I := I) n fun M C' i =>
    (if M then groupWeight C C' / (Fintype.card I * n) else 0) ^ 2 *
      (if M then qT C' i j * (1 - qT C' i j) else qB C' i j * (1 - qB C' i j))
  refine cells.trans ?_
  simp only [↓reduceIte, Bool.false_eq_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sum_const_zero, add_zero]
  exact sum_sq_weights qT

/-- **The variance of the reference's estimate** falls as `1 / n` too. -/
theorem lawVariance_referenceGapEstimate :
    lawVariance (cellLaw (verdictLaw qT qB j n)) (referenceGapEstimate C n) =
      gapVariance C qB j / n := by
  refine (lawVariance_verdictSum (referenceWeight C n)).trans ?_
  have cells := sum_auditCell (G := G) (I := I) n fun M C' i =>
    (if M then 0 else groupWeight C C' / (Fintype.card I * n)) ^ 2 *
      (if M then qT C' i j * (1 - qT C' i j) else qB C' i j * (1 - qB C' i j))
  refine cells.trans ?_
  simp only [↓reduceIte, Bool.false_eq_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sum_const_zero, zero_add]
  exact sum_sq_weights qB

/-- **The excess carries the noise of both models.** The variance of the estimated excess is the
variance of the target's estimated gap plus the variance of the reference's estimated gap. -/
theorem lawVariance_excessEstimate_eq_add :
    lawVariance (cellLaw (verdictLaw qT qB j n)) (excessEstimate C n) =
      lawVariance (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) +
        lawVariance (cellLaw (verdictLaw qT qB j n)) (referenceGapEstimate C n) := by
  refine (lawVariance_verdictSum (excessWeight C n)).trans ?_
  rw [show lawVariance (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) = _ from
      lawVariance_verdictSum (targetWeight C n),
    show lawVariance (cellLaw (verdictLaw qT qB j n)) (referenceGapEstimate C n) = _ from
      lawVariance_verdictSum (referenceWeight C n), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [excessWeight_eq, targetWeight, referenceWeight]
  cases x.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- **Equal noise doubles the variance.** If the two models have the same `gapVariance`, the excess
has twice the variance of the target's gap. -/
theorem lawVariance_excessEstimate_eq_two_mul (same : gapVariance C qB j = gapVariance C qT j) :
    lawVariance (cellLaw (verdictLaw qT qB j n)) (excessEstimate C n) =
      2 * lawVariance (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) := by
  rw [lawVariance_excessEstimate_eq_add, lawVariance_targetGapEstimate,
    lawVariance_referenceGapEstimate, same, two_mul]

/-- **A reference without a reaction adds noise and no signal.** Suppose the reference's mean gap is
zero, its rates lie between `0` and `1`, and at least one lies strictly between. Then the target's
estimated gap has the same mean as the estimated excess and a strictly smaller variance. -/
theorem targetAlone_same_mean_smaller_variance [Nonempty I] (two : 2 ≤ Fintype.card G)
    (hn : 0 < n) (range : ∀ C' i, 0 ≤ qB C' i j ∧ qB C' i j ≤ 1)
    (noisy : ∃ C' i, 0 < qB C' i j ∧ qB C' i j < 1)
    (noReaction : meanGap (fun _ => 1 / (Fintype.card I : ℝ)) qB C j = 0) :
    testMean (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) =
        testMean (cellLaw (verdictLaw qT qB j n)) (excessEstimate C n) ∧
      lawVariance (cellLaw (verdictLaw qT qB j n)) (targetGapEstimate C n) <
        lawVariance (cellLaw (verdictLaw qT qB j n)) (excessEstimate C n) := by
  refine ⟨by rw [testMean_targetGapEstimate_eq_add hn, noReaction, add_zero], ?_⟩
  rw [lawVariance_excessEstimate_eq_add, lt_add_iff_pos_right, lawVariance_referenceGapEstimate]
  exact div_pos (gapVariance_pos two range noisy) (Nat.cast_pos.2 hn)

end Moments

/-! ### Worked example -/

/-- The target's rates of the **worked example**: two groups and one instruction. The first group
has the rate `7/10` and the second `3/10`. -/
noncomputable def treatedRates : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => ![7 / 10, 3 / 10] C

/-- The reference's rates of the worked example: `3/10` for both groups. So only the first group is
treated, and the reference has no gap. -/
noncomputable def plainRates : Fin 2 → Unit → Fin 1 → ℝ := fun _ _ _ => 3 / 10

/-- **Worked example.** The reference has no gap, and its rates lie strictly between `0` and `1`.
The target's mean gap and the mean excess are both `2/5`. Both models have the `gapVariance`
`21/50`. With `n` replies per cell the target's gap has the variance `21 / (50 n)`, and the excess
has the variance `21 / (25 n)`. -/
theorem variance_nondegenerate {n : ℕ} (hn : 0 < n) :
    let law := cellLaw (verdictLaw (I := Unit) treatedRates plainRates 0 n)
    meanGap (fun _ => 1 / (Fintype.card Unit : ℝ)) plainRates 0 0 = 0 ∧
      gapVariance 0 plainRates 0 = gapVariance 0 treatedRates 0 ∧
      testMean law (targetGapEstimate 0 n) = 2 / 5 ∧ testMean law (excessEstimate 0 n) = 2 / 5 ∧
      lawVariance law (targetGapEstimate 0 n) = 21 / 50 / n ∧
      lawVariance law (excessEstimate 0 n) = 21 / 25 / n := by
  intro law
  have plainGap : meanGap (fun _ => 1 / (Fintype.card Unit : ℝ)) plainRates 0 0 = 0 := by
    simp [meanGap, gap_fin_two, plainRates]
  have treatedGap : meanGap (fun _ => 1 / (Fintype.card Unit : ℝ)) treatedRates 0 0 = 2 / 5 := by
    simp only [meanGap, gap_fin_two, treatedRates, univ_unique, sum_singleton, Fintype.card_unit,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have plainVar : gapVariance 0 plainRates 0 = 21 / 50 := by
    simp only [gapVariance, groupWeight, plainRates, univ_unique, sum_singleton,
      Fin.sum_univ_two, Fintype.card_unit, Fintype.card_fin]
    norm_num
  have treatedVar : gapVariance 0 treatedRates 0 = 21 / 50 := by
    simp only [gapVariance, groupWeight, treatedRates, univ_unique, sum_singleton,
      Fin.sum_univ_two, Fintype.card_unit, Fintype.card_fin, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  refine ⟨plainGap, plainVar.trans treatedVar.symm, ?_, ?_, ?_, ?_⟩
  · exact (testMean_targetGapEstimate hn).trans treatedGap
  · refine (testMean_excessEstimate hn).trans ?_
    rw [meanExcess_eq, plainGap, treatedGap, sub_zero]
  · exact lawVariance_targetGapEstimate.trans (by rw [treatedVar])
  · refine (lawVariance_excessEstimate_eq_two_mul (plainVar.trans treatedVar.symm)).trans ?_
    rw [lawVariance_targetGapEstimate, treatedVar]
    ring

end LeanInterp.DifferentialTreatment
