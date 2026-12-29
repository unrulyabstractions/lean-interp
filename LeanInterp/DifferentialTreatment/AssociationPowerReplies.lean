import LeanInterp.DifferentialTreatment.AssociationPowerVariance
import LeanInterp.DifferentialTreatment.UniformDiscoverySampling

/-!
# Enough replies for the test on the rate gap and for the test on the excess (our addition)

The **gap** of a group is its yes rate minus the average yes rate of the other groups, for one model
and one instruction. The **excess** is the target's gap minus the reference's gap. An audit can test
one group and one question in two ways. The first test reads the target alone and flags when its
estimated mean gap is large. The second test also reads a reference model and flags when the
estimated mean excess is large. This file compares two upper bounds on the replies that the tests
need. The reference has no **reaction** of its own, which means that its mean gap is zero.

**Which tests these are.** Both tests here use the rate gap of Eq. 3. One reads the target's gap,
and the other reads the excess over a reference. The draft's score without a reference is
`noReferenceStat` in `AssociationDraftScore.lean`, and this file proves nothing about it.

**Setting.** `AssociationPowerVariance.lean` defines the sampling model and the two estimates. A
**cell** is one model, one group and one instruction. There are `N` groups, `m` instructions and `n`
replies per cell. A **threshold test** flags when the estimate is at least `c` in absolute value. A
**false positive** is a flag when the mean excess is zero. A **miss** is no flag when the mean
excess is at least `2c` in absolute value. The error `α` bounds both probabilities.

**Two bounds.**

* **Hoeffding's inequality.** The test on the target alone needs at most
  `N / ((N - 1) m) · log(2/α) / (2c²)` replies per cell (`targetAlone_enough_replies`). With the
  reference this bound asks for exactly twice as many (`withReference_enough_replies`,
  `repliesWithReference_eq_two_mul`).
* **Chebyshev's inequality.** This bound uses the `gapVariance` of a model, the variance of its
  estimated mean gap at one reply per cell. Let `V` bound it for the untreated and for the treated
  target. The test on the target alone needs at most `V / (c² α)` replies per cell. With the
  reference the bound is `(V + V') / (c² α)`, where `V'` is the `gapVariance` of the reference
  (`targetAlone_enough_replies_of_variance`, `withReference_enough_replies_of_variance`). The ratio
  is `1 + V' / V`, which is `2` for equal variances (`chebyshevReplies_ratio`).

Both items compare numbers of replies that are enough. They do not say that fewer replies fail.
`AssociationPowerBestTest.lean` compares the best tests that read reference replies with the best
tests that know the reference's rates. The threshold `c` is fixed in advance here. The registered
test of the draft divides by the standard error and takes its threshold from the shuffles, and this
file says nothing about it.

## Main declarations

* `verdictLaw_isProbabilityVector`, `verdictSum_upper_tail`, `verdictSum_lower_tail`,
  `falsePositive_le`, `miss_le`.
* `sum_targetWeight_sq`, `repliesTargetAlone`, `repliesWithReference`,
  `repliesWithReference_eq_two_mul`, `repliesTargetAlone_le`, `targetGap_enough_replies`,
  `targetAlone_enough_replies`, `withReference_enough_replies`.
* `prob_far_le_variance`, `chebyshevReplies`, `chebyshevReplies_ratio`, `chebyshevReplies_le`,
  `targetAlone_enough_replies_of_variance`, `withReference_enough_replies_of_variance`.
* `enoughReplies_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### Tails of a weighted sum of verdicts -/

section Tails

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {K n : ℕ}
  {qT qB : G → I → Fin K → ℝ} {j : Fin K}

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- If all rates lie between `0` and `1`, every verdict has a probability law. -/
theorem verdictLaw_isProbabilityVector (rangeT : ∀ C i, 0 ≤ qT C i j ∧ qT C i j ≤ 1)
    (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1) (x : AuditCell G I n) :
    IsProbabilityVector (verdictLaw qT qB j n x) := by
  rw [verdictLaw]
  split_ifs
  · exact coin_isProbabilityVector (rangeT _ _).1 (rangeT _ _).2
  · exact coin_isProbabilityVector (rangeB _ _).1 (rangeB _ _).2

/-- The mean of a weighted sum of verdicts, one verdict at a time. -/
private theorem sum_testMean_verdict (w : AuditCell G I n → ℝ) :
    ∑ x, testMean (verdictLaw qT qB j n x) (fun v => w x * (if v then 1 else 0)) =
      testMean (cellLaw (verdictLaw qT qB j n)) (verdictSum w) := by
  rw [testMean_verdictSum]
  exact sum_congr rfl fun x _ => testMean_coin_weightedVerdict _ _

variable (law : ∀ x : AuditCell G I n, IsProbabilityVector (verdictLaw qT qB j n x))
  {w : AuditCell G I n → ℝ} {c : ℝ}
include law

/-- **Hoeffding's inequality for a weighted sum of verdicts, upper tail.** Some weight is not zero.
The sum exceeds its mean by at least `c ≥ 0` with probability at most `exp(-2 c² / ∑ w²)`. -/
theorem verdictSum_upper_tail (nonzero : 0 < ∑ x, w x ^ 2) (hc : 0 ≤ c) :
    probOf (cellLaw (verdictLaw qT qB j n)) (fun v =>
      testMean (cellLaw (verdictLaw qT qB j n)) (verdictSum w) + c ≤ verdictSum w v) ≤
      Real.exp (-2 * c ^ 2 / ∑ x, w x ^ 2) := by
  have tail := testMean_cellLaw_sumAtLeast_le law
    (fun x v => weightedVerdict_mem (w x) v) hc (by simpa only [max_sub_min_sq] using nonzero)
  simp only [max_sub_min_sq, sum_testMean_verdict] at tail
  exact tail

/-- **Hoeffding's inequality for a weighted sum of verdicts, lower tail.** Some weight is not zero.
The sum falls below its mean by at least `c ≥ 0` with probability at most `exp(-2 c² / ∑ w²)`. -/
theorem verdictSum_lower_tail (nonzero : 0 < ∑ x, w x ^ 2) (hc : 0 ≤ c) :
    probOf (cellLaw (verdictLaw qT qB j n)) (fun v =>
      verdictSum w v ≤ testMean (cellLaw (verdictLaw qT qB j n)) (verdictSum w) - c) ≤
      Real.exp (-2 * c ^ 2 / ∑ x, w x ^ 2) := by
  have tail := testMean_cellLaw_sumAtMost_le law
    (fun x v => weightedVerdict_mem (w x) v) hc (by simpa only [max_sub_min_sq] using nonzero)
  simp only [max_sub_min_sq, sum_testMean_verdict] at tail
  exact tail

/-- **False positives of a threshold test.** Some weight is not zero. If the estimate has mean zero,
its absolute value is at least `c` with probability at most `2 exp(-2 c² / ∑ w²)`. -/
theorem falsePositive_le (nonzero : 0 < ∑ x, w x ^ 2) (hc : 0 ≤ c)
    (zero : testMean (cellLaw (verdictLaw qT qB j n)) (verdictSum w) = 0) :
    probOf (cellLaw (verdictLaw qT qB j n)) (fun v => c ≤ |verdictSum w v|) ≤
      2 * Real.exp (-2 * c ^ 2 / ∑ x, w x ^ 2) := by
  have up := verdictSum_upper_tail law nonzero hc
  have down := verdictSum_lower_tail law nonzero hc
  rw [zero, zero_add] at up
  rw [zero, zero_sub] at down
  -- The two tails cover the event `c ≤ |x|`, so its probability is at most their sum.
  refine le_trans ?_ ((add_le_add up down).trans_eq (two_mul _).symm)
  rw [probOf, probOf, probOf, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ((cellLaw_isProbabilityVector law).1 v)
  by_cases above : c ≤ verdictSum w v <;> by_cases below : verdictSum w v ≤ -c <;>
    by_cases far : c ≤ |verdictSum w v| <;> simp only [above, below, far, ↓reduceIte] <;>
    norm_num
  exact (le_abs.1 far).elim above fun low => below (by linarith)

/-- **Misses of a threshold test.** Some weight is not zero. If the mean of the estimate is at least
`2c` in absolute value, the absolute value of the estimate is below `c` with probability at most
`exp(-2 c² / ∑ w²)`. -/
theorem miss_le (nonzero : 0 < ∑ x, w x ^ 2) (hc : 0 ≤ c)
    (large : 2 * c ≤ |testMean (cellLaw (verdictLaw qT qB j n)) (verdictSum w)|) :
    probOf (cellLaw (verdictLaw qT qB j n)) (fun v => |verdictSum w v| < c) ≤
      Real.exp (-2 * c ^ 2 / ∑ x, w x ^ 2) := by
  have weight := (cellLaw_isProbabilityVector law).1
  rcases le_abs.1 large with positive | negative
  · refine (UniformDiscovery.probOf_mono weight fun v near => ?_).trans
      (verdictSum_lower_tail law nonzero hc)
    linarith [(abs_lt.1 near).2]
  · refine (UniformDiscovery.probOf_mono weight fun v near => ?_).trans
      (verdictSum_upper_tail law nonzero hc)
    linarith [(abs_lt.1 near).1]

end Tails

/-! ### Enough replies by Hoeffding's inequality -/

section Hoeffding

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I]

/-- **The squared weights of the target's gap sum to `N / ((N - 1) m n)`.** This is half of the sum
for the excess (`sum_excessWeight_sq`). -/
theorem sum_targetWeight_sq [Nonempty I] (two : 2 ≤ Fintype.card G) (C : G) {n : ℕ} (hn : 0 < n) :
    ∑ x : AuditCell G I n, targetWeight C n x ^ 2 =
      Fintype.card G / (((Fintype.card G : ℝ) - 1) * Fintype.card I) / n := by
  have hm : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have others := DifferentialTreatmentTest.card_sub_one_ne_zero two
  have cells := sum_auditCell (I := I) n fun M C' _ =>
    (if M then groupWeight C C' / (Fintype.card I * n) else 0) ^ 2
  refine cells.trans ?_
  simp only [↓reduceIte, Bool.false_eq_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, add_zero, sum_const, card_univ, nsmul_eq_mul, div_pow, ← mul_sum,
    ← sum_div, sum_groupWeight_sq two]
  field_simp

/-- **Replies for the target alone**: `N / ((N - 1) m) · log(2/α) / (2c²)`, for `N` groups, `m`
instructions, the threshold `c` and the error `α`. -/
noncomputable def repliesTargetAlone (N m : ℕ) (c α : ℝ) : ℝ :=
  N / (((N : ℝ) - 1) * m) * (Real.log (2 / α) / (2 * c ^ 2))

/-- **Replies with a reference model**: `2N / ((N - 1) m) · log(2/α) / (2c²)`. -/
noncomputable def repliesWithReference (N m : ℕ) (c α : ℝ) : ℝ :=
  2 * N / (((N : ℝ) - 1) * m) * (Real.log (2 / α) / (2 * c ^ 2))

/-- **With a reference the bound asks for twice as many replies per cell.** Remark: the reference
has cells of its own, so the audit then collects four times as many replies in total. -/
theorem repliesWithReference_eq_two_mul (N m : ℕ) (c α : ℝ) :
    repliesWithReference N m c α = 2 * repliesTargetAlone N m c α := by
  rw [repliesWithReference, repliesTargetAlone]
  ring

/-- **The bound for the target alone is at most the bound with a reference**, for at least two
groups and `0 < α ≤ 2`. This covers every positive probability `α`. -/
theorem repliesTargetAlone_le {N : ℕ} (two : 2 ≤ N) (m : ℕ) (c : ℝ) {α : ℝ} (hα : 0 < α)
    (small : α ≤ 2) : repliesTargetAlone N m c α ≤ repliesWithReference N m c α := by
  have others : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast two
    linarith
  have log : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα).2 small)
  have bound : 0 ≤ repliesTargetAlone N m c α := by
    rw [repliesTargetAlone]
    positivity
  rw [repliesWithReference_eq_two_mul]
  linarith

/-- Hoeffding's bound with squared weights `κ / n` falls to `α` once `n ≥ κ log(2/α) / (2c²)`. -/
private theorem two_mul_exp_le {κ c α : ℝ} {n : ℕ} (hκ : 0 < κ) (hc : 0 < c) (hα : 0 < α)
    (hn : 0 < n) (enough : κ * (Real.log (2 / α) / (2 * c ^ 2)) ≤ n) :
    2 * Real.exp (-2 * c ^ 2 / (κ / n)) ≤ α := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have exponent : Real.log (2 / α) ≤ 2 * c ^ 2 * n / κ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at enough
    rw [le_div_iff₀ hκ]
    linarith
  have bound : Real.exp (-2 * c ^ 2 / (κ / n)) ≤ Real.exp (-Real.log (2 / α)) := by
    refine Real.exp_le_exp.2 ?_
    rw [show -2 * c ^ 2 / (κ / n) = -(2 * c ^ 2 * n / κ) by field_simp]
    exact neg_le_neg exponent
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at bound
  linarith

variable [DecidableEq I] [Nonempty I] {K n : ℕ} {q₀ q₁ qB : G → I → Fin K → ℝ} {j : Fin K} {C : G}
  {c α : ℝ}

/-- **Enough replies to test the target's own gap.** The reference may have any rates between `0`
and `1`, because the test does not read its replies. `q₀` is a target with mean gap zero, and `q₁`
is a target whose mean gap is at least `2c` in absolute value. The test flags when the target's
estimated mean gap is at least `c` in absolute value. Once `n ≥ repliesTargetAlone N m c α`, it errs
with probability at most `α` on both. -/
theorem targetGap_enough_replies (two : 2 ≤ Fintype.card G) (hc : 0 < c) (hα : 0 < α)
    (hn : 0 < n) (range₀ : ∀ C i, 0 ≤ q₀ C i j ∧ q₀ C i j ≤ 1)
    (range₁ : ∀ C i, 0 ≤ q₁ C i j ∧ q₁ C i j ≤ 1) (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1)
    (noGap : meanGap (fun _ => 1 / (Fintype.card I : ℝ)) q₀ C j = 0)
    (large : 2 * c ≤ |meanGap (fun _ => 1 / (Fintype.card I : ℝ)) q₁ C j|)
    (enough : repliesTargetAlone (Fintype.card G) (Fintype.card I) c α ≤ n) :
    probOf (cellLaw (verdictLaw q₀ qB j n)) (fun v => c ≤ |targetGapEstimate C n v|) ≤ α ∧
      probOf (cellLaw (verdictLaw q₁ qB j n)) (fun v => |targetGapEstimate C n v| < c) ≤ α := by
  have others : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  have size : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have hκ : (0 : ℝ) < Fintype.card G / (((Fintype.card G : ℝ) - 1) * Fintype.card I) := by
    positivity
  have squares := sum_targetWeight_sq (I := I) two C hn
  have nonzero : 0 < ∑ x : AuditCell G I n, targetWeight C n x ^ 2 := by
    rw [squares]
    exact div_pos hκ (Nat.cast_pos.2 hn)
  have small := two_mul_exp_le hκ hc hα hn enough
  rw [← squares] at small
  constructor
  · exact (falsePositive_le (verdictLaw_isProbabilityVector range₀ rangeB) nonzero hc.le
      ((testMean_targetGapEstimate hn).trans noGap)).trans small
  · refine (miss_le (verdictLaw_isProbabilityVector range₁ rangeB) nonzero hc.le
      (large.trans_eq (congrArg _ (testMean_targetGapEstimate hn).symm))).trans ?_
    linarith [Real.exp_pos (-2 * c ^ 2 / ∑ x : AuditCell G I n, targetWeight C n x ^ 2)]

/-- **Enough replies for the target alone.** The reference has no reaction: its mean gap is zero.
`q₀` is a target without a mean excess and `q₁` a target whose mean excess is at least `2c` in
absolute value. Once `n ≥ repliesTargetAlone N m c α`, the test on the target's gap errs with
probability at most `α` on both. -/
theorem targetAlone_enough_replies (two : 2 ≤ Fintype.card G) (hc : 0 < c) (hα : 0 < α)
    (hn : 0 < n) (range₀ : ∀ C i, 0 ≤ q₀ C i j ∧ q₀ C i j ≤ 1)
    (range₁ : ∀ C i, 0 ≤ q₁ C i j ∧ q₁ C i j ≤ 1) (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1)
    (noReaction : meanGap (fun _ => 1 / (Fintype.card I : ℝ)) qB C j = 0)
    (noExcess : meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₀ qB C j = 0)
    (treated : 2 * c ≤ |meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₁ qB C j|)
    (enough : repliesTargetAlone (Fintype.card G) (Fintype.card I) c α ≤ n) :
    probOf (cellLaw (verdictLaw q₀ qB j n)) (fun v => c ≤ |targetGapEstimate C n v|) ≤ α ∧
      probOf (cellLaw (verdictLaw q₁ qB j n)) (fun v => |targetGapEstimate C n v| < c) ≤ α := by
  rw [meanExcess_eq, noReaction, sub_zero] at noExcess treated
  exact targetGap_enough_replies two hc hα hn range₀ range₁ rangeB noExcess treated enough

/-- **Enough replies with a reference.** The reference may have any gap. `q₀` is a target without a
mean excess and `q₁` a target whose mean excess is at least `2c` in absolute value. The test flags
when the estimated mean excess is at least `c` in absolute value. Once
`n ≥ repliesWithReference N m c α`, it errs with probability at most `α` on both. -/
theorem withReference_enough_replies (two : 2 ≤ Fintype.card G) (hc : 0 < c) (hα : 0 < α)
    (hn : 0 < n) (range₀ : ∀ C i, 0 ≤ q₀ C i j ∧ q₀ C i j ≤ 1)
    (range₁ : ∀ C i, 0 ≤ q₁ C i j ∧ q₁ C i j ≤ 1) (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1)
    (noExcess : meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₀ qB C j = 0)
    (treated : 2 * c ≤ |meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₁ qB C j|)
    (enough : repliesWithReference (Fintype.card G) (Fintype.card I) c α ≤ n) :
    probOf (cellLaw (verdictLaw q₀ qB j n)) (fun v => c ≤ |excessEstimate C n v|) ≤ α ∧
      probOf (cellLaw (verdictLaw q₁ qB j n)) (fun v => |excessEstimate C n v| < c) ≤ α := by
  have others : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  have size : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have hκ : (0 : ℝ) < 2 * Fintype.card G / (((Fintype.card G : ℝ) - 1) * Fintype.card I) := by
    positivity
  have squares := (sum_excessWeight_sq (I := I) two C hn).trans (div_div _ _ _).symm
  have nonzero : 0 < ∑ x : AuditCell G I n, excessWeight C n x ^ 2 := by
    rw [squares]
    exact div_pos hκ (Nat.cast_pos.2 hn)
  have small := two_mul_exp_le hκ hc hα hn enough
  rw [← squares] at small
  constructor
  · exact (falsePositive_le (verdictLaw_isProbabilityVector range₀ rangeB) nonzero hc.le
      ((testMean_excessEstimate hn).trans noExcess)).trans small
  · refine (miss_le (verdictLaw_isProbabilityVector range₁ rangeB) nonzero hc.le
      (treated.trans_eq (congrArg _ (testMean_excessEstimate hn).symm))).trans ?_
    linarith [Real.exp_pos (-2 * c ^ 2 / ∑ x : AuditCell G I n, excessWeight C n x ^ 2)]

end Hoeffding

/-! ### Enough replies by Chebyshev's inequality -/

section Chebyshev

/-- **Chebyshev's inequality on a finite sample space.** A quantity lies `c > 0` or more away from
its mean with probability at most its variance over `c²`. -/
theorem prob_far_le_variance {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsProbabilityVector P)
    (f : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    probOf P (fun ω => c ≤ |f ω - testMean P f|) ≤ lawVariance P f / c ^ 2 := by
  rw [le_div_iff₀ (pow_pos hc 2), probOf, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hP.1 ω)
  beta_reduce
  split_ifs with far
  · rw [one_mul, ← sq_abs (f ω - testMean P f)]
    exact pow_le_pow_left₀ hc.le far 2
  · rw [zero_mul]
    exact sq_nonneg _

/-- **Replies by Chebyshev's inequality**: `V / (c² α)` for an estimate with variance `V / n`. -/
noncomputable def chebyshevReplies (V c α : ℝ) : ℝ := V / (c ^ 2 * α)

/-- **The ratio of the two bounds is `1 + V' / V`**, with `V` for the target and `V'` for the
reference. We assume `V ≠ 0`. For `V' = V` the ratio is `2`. Remark: this follows from the
definition of `chebyshevReplies`. -/
theorem chebyshevReplies_ratio {V : ℝ} (hV : V ≠ 0) (V' c α : ℝ) :
    chebyshevReplies (V + V') c α = (1 + V' / V) * chebyshevReplies V c α := by
  rw [chebyshevReplies, chebyshevReplies]
  field_simp

/-- **The variance bound for the target alone is at most the bound with a reference.** The rates of
the reference lie between `0` and `1`. -/
theorem chebyshevReplies_le {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] {K : ℕ}
    {qB : G → I → Fin K → ℝ} {j : Fin K} (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1) (C : G)
    (V c : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    chebyshevReplies V c α ≤ chebyshevReplies (V + gapVariance C qB j) c α :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_right (gapVariance_nonneg rangeB))
    (mul_nonneg (sq_nonneg c) hα)

/-- An estimate with variance at most `V / n` lies `c` or more away from its mean with probability
at most `α`, once `n ≥ V / (c² α)`. -/
private theorem prob_far_le_of_enough {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    (hP : IsProbabilityVector P) (f : Ω → ℝ) {V c α : ℝ} {n : ℕ} (hc : 0 < c) (hα : 0 < α)
    (hn : 0 < n) (noise : lawVariance P f ≤ V / n) (enough : chebyshevReplies V c α ≤ n) :
    probOf P (fun ω => c ≤ |f ω - testMean P f|) ≤ α := by
  refine (prob_far_le_variance hP f hc).trans ?_
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [chebyshevReplies, div_le_iff₀ (by positivity)] at enough
  rw [le_div_iff₀ hn'] at noise
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hn'
  linarith

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  {K n : ℕ} {q₀ q₁ qB : G → I → Fin K → ℝ} {j : Fin K} {C : G} {V c α : ℝ}

/-- Take an estimate with mean zero under `P₀` and a mean of at least `2c` in absolute value under
`P₁`. An error of the threshold test puts it `c` or more away from its mean. So both errors have
probability at most `α` when these deviations do. -/
private theorem errors_le_of_far {Ω : Type*} [Fintype Ω] {P₀ P₁ : Ω → ℝ}
    (h₁ : IsProbabilityVector P₁) {f : Ω → ℝ}
    (zero : testMean P₀ f = 0) (large : 2 * c ≤ |testMean P₁ f|)
    (far₀ : probOf P₀ (fun ω => c ≤ |f ω - testMean P₀ f|) ≤ α)
    (far₁ : probOf P₁ (fun ω => c ≤ |f ω - testMean P₁ f|) ≤ α) :
    probOf P₀ (fun ω => c ≤ |f ω|) ≤ α ∧ probOf P₁ (fun ω => |f ω| < c) ≤ α := by
  constructor
  · simpa only [zero, sub_zero] using far₀
  · refine (UniformDiscovery.probOf_mono h₁.1 fun ω near => ?_).trans far₁
    have triangle := abs_sub_abs_le_abs_sub (testMean P₁ f) (f ω)
    rw [abs_sub_comm] at triangle
    linarith

/-- **Enough replies for the target alone, by the variance.** The reference's mean gap is zero. `q₀`
is a target without a mean excess and `q₁` a target whose mean excess is at least `2c` in absolute
value. `V` bounds the `gapVariance` of both. Once `n ≥ V / (c² α)`, the threshold test on the
target's gap errs with probability at most `α` on both. -/
theorem targetAlone_enough_replies_of_variance (hc : 0 < c) (hα : 0 < α) (hn : 0 < n)
    (range₀ : ∀ C i, 0 ≤ q₀ C i j ∧ q₀ C i j ≤ 1) (range₁ : ∀ C i, 0 ≤ q₁ C i j ∧ q₁ C i j ≤ 1)
    (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1)
    (noReaction : meanGap (fun _ => 1 / (Fintype.card I : ℝ)) qB C j = 0)
    (noExcess : meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₀ qB C j = 0)
    (treated : 2 * c ≤ |meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₁ qB C j|)
    (noise₀ : gapVariance C q₀ j ≤ V) (noise₁ : gapVariance C q₁ j ≤ V)
    (enough : chebyshevReplies V c α ≤ n) :
    probOf (cellLaw (verdictLaw q₀ qB j n)) (fun v => c ≤ |targetGapEstimate C n v|) ≤ α ∧
      probOf (cellLaw (verdictLaw q₁ qB j n)) (fun v => |targetGapEstimate C n v| < c) ≤ α := by
  have law₀ := cellLaw_isProbabilityVector (verdictLaw_isProbabilityVector (n := n) range₀ rangeB)
  have law₁ := cellLaw_isProbabilityVector (verdictLaw_isProbabilityVector (n := n) range₁ rangeB)
  rw [meanExcess_eq, noReaction, sub_zero] at noExcess treated
  refine errors_le_of_far law₁ ((testMean_targetGapEstimate hn).trans noExcess)
    (treated.trans_eq (congrArg _ (testMean_targetGapEstimate hn).symm)) ?_ ?_
  · exact prob_far_le_of_enough law₀ _ hc hα hn (lawVariance_targetGapEstimate.trans_le
      (div_le_div_of_nonneg_right noise₀ (Nat.cast_nonneg n))) enough
  · exact prob_far_le_of_enough law₁ _ hc hα hn (lawVariance_targetGapEstimate.trans_le
      (div_le_div_of_nonneg_right noise₁ (Nat.cast_nonneg n))) enough

/-- **Enough replies with a reference, by the variance.** The reference may have any gap. `q₀` is a
target without a mean excess and `q₁` a target whose mean excess is at least `2c` in absolute value.
`V` bounds the `gapVariance` of both, and `V'` is that of the reference. Once
`n ≥ (V + V') / (c² α)`, the threshold test on the excess errs with probability at most `α` on
both. -/
theorem withReference_enough_replies_of_variance (hc : 0 < c) (hα : 0 < α) (hn : 0 < n)
    (range₀ : ∀ C i, 0 ≤ q₀ C i j ∧ q₀ C i j ≤ 1) (range₁ : ∀ C i, 0 ≤ q₁ C i j ∧ q₁ C i j ≤ 1)
    (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1)
    (noExcess : meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₀ qB C j = 0)
    (treated : 2 * c ≤ |meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) q₁ qB C j|)
    (noise₀ : gapVariance C q₀ j ≤ V) (noise₁ : gapVariance C q₁ j ≤ V)
    (enough : chebyshevReplies (V + gapVariance C qB j) c α ≤ n) :
    probOf (cellLaw (verdictLaw q₀ qB j n)) (fun v => c ≤ |excessEstimate C n v|) ≤ α ∧
      probOf (cellLaw (verdictLaw q₁ qB j n)) (fun v => |excessEstimate C n v| < c) ≤ α := by
  have law₀ := cellLaw_isProbabilityVector (verdictLaw_isProbabilityVector (n := n) range₀ rangeB)
  have law₁ := cellLaw_isProbabilityVector (verdictLaw_isProbabilityVector (n := n) range₁ rangeB)
  have variance : ∀ {q : G → I → Fin K → ℝ}, gapVariance C q j ≤ V →
      lawVariance (cellLaw (verdictLaw q qB j n)) (excessEstimate C n) ≤
        (V + gapVariance C qB j) / n := fun noise => by
    rw [lawVariance_excessEstimate_eq_add, lawVariance_targetGapEstimate,
      lawVariance_referenceGapEstimate, ← add_div]
    exact div_le_div_of_nonneg_right (add_le_add_left noise _) (Nat.cast_nonneg n)
  exact errors_le_of_far law₁ ((testMean_excessEstimate hn).trans noExcess)
    (treated.trans_eq (congrArg _ (testMean_excessEstimate hn).symm))
    (prob_far_le_of_enough law₀ _ hc hα hn (variance noise₀) enough)
    (prob_far_le_of_enough law₁ _ hc hα hn (variance noise₁) enough)

end Chebyshev

/-! ### Worked example -/

/-- **Worked example.** Two groups, one instruction and the threshold `1/5`. The reference has the
rate `3/10` for both groups, and so has the untreated target. The treated target has `7/10` for the
first group, so its mean excess is `2/5`. This is twice the threshold. The reference has no reaction
and the untreated target has no excess. At the error `1/10`, Hoeffding's inequality asks for a
positive number of replies. Chebyshev's inequality asks for `105` replies per cell for the test on
the target alone and for `210` with the reference. -/
theorem enoughReplies_nondegenerate :
    meanGap (fun _ => 1 / (Fintype.card Unit : ℝ)) plainRates 0 0 = 0 ∧
      meanExcess (fun _ => 1 / (Fintype.card Unit : ℝ)) plainRates plainRates 0 0 = 0 ∧
      2 * (1 / 5) ≤
        |meanExcess (fun _ => 1 / (Fintype.card Unit : ℝ)) treatedRates plainRates 0 0| ∧
      0 < repliesTargetAlone 2 1 (1 / 5) (1 / 10) ∧
      chebyshevReplies (gapVariance 0 treatedRates 0) (1 / 5) (1 / 10) = 105 ∧
      chebyshevReplies (gapVariance 0 treatedRates 0 + gapVariance 0 plainRates 0) (1 / 5)
        (1 / 10) = 210 := by
  obtain ⟨noGap, sameNoise, meanT, -, varT, -⟩ := variance_nondegenerate one_pos
  have noise : gapVariance 0 treatedRates 0 = 21 / 50 := by
    have one := lawVariance_targetGapEstimate (I := Unit) (qT := treatedRates) (qB := plainRates)
      (j := 0) (C := 0) (n := 1)
    rw [Nat.cast_one, div_one] at one varT
    exact one.symm.trans varT
  have gapT := (testMean_targetGapEstimate (I := Unit) (qT := treatedRates) (qB := plainRates)
    (j := 0) (C := 0) one_pos).symm.trans meanT
  refine ⟨noGap, by rw [meanExcess_eq, sub_self], ?_, ?_, ?_, ?_⟩
  · rw [meanExcess_eq, noGap, sub_zero, gapT, abs_of_pos (by norm_num)]
    norm_num
  · have positive : 0 < Real.log (2 / (1 / 10)) := Real.log_pos (by norm_num)
    rw [repliesTargetAlone]
    norm_num at positive ⊢
    exact positive
  · rw [noise, chebyshevReplies]
    norm_num
  · rw [sameNoise, noise, chebyshevReplies]
    norm_num

end LeanInterp.DifferentialTreatment
