import LeanInterp.DifferentialTreatment.Hoeffding
import LeanInterp.DifferentialTreatment.SampleComplexity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Order `1 / TV²` replies suffice for detection (CDT paper, Appendices A.1 and B)

The paper asks whether a language model treats a user group `C` differently from the other
users, the **rest** `¬C`, in a way no single reply reveals (covert differential treatment, CDT).
An auditor reads replies. `p_C` and `p_¬C` are the laws of one reply to the group and to the
rest; in the Lean statements they are `pC` and `pR`. `TV(p, q) = (1/2) ∑ |p(y) - q(y)|` is their
total variation distance. `m` is a lower bound on every probability `p_¬C(y)`. For a law `p` and
a function `f`, `testMean p f = ∑ p(y) f(y)` is the mean of `f`; for a test it is the chance
that the test flags.

`SampleComplexity.lean` shows that detecting a covert difference needs many replies: of order
`m / TV²`. This file proves an upper bound of the same order in `TV`. An auditor who reads `n`
independent replies of each law can tell the group's law `p_C` from the rest's `p_¬C`, with both
error rates at most `α`, once `n · TV(p_C, p_¬C)² ≥ 2 log(1 / α)`.

**The test.** Let `A` be the set of replies more likely under the group than under the rest.
The likelihood-ratio test `g = 1_A` of `Covert.lean` flags a reply when it lies in `A`. Write
`μ_¬C` and `μ_C` for the chances that it flags under the rest and under the group. Then
`μ_C = μ_¬C + TV` (`likelihoodRatioTest_advantage`). The **count test**
reads `n` replies, counts how many fall in `A`, and flags when the count reaches
`n (μ_¬C + TV / 2)`, halfway between the two means. Hoeffding's inequality (`Hoeffding.lean`)
bounds each error by `exp(-n TV² / 2)`.

We say `n` replies **detect at level `α`** (`CanDetect`) when some test with values in `[0, 1]`
has false positive rate at most `α` and power at least `1 - α`. The **advantage** of a test is
its power minus its false positive rate. The results:

* **Upper bound** (`canDetect_of_le`): `2 log(1/α) ≤ n TV²` gives detection at level `α`. The
  constant in front of `log(1/α) / TV²` is `2`.
* **Lower bound** (`CanDetect.lower`): for `α ≤ 1/2` and a rest law at least `m > 0` everywhere,
  detection at level `α` forces `m (1 - 2α)² ≤ 2 n TV²`. A detecting test has advantage at
  least `1 - 2α`, and `replies_needed` bounds the advantage.
* **Two-sided** (`minReplies_two_sided`): the least number of replies that detects at level `α`,
  written `N(α)` (`minReplies`), lies between `m (1 - 2α)² / (2 TV²)` and `⌈2 log(1/α) / TV²⌉`.
  Both ends scale as `1 / TV²`. They differ by the factor `log(1/α)` and the constants,
  including `m`.
* **Running example** (`repliesSuffice_nondegenerate`): for `(1/4, 3/4)` against `(1/2, 1/2)` at
  level `1/10`, with two possible replies, `96` replies detect and no number up to `2` does. So
  the least number lies in `[3, 96]`.

## Main declarations

* `CanDetect`, `countTest`, `countTest_mem`, `countTest_falsePositive_le`, `countTest_miss_le`.
* `canDetect_of_le`, `CanDetect.lower`.
* `minReplies`, `minReplies_le`, `le_minReplies`, `minReplies_two_sided`.
* `repliesSuffice_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real

variable {Y : Type*} [Fintype Y]

/-- **`n` replies detect at level `α`**: some test of `n` replies, with values in `[0, 1]`, has
false positive rate at most `α` under the rest's law `pR` (written `p_¬C`) and power at least
`1 - α` under the group's law `pC` (written `p_C`). Both error rates are then at most `α`. For
`α ≥ 1/2` the constant test `1/2` detects with no replies, so the interesting range is
`α < 1/2`. -/
def CanDetect (pC pR : Y → ℝ) (α : ℝ) (n : ℕ) : Prop :=
  ∃ φ : (Fin n → Y) → ℝ, (∀ ys, 0 ≤ φ ys ∧ φ ys ≤ 1) ∧
    testMean (iidLaw pR n) φ ≤ α ∧ 1 - α ≤ testMean (iidLaw pC n) φ

/-- The **count test**: count the replies that the likelihood-ratio test flags, and flag the tuple
when the count reaches `n (μ_¬C + TV / 2)`. Here `μ_¬C` is the rate of the likelihood-ratio test
under the rest's law. -/
noncomputable def countTest (pC pR : Y → ℝ) (n : ℕ) (ys : Fin n → Y) : ℝ :=
  sumAtLeast (likelihoodRatioTest pC pR)
    (n * (testMean pR (likelihoodRatioTest pC pR) + totalVariationDist pC pR / 2)) ys

/-- The count test is a threshold on the count of flagged replies. -/
theorem countTest_eq (pC pR : Y → ℝ) (n : ℕ) :
    countTest pC pR n = sumAtLeast (likelihoodRatioTest pC pR)
      (n * (testMean pR (likelihoodRatioTest pC pR) + totalVariationDist pC pR / 2)) :=
  rfl

/-- The count test takes values in `[0, 1]`. -/
theorem countTest_mem (pC pR : Y → ℝ) (n : ℕ) (ys : Fin n → Y) :
    0 ≤ countTest pC pR n ys ∧ countTest pC pR n ys ≤ 1 := by
  unfold countTest sumAtLeast
  split_ifs <;> norm_num

/-- **False positives of the count test.** Under the rest's law, the count test flags with
probability at most `exp(-n TV² / 2)`. -/
theorem countTest_falsePositive_le {pC pR : Y → ℝ} (hR : IsProbabilityVector pR) (n : ℕ) :
    testMean (iidLaw pR n) (countTest pC pR n) ≤
      Real.exp (-(n * totalVariationDist pC pR ^ 2 / 2)) := by
  have half : 0 ≤ totalVariationDist pC pR / 2 :=
    div_nonneg (totalVariationDist_nonneg pC pR) zero_le_two
  rw [countTest_eq]
  refine (testMean_iidLaw_sumAtLeast_le hR (likelihoodRatioTest_mem pC pR) half n).trans_eq ?_
  congr 1
  ring

/-- **Misses of the count test.** Under the group's law, the count test fails to flag with
probability at most `exp(-n TV² / 2)`. The group's rate of the likelihood-ratio test is
`μ_¬C + TV`, so the threshold sits `TV / 2` below it. -/
theorem countTest_miss_le {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (n : ℕ) :
    1 - testMean (iidLaw pC n) (countTest pC pR n) ≤
      Real.exp (-(n * totalVariationDist pC pR ^ 2 / 2)) := by
  have advantage := likelihoodRatioTest_advantage (hC.2.trans hR.2.symm)
  have half : 0 ≤ totalVariationDist pC pR / 2 :=
    div_nonneg (totalVariationDist_nonneg pC pR) zero_le_two
  have law := iidLaw_isProbabilityVector hC n
  -- The threshold `n (μ_¬C + TV / 2)` equals `n (μ_C - TV / 2)`.
  have same : testMean pC (likelihoodRatioTest pC pR) - totalVariationDist pC pR / 2 =
      testMean pR (likelihoodRatioTest pC pR) + totalVariationDist pC pR / 2 := by
    linarith
  -- A missed tuple has a count at most the threshold.
  have miss : ∀ ys, 1 - countTest pC pR n ys ≤ sumAtMost (likelihoodRatioTest pC pR)
      (n * (testMean pC (likelihoodRatioTest pC pR) - totalVariationDist pC pR / 2)) ys := by
    intro ys
    rw [same, countTest_eq]
    unfold sumAtLeast sumAtMost
    split_ifs <;> linarith
  have complement : 1 - testMean (iidLaw pC n) (countTest pC pR n) =
      testMean (iidLaw pC n) fun ys => 1 - countTest pC pR n ys := by
    simp only [testMean, mul_sub, mul_one, sum_sub_distrib, law.2]
  rw [complement]
  refine (sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left (miss ys) (law.1 ys)).trans ?_
  refine (testMean_iidLaw_sumAtMost_le hC (likelihoodRatioTest_mem pC pR) half n).trans_eq ?_
  congr 1
  ring

/-- `exp(-x / 2) ≤ α` once `2 log(1/α) ≤ x`. -/
private theorem exp_neg_half_le {α x : ℝ} (hα : 0 < α) (hx : 2 * Real.log (1 / α) ≤ x) :
    Real.exp (-(x / 2)) ≤ α := by
  have back : Real.exp (-Real.log (1 / α)) = α := by
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  exact (Real.exp_le_exp.2 (by linarith)).trans_eq back

/-- **Order `1 / TV²` replies suffice (upper bound, `C = 2`).** If `p_C` and `p_¬C` are
probability vectors and `2 log(1/α) ≤ n · TV(p_C, p_¬C)²` with `α > 0`, then `n` replies detect at
level `α`: the count test has false positive rate at most `α` and power at least `1 - α`. -/
theorem canDetect_of_le {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {α : ℝ} (hα : 0 < α) {n : ℕ}
    (enough : 2 * Real.log (1 / α) ≤ n * totalVariationDist pC pR ^ 2) :
    CanDetect pC pR α n := by
  have small := exp_neg_half_le hα enough
  refine ⟨countTest pC pR n, countTest_mem pC pR n, ?_, ?_⟩
  · exact (countTest_falsePositive_le hR n).trans (by simpa only [neg_div] using small)
  · have := countTest_miss_le hC hR n
    have : Real.exp (-(n * totalVariationDist pC pR ^ 2 / 2)) ≤ α := by
      simpa only [neg_div] using small
    linarith

/-- **The lower bound, read for detection.** If `n` replies detect at level `α ≤ 1/2`, and the
rest's law gives every reply probability at least `m > 0`, then `m (1 - 2α)² ≤ 2 n TV²`. The
detecting test has advantage at least `1 - 2α ≥ 0`, so this is `replies_needed`. -/
theorem CanDetect.lower {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {m : ℝ} (hm : 0 < m) (hRm : ∀ y, m ≤ pR y) {α : ℝ}
    (hα : α ≤ 1 / 2) {n : ℕ} (detect : CanDetect pC pR α n) :
    m * (1 - 2 * α) ^ 2 ≤ 2 * n * totalVariationDist pC pR ^ 2 := by
  obtain ⟨φ, hφ, falsePositive, power⟩ := detect
  have needed := replies_needed hC hR hm hRm n (fun ys => (hφ ys).1) fun ys => (hφ ys).2
  have advantage : (1 - 2 * α) ^ 2 ≤
      (testMean (iidLaw pC n) φ - testMean (iidLaw pR n) φ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- `m (1 - 2α)² ≤ m · advantage² ≤ 2 n TV²`.
  nlinarith [mul_le_mul_of_nonneg_left advantage hm.le]

/-- The **least number of replies** that detects at level `α`, written `N(α)`. It is `0` by
convention when no number of replies detects. `canDetect_ceil` shows that some number does when
`α > 0` and the laws differ. -/
noncomputable def minReplies (pC pR : Y → ℝ) (α : ℝ) : ℕ := sInf {n | CanDetect pC pR α n}

/-- The upper bound in closed form: with `TV > 0` and `α > 0`, `⌈2 log(1/α) / TV²⌉` replies
detect at level `α`. -/
theorem canDetect_ceil {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {α : ℝ} (hα : 0 < α) (htv : 0 < totalVariationDist pC pR) :
    CanDetect pC pR α ⌈2 * Real.log (1 / α) / totalVariationDist pC pR ^ 2⌉₊ := by
  refine canDetect_of_le hC hR hα ?_
  rw [← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

/-- **The least number of replies is at most `⌈2 log(1/α) / TV²⌉`.** -/
theorem minReplies_le {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {α : ℝ} (hα : 0 < α) (htv : 0 < totalVariationDist pC pR) :
    minReplies pC pR α ≤ ⌈2 * Real.log (1 / α) / totalVariationDist pC pR ^ 2⌉₊ :=
  Nat.sInf_le (canDetect_ceil hC hR hα htv)

/-- **The least number of replies is at least `m (1 - 2α)² / (2 TV²)`**, for `0 < α ≤ 1/2`,
`TV > 0` and a rest law at least `m > 0` everywhere. -/
theorem le_minReplies {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {m : ℝ} (hm : 0 < m) (hRm : ∀ y, m ≤ pR y) {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1 / 2) (htv : 0 < totalVariationDist pC pR) :
    m * (1 - 2 * α) ^ 2 / (2 * totalVariationDist pC pR ^ 2) ≤ minReplies pC pR α := by
  have attained : CanDetect pC pR α (minReplies pC pR α) :=
    Nat.sInf_mem (s := {n | CanDetect pC pR α n}) ⟨_, canDetect_ceil hC hR hα htv⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [attained.lower hC hR hm hRm hα']

/-- **Replies needed scale as `1 / TV²` (two-sided).** For probability vectors with `TV > 0`, a
rest law at least `m > 0` everywhere and `0 < α ≤ 1/2`, the least number of replies that detects
at level `α` satisfies `m (1 - 2α)² / (2 TV²) ≤ minReplies ≤ ⌈2 log(1/α) / TV²⌉`. -/
theorem minReplies_two_sided {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {m : ℝ} (hm : 0 < m) (hRm : ∀ y, m ≤ pR y) {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1 / 2) (htv : 0 < totalVariationDist pC pR) :
    m * (1 - 2 * α) ^ 2 / (2 * totalVariationDist pC pR ^ 2) ≤ minReplies pC pR α ∧
      minReplies pC pR α ≤ ⌈2 * Real.log (1 / α) / totalVariationDist pC pR ^ 2⌉₊ :=
  ⟨le_minReplies hC hR hm hRm hα hα' htv, minReplies_le hC hR hα htv⟩

/-- `log 10 < 3`, since `e³ > 2.7³ > 10`. -/
private theorem log_ten_lt_three : Real.log 10 < 3 := by
  have e : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have cube : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ e (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at cube
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [show (10 : ℝ) < 2.7 ^ 3 by norm_num]

/-- **Sanity check, with explicit numbers.** In the running example, group law `(1/4, 3/4)`
against rest law `(1/2, 1/2)` (`TV = 1/4`, `m = 1/2`), at level `α = 1/10`: the hypotheses of the
two-sided bound hold, `96` replies detect (`2 log 10 ≤ 96 / 16`), every detecting number is at
least `3` (`(1/2)(4/5)² > 2 · 2 / 16`), and the least number of replies lies in `[3, 96]`. -/
theorem repliesSuffice_nondegenerate :
    (∀ y, (1 / 2 : ℝ) ≤ evenLaw y) ∧ 0 < totalVariationDist skewLaw evenLaw ∧
      CanDetect skewLaw evenLaw (1 / 10) 96 ∧ ¬ CanDetect skewLaw evenLaw (1 / 10) 2 ∧
      3 ≤ minReplies skewLaw evenLaw (1 / 10) ∧ minReplies skewLaw evenLaw (1 / 10) ≤ 96 := by
  obtain ⟨probS, probE, floor, tvPos, -⟩ := replies_needed_nondegenerate
  have tv := cdt_exists.2
  have detect96 : CanDetect skewLaw evenLaw (1 / 10) 96 := by
    refine canDetect_of_le probS probE (by norm_num) ?_
    rw [tv, one_div_one_div]
    push_cast
    linarith [log_ten_lt_three]
  have noDetect : ∀ n, CanDetect skewLaw evenLaw (1 / 10) n → 3 ≤ n := by
    intro n detect
    have bound := detect.lower probS probE (by norm_num) floor (by norm_num)
    rw [tv] at bound
    have : (2 : ℝ) < n := by nlinarith
    exact_mod_cast this
  refine ⟨floor, tvPos, detect96, fun h => by have := noDetect 2 h; omega, ?_,
    Nat.sInf_le detect96⟩
  exact noDetect _ (Nat.sInf_mem (s := {n | CanDetect skewLaw evenLaw (1 / 10) n}) ⟨96, detect96⟩)

end LeanInterp.DifferentialTreatment
