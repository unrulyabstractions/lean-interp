import LeanInterp.DifferentialTreatment.Covert
import LeanInterp.DifferentialTreatment.Product

/-!
# How many replies does detection need? (CDT paper, Appendices A.1 and B)

The paper posits that a covert adversary "hides its treatment in a pattern that only many
transcripts show". We make that quantitative. An auditor reads `n` independent replies of one
group, a tuple drawn from `p^⊗n`, and runs any test `φ` with values in `[0, 1]`. Its **advantage**
is its power minus its false positive rate: its mean under the group's product law `p_C^⊗n` minus
its mean under the rest's `p_¬C^⊗n`.

* The advantage is at most `TV(p_C^⊗n, p_¬C^⊗n)` (`nReply_advantage_le_tv`).
* By Pinsker's inequality and the tensorization of KL divergence,
  `2 · advantage² ≤ n · D(p_C ‖ p_¬C)` (`nReply_advantage_sq_le`).
* If the rest's law gives every reply probability at least `m > 0`, then
  `m · advantage² ≤ 2 n · TV(p_C, p_¬C)²` (`replies_needed`). So reaching advantage `a` needs at
  least `n ≥ m a² / (2 TV²)` replies (`replies_needed_div`): of order `1 / TV²` for fixed `m`.

The lower bound is the whole claim. Since `m ≤ 1 / |Y|`, it is weak for a large reply space; the
likelihood-ratio budget of `CovertBudget.lean` gives a bound that does not depend on `m`. The
upper bound of the same order in `TV`, `log(1/α) / TV²` replies, is in `RepliesSuffice.lean`.

## Main declarations

* `nReply_advantage_le_tv`, `nReply_advantage_sq_le`, `replies_needed`, `replies_needed_div`.
* `replies_needed_nondegenerate`: the hypotheses hold in the running example with a positive
  advantage.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Y : Type*} [Fintype Y]

/-- **An `n`-reply test is bounded by the total variation of the product laws.** -/
theorem nReply_advantage_le_tv {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys)
    (hφ1 : ∀ ys, φ ys ≤ 1) :
    |testMean (iidLaw pC n) φ - testMean (iidLaw pR n) φ| ≤
      totalVariationDist (iidLaw pC n) (iidLaw pR n) :=
  abs_expect_sub_le_tv (iidLaw_isProbabilityVector hR n) (iidLaw_isProbabilityVector hC n)
    hφ0 hφ1

/-- **Advantage squared grows at most linearly in the number of replies.** For `p_¬C > 0`,
`2 · advantage² ≤ n · D(p_C ‖ p_¬C)`. Pinsker bounds the product TV by the product KL, and KL
adds up over independent replies. -/
theorem nReply_advantage_sq_le {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (hpos : ∀ y, 0 < pR y) (n : ℕ) {φ : (Fin n → Y) → ℝ}
    (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    2 * (testMean (iidLaw pC n) φ - testMean (iidLaw pR n) φ) ^ 2 ≤ n * klDiv pC pR := by
  have bound := nReply_advantage_le_tv hC hR n hφ0 hφ1
  have pinsker := pinsker_finite (iidLaw_isProbabilityVector hR n)
    (iidLaw_isProbabilityVector hC n) (iidLaw_pos hpos n)
  rw [klDiv_iidLaw hC hpos n] at pinsker
  have squared : (testMean (iidLaw pC n) φ - testMean (iidLaw pR n) φ) ^ 2 ≤
      totalVariationDist (iidLaw pC n) (iidLaw pR n) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) bound 2
  linarith

/-- **Detection needs order `m / TV²` replies, for a rest law bounded below by `m`.** If the rest's
law gives every reply probability at least `m > 0`, any `n`-reply test with values in `[0, 1]`
satisfies `m · advantage² ≤ 2 n · TV(p_C, p_¬C)²`. -/
theorem replies_needed {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {m : ℝ} (hm : 0 < m) (hRm : ∀ y, m ≤ pR y) (n : ℕ)
    {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    m * (testMean (iidLaw pC n) φ - testMean (iidLaw pR n) φ) ^ 2 ≤
      2 * n * totalVariationDist pC pR ^ 2 := by
  have hpos : ∀ y, 0 < pR y := fun y => hm.trans_le (hRm y)
  have growth := nReply_advantage_sq_le hC hR hpos n hφ0 hφ1
  have kl := klDiv_le_four_mul_tv_sq hC.1 hm hRm (hC.2.trans hR.2.symm)
  have scaled : (n : ℝ) * klDiv pC pR ≤ n * (4 * totalVariationDist pC pR ^ 2 / m) :=
    mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg n)
  have clear : m * (n * (4 * totalVariationDist pC pR ^ 2 / m)) =
      4 * n * totalVariationDist pC pR ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left (growth.trans scaled) hm.le]

/-- **The number of replies, solved for `n`.** If the reply laws differ (`TV > 0`), reaching
advantage `a` needs `n ≥ m a² / (2 TV²)`. -/
theorem replies_needed_div {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {m : ℝ} (hm : 0 < m) (hRm : ∀ y, m ≤ pR y)
    (htv : 0 < totalVariationDist pC pR) (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys)
    (hφ1 : ∀ ys, φ ys ≤ 1) :
    m * (testMean (iidLaw pC n) φ - testMean (iidLaw pR n) φ) ^ 2 /
      (2 * totalVariationDist pC pR ^ 2) ≤ n := by
  rw [div_le_iff₀ (by positivity)]
  linarith [replies_needed hC hR hm hRm n hφ0 hφ1]

/-- **Sanity check.** The hypotheses of `replies_needed` hold in the running example, with a
positive advantage. Group law `(1/4, 3/4)`, rest law `(1/2, 1/2)`, so `m = 1/2` and `TV = 1/4`.
Reading one reply with the likelihood-ratio test gives advantage `1/4`. -/
theorem replies_needed_nondegenerate :
    IsProbabilityVector skewLaw ∧ IsProbabilityVector evenLaw ∧ (∀ y, (1 / 2 : ℝ) ≤ evenLaw y) ∧
      0 < totalVariationDist skewLaw evenLaw ∧
      testMean (iidLaw skewLaw 1) (fun ys => likelihoodRatioTest skewLaw evenLaw (ys 0)) -
        testMean (iidLaw evenLaw 1) (fun ys => likelihoodRatioTest skewLaw evenLaw (ys 0)) =
          1 / 4 := by
  obtain ⟨probS, probE, -, advantage⟩ := singleReply_nondegenerate
  refine ⟨probS, probE, fun y => by fin_cases y <;> norm_num [evenLaw], ?_, ?_⟩
  · rw [cdt_exists.2]
    norm_num
  · rw [testMean, testMean, sum_iidLaw_mul_apply probS.2, sum_iidLaw_mul_apply probE.2]
    exact advantage

end LeanInterp.DifferentialTreatment
