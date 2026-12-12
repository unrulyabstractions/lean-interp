import LeanInterp.Common.Information

/-!
# Independent replies and the tensorization of KL divergence

An auditor who reads `n` replies of one group, drawn independently, sees a sample from the
**product law** `p^⊗n` on `n`-tuples of replies. This file gives the two facts about product laws
that bound how much `n` replies can reveal.

* **KL divergence adds up over independent replies** (`klDiv_iidLaw`):
  `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)`.
* **KL divergence is at most a multiple of `TV²`** when `q` is bounded below
  (`klDiv_le_four_mul_tv_sq`): `D(p ‖ q) ≤ 4 TV(p, q)² / m` if `q ≥ m > 0`. The proof goes through
  the chi-square divergence `∑ (p - q)² / q`.

Both are proved for probability vectors on a finite set; no measure theory is used.

## Main declarations

* `iidLaw`: the product law `p^⊗n` on `Fin n → Y`.
* `iidLaw_isProbabilityVector`, `sum_iidLaw_mul_apply`: it is a probability vector, and each
  coordinate has law `p`.
* `klDiv_iidLaw`: tensorization of KL divergence.
* `klDiv_le_chiSq`, `klDiv_le_four_mul_tv_sq`: KL is at most chi-square, and at most `4 TV² / m`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real

variable {Y : Type*} [Fintype Y]

/-- The **product law** `p^⊗n`: `n` replies drawn independently from `p`. The probability of the
tuple `ys` is `∏ₖ p(ys k)`. -/
def iidLaw (p : Y → ℝ) (n : ℕ) (ys : Fin n → Y) : ℝ := ∏ k, p (ys k)

/-- The product of probability vectors is a probability vector. -/
theorem iidLaw_isProbabilityVector {p : Y → ℝ} (hp : IsProbabilityVector p) (n : ℕ) :
    IsProbabilityVector (iidLaw p n) := by
  refine ⟨fun ys => prod_nonneg fun k _ => hp.1 _, ?_⟩
  have expand := Fintype.prod_sum fun (_ : Fin n) (y : Y) => p y
  simp only [hp.2, prod_const_one] at expand
  exact expand.symm

/-- **Each coordinate of the product has law `p`.** For a probability vector `p` and any `g`,
`∑_ys p^⊗n(ys) g(ys k) = ∑_y p(y) g(y)`. -/
theorem sum_iidLaw_mul_apply {p : Y → ℝ} (total : ∑ y, p y = 1) {n : ℕ} (k : Fin n)
    (g : Y → ℝ) : ∑ ys, iidLaw p n ys * g (ys k) = ∑ y, p y * g y := by
  have expand := Fintype.prod_sum fun (k' : Fin n) (y : Y) => p y * if k' = k then g y else 1
  have each_factor : ∀ k' : Fin n, ∑ y, p y * (if k' = k then g y else 1) =
      if k' = k then ∑ y, p y * g y else 1 := fun k' => by
    split_ifs
    · rfl
    · simp only [mul_one, total]
  have each_term : ∀ ys : Fin n → Y,
      ∏ k', p (ys k') * (if k' = k then g (ys k') else 1) = iidLaw p n ys * g (ys k) := fun ys => by
    rw [prod_mul_distrib, Fintype.prod_ite_eq', iidLaw]
  simp only [each_factor, Fintype.prod_ite_eq', each_term] at expand
  exact expand.symm

omit [Fintype Y] in
/-- A product of positive numbers is positive, so `q > 0` gives `q^⊗n > 0`. -/
theorem iidLaw_pos {q : Y → ℝ} (hq : ∀ y, 0 < q y) (n : ℕ) (ys : Fin n → Y) :
    0 < iidLaw q n ys :=
  prod_pos fun k _ => hq (ys k)

omit [Fintype Y] in
/-- The log-likelihood ratio of a tuple is the sum of the per-reply log-likelihood ratios, wherever
the tuple has positive probability. As a pointwise identity weighted by `p^⊗n` it holds
everywhere. -/
private theorem iidLaw_mul_log {p q : Y → ℝ} (hq : ∀ y, 0 < q y) {n : ℕ} (ys : Fin n → Y) :
    iidLaw p n ys * Real.log (iidLaw p n ys / iidLaw q n ys) =
      iidLaw p n ys * ∑ k, Real.log (p (ys k) / q (ys k)) := by
  by_cases zero : iidLaw p n ys = 0
  · rw [zero, zero_mul, zero_mul]
  · have each : ∀ k ∈ (univ : Finset (Fin n)), p (ys k) ≠ 0 :=
      prod_ne_zero_iff.1 zero
    rw [iidLaw, iidLaw, ← prod_div_distrib,
      Real.log_prod fun k hk => div_ne_zero (each k hk) (hq (ys k)).ne']

/-- **KL divergence tensorizes** over independent replies: `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)`, for a
probability vector `p` and `q > 0`. -/
theorem klDiv_iidLaw {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : ∀ y, 0 < q y) (n : ℕ) :
    klDiv (iidLaw p n) (iidLaw q n) = n * klDiv p q := by
  unfold klDiv
  simp_rw [iidLaw_mul_log hq, mul_sum]
  rw [sum_comm]
  simp_rw [sum_iidLaw_mul_apply hp.2 _ fun y => Real.log (p y / q y)]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

/-- **KL divergence is at most the chi-square divergence**: `D(p ‖ q) ≤ ∑ (p - q)² / q`, for two
laws of equal mass with `p ≥ 0` and `q > 0`. Each term uses `log x ≤ x - 1`. -/
theorem klDiv_le_chiSq {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y)
    (mass : ∑ y, p y = ∑ y, q y) : klDiv p q ≤ ∑ y, (p y - q y) ^ 2 / q y := by
  have each : ∀ y, p y * Real.log (p y / q y) ≤ (p y - q y) ^ 2 / q y + (p y - q y) := fun y => by
    have identity : (p y - q y) ^ 2 / q y + (p y - q y) = p y * (p y / q y - 1) := by
      have nonzero := (hq y).ne'
      field_simp
      ring
    rw [identity]
    rcases (hp y).lt_or_eq with pos | zero
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos pos (hq y))) (hp y)
    · rw [← zero]
      simp
  have total := sum_le_sum fun y (_ : y ∈ univ) => each y
  rw [sum_add_distrib, sum_sub_distrib, mass, sub_self, add_zero] at total
  exact total

/-- **KL divergence is at most `4 TV² / m`** when `q ≥ m > 0`. Chi-square is at most
`(1/m) ∑ (p - q)² ≤ (1/m) (∑ |p - q|)² = 4 TV(p, q)² / m`. -/
theorem klDiv_le_four_mul_tv_sq {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) {m : ℝ} (hm : 0 < m)
    (hqm : ∀ y, m ≤ q y) (mass : ∑ y, p y = ∑ y, q y) :
    klDiv p q ≤ 4 * totalVariationDist p q ^ 2 / m := by
  have hq : ∀ y, 0 < q y := fun y => hm.trans_le (hqm y)
  refine (klDiv_le_chiSq hp hq mass).trans ?_
  have term : ∀ y, (p y - q y) ^ 2 / q y ≤ |p y - q y| ^ 2 / m := fun y => by
    rw [sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hm (hqm y)
  have squares : ∑ y, |p y - q y| ^ 2 ≤ (∑ y, |p y - q y|) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun y _ => abs_nonneg _
  have tv : (∑ y, |p y - q y|) = 2 * totalVariationDist p q := by
    rw [totalVariationDist]
    ring
  calc ∑ y, (p y - q y) ^ 2 / q y ≤ ∑ y, |p y - q y| ^ 2 / m := sum_le_sum fun y _ => term y
    _ = (∑ y, |p y - q y| ^ 2) / m := by rw [sum_div]
    _ ≤ (∑ y, |p y - q y|) ^ 2 / m := div_le_div_of_nonneg_right squares hm.le
    _ = 4 * totalVariationDist p q ^ 2 / m := by rw [tv]; ring

end LeanInterp.DifferentialTreatment
