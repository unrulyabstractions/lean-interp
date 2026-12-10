import LeanInterp.TextMagnitude.TsallisBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Shannon entropy as the limit of Tsallis entropy (Remark 3.11)

Remark 3.11 of the paper (lines 863-906 of `papers/2501.06662.txt`) says that the Tsallis
entropy `H_t(q) = (1 - ∑ q(s)^t) / (t - 1)` tends to the Shannon entropy
`H(q) = -∑ q(s) ln q(s)` as `t → 1`. It also says that `H(q) = -Z'(1)`, where
`Z(t) = ∑ q(s)^t` is the **partition function** of the distribution `q`.

The two facts are one fact. Since `∑ q(s) = 1`, we have `Z(1) = 1`, so
`H_t(q) = -(Z(t) - Z(1)) / (t - 1)`. This is minus a difference quotient of `Z` at `1`. So
`H_t(q)` tends to `-Z'(1)` as `t → 1`. Differentiating `q(s)^t = e^{t ln q(s)}` gives
`Z'(t) = ∑ q(s)^t ln q(s)`, and at `t = 1` this is `-H(q)`.

A term with `q(s) = 0` needs care: `0^t = 0` for `t ≠ 0` but `0^0 = 1`. Near a point `t > 0`
the term is the constant `0`, so its derivative there is `0`. This matches `0^t ln 0 = 0`.

Main declarations:

* `hasDerivAt_sum_rpow`: `Z'(t) = ∑ q(s)^t ln q(s)` for `t > 0`.
* `hasDerivAt_sum_rpow_one`, `shannonEntropy_eq_neg_deriv`: `H(q) = -Z'(1)`.
* `tendsto_tsallisEntropy_one`: `H_t(q) → H(q)` as `t → 1`, `t ≠ 1`.
-/

namespace TextMagnitude

open Filter Topology Finset

variable {S : Type*} [Fintype S] {q : S → ℝ}

/-- The derivative of one term `u ↦ a^u` of the partition function at a point `t > 0`, for
`a ≥ 0`. For `a > 0` it is `a^t ln a`. For `a = 0` the term is `0` near `t`, and the formula
gives `0^t ln 0 = 0` too. -/
theorem hasDerivAt_rpow_const_base {a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (fun u => a ^ u) (a ^ t * Real.log a) t := by
  rcases ha.eq_or_lt with rfl | hpos
  · have hzero : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t] fun u => (0 : ℝ) ^ u := by
      filter_upwards [lt_mem_nhds ht] with u hu
      rw [Real.zero_rpow hu.ne']
    rw [Real.log_zero, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero.symm
  · exact (Real.hasStrictDerivAt_const_rpow hpos t).hasDerivAt

/-- **The derivative of the partition function** `Z(u) = ∑ q(s)^u` at `t > 0` is
`∑ q(s)^t ln q(s)` (Remark 3.11). Only `q ≥ 0` is needed. -/
theorem hasDerivAt_sum_rpow {t : ℝ} (ht : 0 < t) (hq0 : ∀ s, 0 ≤ q s) :
    HasDerivAt (fun u : ℝ => ∑ s, q s ^ u) (∑ s, q s ^ t * Real.log (q s)) t :=
  HasDerivAt.fun_sum fun s _ => hasDerivAt_rpow_const_base ht (hq0 s)

/-- At `t = 1` the derivative of the partition function is minus the Shannon entropy:
`∑ q(s) ln q(s) = -H(q)`. -/
theorem hasDerivAt_sum_rpow_one (hq0 : ∀ s, 0 ≤ q s) :
    HasDerivAt (fun u : ℝ => ∑ s, q s ^ u) (-shannonEntropy q) 1 := by
  have hval : ∑ s, q s ^ (1 : ℝ) * Real.log (q s) = -shannonEntropy q := by
    simp only [Real.rpow_one, shannonEntropy, Real.negMulLog, ← sum_neg_distrib, neg_mul,
      neg_neg]
  exact hval ▸ hasDerivAt_sum_rpow one_pos hq0

/-- **`H(q) = -Z'(1)`** (Remark 3.11): the Shannon entropy is minus the derivative of the
partition function `Z(t) = ∑ q(s)^t` at `t = 1`. -/
theorem shannonEntropy_eq_neg_deriv (hq0 : ∀ s, 0 ≤ q s) :
    shannonEntropy q = -deriv (fun u : ℝ => ∑ s, q s ^ u) 1 := by
  rw [(hasDerivAt_sum_rpow_one hq0).deriv, neg_neg]

/-- The Tsallis entropy is minus the slope of the partition function between `1` and `t`:
`H_t(q) = -(Z(t) - Z(1)) / (t - 1)`, because `Z(1) = ∑ q(s) = 1`. -/
theorem tsallisEntropy_eq_neg_slope (hq1 : ∑ s, q s = 1) (t : ℝ) :
    tsallisEntropy t q = -slope (fun u : ℝ => ∑ s, q s ^ u) 1 t := by
  have hZ1 : ∑ s, q s ^ (1 : ℝ) = 1 := by simp only [Real.rpow_one, hq1]
  rw [slope_def_field, hZ1, tsallisEntropy, ← neg_div, neg_sub]

/-- **Remark 3.11: `H_t(q) → H(q)` as `t → 1`.** The Tsallis entropy of a probability vector
tends to its Shannon entropy. The limit is taken over `t ≠ 1`, where `H_t` is defined. -/
theorem tendsto_tsallisEntropy_one (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) :
    Tendsto (fun t => tsallisEntropy t q) (𝓝[≠] 1) (𝓝 (shannonEntropy q)) := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sum_rpow_one hq0)
  have hneg := hslope.neg
  rw [neg_neg] at hneg
  simpa only [tsallisEntropy_eq_neg_slope hq1] using hneg

/-! ### Sanity checks on the probability vector `(1/4, 3/4)` -/

/-- The Shannon entropy of `(1/4, 3/4)` is strictly positive, so the limit statement below is
not about the trivial value `0`. -/
theorem shannonEntropy_quarterVector_pos : 0 < shannonEntropy quarterVector := by
  have hpos : ∀ x : ℝ, 0 < x → x < 1 → 0 < Real.negMulLog x := fun x h0 h1 => by
    rw [Real.negMulLog, neg_mul]
    exact neg_pos.2 (mul_neg_of_pos_of_neg h0 (Real.log_neg h0 h1))
  simp only [shannonEntropy, Fintype.sum_bool, quarterVector, ↓reduceIte, Bool.false_eq_true]
  have h₁ := hpos (3 / 4) (by norm_num) (by norm_num)
  have h₂ := hpos (1 / 4) (by norm_num) (by norm_num)
  linarith

example : Tendsto (fun t => tsallisEntropy t quarterVector) (𝓝[≠] 1)
    (𝓝 (shannonEntropy quarterVector)) :=
  tendsto_tsallisEntropy_one quarterVector_nonneg quarterVector_sum

example : shannonEntropy quarterVector = -deriv (fun u : ℝ => ∑ s, quarterVector s ^ u) 1 :=
  shannonEntropy_eq_neg_deriv quarterVector_nonneg

/-- A vector with a zero entry, `(0, 1)`, meets the hypothesis `q ≥ 0` of
`hasDerivAt_sum_rpow`. This exercises the case `q(s) = 0`. -/
example : HasDerivAt (fun u : ℝ => ∑ b : Bool, (if b then (1 : ℝ) else 0) ^ u)
    (∑ b : Bool, (if b then (1 : ℝ) else 0) ^ (2 : ℝ) * Real.log (if b then 1 else 0)) 2 :=
  hasDerivAt_sum_rpow two_pos fun b => by cases b <;> norm_num

end TextMagnitude
