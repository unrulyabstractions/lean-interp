import Mathlib

/-!
# Statistics over a cast of roles (Rios-Sialer, *Breaking Character*, Section 3)

The paper reads every persona transformation through simple statistics taken over a fixed
**cast** of roles: a mean, a standard deviation, a covariance, a variance and a median. This file
defines them once. A cast is a finite type `R`. A real quantity attached to each role is a
function `f : R → ℝ`.

We use the population convention, dividing by the number `n` of roles. The paper does not say
which convention it uses. The sample convention multiplies a variance by `n / (n - 1)` and a
standard deviation by `√(n / (n - 1))`. It leaves every zero a zero, and it leaves a ratio of a
covariance to a variance unchanged.

The paper's median is not unique when the cast has an even number of roles. We therefore work with
the predicate `IsCastMedian`: a value is a median when at most half the cast lies strictly below it
and at most half lies strictly above it.

## Main declarations

* `castMean`, `castCov`, `castVar`, `castSd`: mean, covariance, variance, standard deviation.
* `castVar_eq_zero_iff`, `castSd_eq_zero_iff`: the spread is zero exactly when the quantity is
  constant over the cast.
* `castCov_add_const_left`, `castCov_smul_left`, `castCov_add_left`: covariance ignores additive
  constants and is bilinear.
* `IsCastMedian`, `isCastMedian_add_const`, `isCastMedian_const_iff`: medians move with additive
  constants, and a constant quantity has its value as its only median.
-/

namespace LeanInterp.PersonaGeometry

open Finset

variable {R : Type*} [Fintype R]

/-! ### Mean -/

/-- **The cast mean** `meanᵣ f = (1/n) ∑ᵣ f(r)` of a quantity attached to each role. With an empty
cast Lean's convention `0⁻¹ = 0` gives `0`. -/
noncomputable def castMean (f : R → ℝ) : ℝ := (Fintype.card R : ℝ)⁻¹ * ∑ r, f r

/-- The mean of a constant is the constant, on a nonempty cast. -/
theorem castMean_const [Nonempty R] (c : ℝ) : castMean (fun _ : R => c) = c := by
  have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [castMean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- The mean is additive. -/
theorem castMean_add (f g : R → ℝ) :
    castMean (fun r => f r + g r) = castMean f + castMean g := by
  simp only [castMean, sum_add_distrib, mul_add]

/-- A constant factor passes through the mean. -/
theorem castMean_mul_left (a : ℝ) (f : R → ℝ) :
    castMean (fun r => a * f r) = a * castMean f := by
  simp only [castMean, ← mul_sum]
  ring

/-- Adding a constant to every role adds it to the mean, on a nonempty cast. -/
theorem castMean_add_const [Nonempty R] (f : R → ℝ) (c : ℝ) :
    castMean (fun r => f r + c) = castMean f + c := by
  rw [castMean_add, castMean_const]

/-- The mean is monotone. -/
theorem castMean_mono {f g : R → ℝ} (h : ∀ r, f r ≤ g r) : castMean f ≤ castMean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => h r) (by positivity)

/-- The mean of a nonnegative quantity is nonnegative. -/
theorem castMean_nonneg {f : R → ℝ} (h : ∀ r, 0 ≤ f r) : 0 ≤ castMean f :=
  mul_nonneg (by positivity) (sum_nonneg fun r _ => h r)

/-- The deviations from the mean average to zero. -/
theorem castMean_sub_mean [Nonempty R] (f : R → ℝ) :
    castMean (fun r => f r - castMean f) = 0 := by
  simp only [sub_eq_add_neg, castMean_add_const, add_neg_cancel]

/-- A nonnegative quantity with mean zero vanishes on every role. -/
theorem eq_zero_of_castMean_eq_zero [Nonempty R] {f : R → ℝ} (h0 : ∀ r, 0 ≤ f r)
    (hm : castMean f = 0) (r : R) : f r = 0 := by
  have hn : (Fintype.card R : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hsum : ∑ s, f s = 0 := (mul_eq_zero.1 hm).resolve_left hn
  exact (sum_eq_zero_iff_of_nonneg fun r _ => h0 r).1 hsum r (mem_univ r)

/-! ### Covariance and variance -/

/-- **The cast covariance** `covᵣ(f, g) = meanᵣ((f(r) − mean f)(g(r) − mean g))`. -/
noncomputable def castCov (f g : R → ℝ) : ℝ :=
  castMean fun r => (f r - castMean f) * (g r - castMean g)

/-- **The cast variance** `varᵣ f = covᵣ(f, f)`. -/
noncomputable def castVar (f : R → ℝ) : ℝ := castCov f f

/-- **The cast standard deviation** `sdᵣ f = √(varᵣ f)`. -/
noncomputable def castSd (f : R → ℝ) : ℝ := √(castVar f)

/-- The covariance is symmetric. -/
theorem castCov_comm (f g : R → ℝ) : castCov f g = castCov g f := by
  simp only [castCov, mul_comm]

/-- The variance is nonnegative. -/
theorem castVar_nonneg (f : R → ℝ) : 0 ≤ castVar f :=
  castMean_nonneg fun _ => mul_self_nonneg _

/-- The standard deviation is nonnegative. -/
theorem castSd_nonneg (f : R → ℝ) : 0 ≤ castSd f := Real.sqrt_nonneg _

/-- The square of the standard deviation is the variance. -/
theorem castSd_sq (f : R → ℝ) : castSd f ^ 2 = castVar f :=
  Real.sq_sqrt (castVar_nonneg f)

/-- **Zero variance means a constant quantity.** On a nonempty cast the variance vanishes exactly
when every role carries the mean value. -/
theorem castVar_eq_zero_iff [Nonempty R] (f : R → ℝ) :
    castVar f = 0 ↔ ∀ r, f r = castMean f := by
  constructor
  · intro h r
    have := eq_zero_of_castMean_eq_zero (fun r => mul_self_nonneg (f r - castMean f)) h r
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  · intro h
    simp only [castVar, castCov, h, sub_self, mul_zero]
    simp only [castMean, sum_const_zero, mul_zero]

/-- A quantity that takes one value `c` on every role has variance zero. -/
theorem castVar_of_const {f : R → ℝ} {c : ℝ} (h : ∀ r, f r = c) : castVar f = 0 := by
  cases isEmpty_or_nonempty R with
  | inl _ => simp only [castVar, castCov, castMean, univ_eq_empty, sum_empty, mul_zero]
  | inr _ =>
    have hm : castMean f = c := by rw [show f = fun _ => c from funext h, castMean_const]
    exact (castVar_eq_zero_iff f).2 fun r => by rw [hm, h]

/-- **Zero standard deviation means a constant quantity**, on a nonempty cast. -/
theorem castSd_eq_zero_iff [Nonempty R] (f : R → ℝ) :
    castSd f = 0 ↔ ∃ c, ∀ r, f r = c := by
  rw [castSd, Real.sqrt_eq_zero (castVar_nonneg f)]
  refine ⟨fun h => ⟨castMean f, (castVar_eq_zero_iff f).1 h⟩, fun ⟨c, hc⟩ => ?_⟩
  exact castVar_of_const hc

/-- A quantity that takes one value on every role has standard deviation zero. -/
theorem castSd_of_const {f : R → ℝ} {c : ℝ} (h : ∀ r, f r = c) : castSd f = 0 := by
  rw [castSd, castVar_of_const h, Real.sqrt_zero]

/-- The covariance with a constant quantity is zero. -/
theorem castCov_const_right (f : R → ℝ) {g : R → ℝ} {c : ℝ} (h : ∀ r, g r = c) :
    castCov f g = 0 := by
  cases isEmpty_or_nonempty R with
  | inl _ => simp only [castCov, castMean, univ_eq_empty, sum_empty, mul_zero]
  | inr _ =>
    have hm : castMean g = c := by rw [show g = fun _ => c from funext h, castMean_const]
    simp only [castCov, h, hm, sub_self, mul_zero]
    simp only [castMean, sum_const_zero, mul_zero]

/-- The covariance with a quantity of zero variance is zero. -/
theorem castCov_eq_zero_of_castVar_eq_zero [Nonempty R] {f : R → ℝ} (h : castVar f = 0)
    (g : R → ℝ) : castCov g f = 0 :=
  castCov_const_right g ((castVar_eq_zero_iff f).1 h)

/-- **Covariance ignores an additive constant** in its first argument. -/
theorem castCov_add_const_left [Nonempty R] (f g : R → ℝ) (c : ℝ) :
    castCov (fun r => f r + c) g = castCov f g := by
  simp only [castCov, castMean_add_const, add_sub_add_right_eq_sub]

/-- **Covariance ignores an additive constant** in its second argument. -/
theorem castCov_add_const_right [Nonempty R] (f g : R → ℝ) (c : ℝ) :
    castCov f (fun r => g r + c) = castCov f g := by
  rw [castCov_comm, castCov_add_const_left, castCov_comm]

/-- **A constant factor passes through the covariance** in its first argument. -/
theorem castCov_smul_left (a : ℝ) (f g : R → ℝ) :
    castCov (fun r => a * f r) g = a * castCov f g := by
  simp only [castCov, castMean_mul_left, ← mul_sub, mul_assoc]

/-- **A constant factor passes through the covariance** in its second argument. -/
theorem castCov_smul_right (a : ℝ) (f g : R → ℝ) :
    castCov f (fun r => a * g r) = a * castCov f g := by
  rw [castCov_comm, castCov_smul_left, castCov_comm]

/-- **Covariance is additive** in its first argument. -/
theorem castCov_add_left (f h g : R → ℝ) :
    castCov (fun r => f r + h r) g = castCov f g + castCov h g := by
  unfold castCov
  rw [← castMean_add]
  simp only [castMean_add f h]
  congr 1
  funext r
  ring

/-- **Covariance is additive** in its second argument. -/
theorem castCov_add_right (f g h : R → ℝ) :
    castCov f (fun r => g r + h r) = castCov f g + castCov f h := by
  rw [castCov_comm, castCov_add_left, castCov_comm, castCov_comm h]

/-- Scaling a quantity by `a` scales its variance by `a²`. -/
theorem castVar_smul (a : ℝ) (f : R → ℝ) : castVar (fun r => a * f r) = a ^ 2 * castVar f := by
  simp only [castVar, castCov_smul_left, castCov_smul_right]
  ring

/-- Scaling a quantity by `a` scales its standard deviation by `|a|`. -/
theorem castSd_smul (a : ℝ) (f : R → ℝ) : castSd (fun r => a * f r) = |a| * castSd f := by
  rw [castSd, castVar_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, castSd]

/-- **The variance of a sum** `var(f + g) = var f + 2 cov(f, g) + var g`. -/
theorem castVar_add (f g : R → ℝ) :
    castVar (fun r => f r + g r) = castVar f + 2 * castCov f g + castVar g := by
  simp only [castVar, castCov_add_left, castCov_add_right, castCov_comm g f]
  ring

/-- Adding a constant leaves the variance unchanged. -/
theorem castVar_add_const [Nonempty R] (f : R → ℝ) (c : ℝ) :
    castVar (fun r => f r + c) = castVar f := by
  simp only [castVar, castCov_add_const_left, castCov_add_const_right]

/-! ### Median -/

/-- **A median of a quantity over the cast**: at most half of the roles lie strictly below `m`, and
at most half lie strictly above. On an even cast every value between the two middle values is a
median, so the paper's median is one value that satisfies this predicate. -/
def IsCastMedian (f : R → ℝ) (m : ℝ) : Prop :=
  2 * #{r | f r < m} ≤ Fintype.card R ∧ 2 * #{r | m < f r} ≤ Fintype.card R

/-- **Medians move with additive constants**: `m` is a median of `f` exactly when `m + c` is a
median of `f + c`. -/
theorem isCastMedian_add_const (f : R → ℝ) (m c : ℝ) :
    IsCastMedian (fun r => f r + c) (m + c) ↔ IsCastMedian f m := by
  simp only [IsCastMedian, add_lt_add_iff_right]

/-- **A constant quantity has its value as its only median**, on a nonempty cast. -/
theorem isCastMedian_const_iff [Nonempty R] {f : R → ℝ} {c : ℝ} (h : ∀ r, f r = c) (m : ℝ) :
    IsCastMedian f m ↔ m = c := by
  have hpos : 0 < Fintype.card R := Fintype.card_pos
  constructor
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : #{r | m < f r} = Fintype.card R := by
        rw [filter_true_of_mem fun r _ => by rw [h]; exact hlt, card_univ]
      omega
    · have : #{r | f r < m} = Fintype.card R := by
        rw [filter_true_of_mem fun r _ => by rw [h]; exact hgt, card_univ]
      omega
  · rintro rfl
    simp only [IsCastMedian, h, lt_self_iff_false, filter_false, card_empty, mul_zero,
      zero_le, and_self]

end LeanInterp.PersonaGeometry
