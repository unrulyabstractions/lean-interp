import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The square root of the Jensen-Shannon divergence is a metric

The **Jensen-Shannon divergence** of two finite distributions `p` and `q` is
`JS(p, q) = H(m) - (H(p) + H(q)) / 2`, where `m = (p + q) / 2` is their midpoint and `H` is
Shannon entropy with the natural logarithm. It is symmetric and nonnegative. It is zero only
when `p = q`. It fails the triangle inequality, but its square root satisfies it. This is the
theorem of Endres and Schindelin (2003, *A new metric for probability distributions*).

The paper formalized in `LeanInterp/Wanderings` uses this fact twice. Equation 4.5 compares
continuation distributions with "a probability metric like Jensen-Shannon Distance", and
Section 6 says the Jensen-Shannon distance can measure the size of a gap because it obeys the
triangle inequality. This file proves that it does. It imports only Mathlib.

A kernel `K` is *conditionally negative definite* when `∑_i ∑_j c_i c_j K(x_i, x_j) ≤ 0` for
all points `x_i` and all real weights `c_i` that sum to zero. It is *conditionally positive
definite* when the same sums are `≥ 0`, and *positive definite* when they are `≥ 0` for all
weights.

We prove it for nonnegative vectors on a finite set. The proof follows the negative-definite
route of Fuglede and Topsøe (2004), in the language of Berg, Christensen and Ressel
(*Harmonic Analysis on Semigroups*, 1984). It has four steps.

1. The kernel `1 / (α + β·x + β·y)` is positive definite. We write it as an integral of
   `r ^ (α - 1) * r ^ (β·x) * r ^ (β·y)` over `r ∈ (0, 1]`.
2. For `s ≥ 0`, `s log s` is an integral over `t ∈ [0, 1]` of `s (s - 1) / (1 - t + t s)`.
   Up to terms that are affine in `s`, the integrand is a positive multiple of the kernel of
   step 1, with `α = 1 - t` and `β = t`. So `∑ c_i c_j φ(x_i + x_j) ≥ 0` whenever
   `∑ c_i = 0`, with `φ(s) = s log s`.
3. Hence `JS` is conditionally negative definite: `∑ c_i c_j JS(P_i, P_j) ≤ 0` whenever
   `∑ c_i = 0`.
4. On three points, this inequality with weights `(-(s + t), s, t)` gives
   `s t JS(p, r) ≤ (s + t)(s JS(q, p) + t JS(q, r))` for all real `s, t`. Some algebra then
   gives the triangle inequality for `√JS`.

Main declarations:

* `JensenShannon.jsDivergence`: the divergence.
* `JensenShannon.jsDivergence_nonneg`, `jsDivergence_comm`, `jsDivergence_self`,
  `jsDivergence_eq_zero_iff`: its basic properties.
* `JensenShannon.sum_mul_mul_div_nonneg`: step 1.
* `JensenShannon.mul_log_eq_integral`, `JensenShannon.sum_mul_mul_mul_log_nonneg`: step 2.
* `JensenShannon.sum_mul_mul_jsDivergence_nonpos`: step 3, conditional negative definiteness.
* `JensenShannon.three_point`, `JensenShannon.sqrt_le_of_three_point`: step 4.
* `JensenShannon.sqrt_jsDivergence_triangle`: the triangle inequality for `√JS`.
* `JensenShannon.jsDivergence_triangle_example`: a sanity check on three distinct
  distributions at positive distance from one another.
-/

namespace JensenShannon

open Real Finset MeasureTheory Set

variable {ι : Type*} [Fintype ι]

/-! ### The divergence and its basic properties -/

/-- **The Jensen-Shannon divergence** of two vectors on a finite set `ι`:
`JS(p, q) = ∑_k [φ(p k) / 2 + φ(q k) / 2 - φ((p k + q k) / 2)]`, with `φ(s) = s log s`.
For probability vectors this is `H(m) - (H(p) + H(q)) / 2`, where `m = (p + q) / 2` and `H` is
Shannon entropy in nats. The definition accepts any real vectors, but it means something
only for nonnegative ones, and every theorem below assumes that. -/
noncomputable def jsDivergence (p q : ι → ℝ) : ℝ :=
  ∑ k, (p k * log (p k) / 2 + q k * log (q k) / 2 - (p k + q k) / 2 * log ((p k + q k) / 2))

/-- The divergence of a vector from itself is zero. -/
@[simp] theorem jsDivergence_self (p : ι → ℝ) : jsDivergence p p = 0 := by
  unfold jsDivergence
  refine Finset.sum_eq_zero fun k _ => ?_
  have halves : (p k + p k) / 2 = p k := by ring
  rw [halves]
  ring

/-- The divergence is symmetric. -/
theorem jsDivergence_comm (p q : ι → ℝ) : jsDivergence p q = jsDivergence q p := by
  unfold jsDivergence
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm (q k) (p k)]
  ring

/-- The midpoint of `x` and `y`, written with the weights `1/2` that Mathlib's convexity
lemmas use. -/
private theorem half_smul_add_half_smul (x y : ℝ) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (x + y) / 2 := by
  simp only [smul_eq_mul]; ring

/-- One summand of the divergence, at a coordinate where the entries are `x` and `y`. It is
the gap in Jensen's inequality for the convex function `s ↦ s log s`. -/
private theorem midpoint_term_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x * log x / 2 + y * log y / 2 - (x + y) / 2 * log ((x + y) / 2) := by
  -- Jensen's inequality with weights `1/2` and `1/2`, which are nonnegative and sum to `1`.
  have jensen := convexOn_mul_log.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [half_smul_add_half_smul] at jensen
  simp only [smul_eq_mul] at jensen
  linarith

/-- **The divergence is nonnegative** on nonnegative vectors, by Jensen's inequality for the
convex function `s ↦ s log s`. -/
theorem jsDivergence_nonneg {p q : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    0 ≤ jsDivergence p q :=
  Finset.sum_nonneg fun k _ => midpoint_term_nonneg (hp k) (hq k)

/-- **The divergence vanishes only on equal vectors** (for nonnegative vectors). This follows
from the strict convexity of `s ↦ s log s`. -/
theorem jsDivergence_eq_zero_iff {p q : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    jsDivergence p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      fun k _ => midpoint_term_nonneg (hp k) (hq k)).1 hzero
    funext k
    by_contra hne
    -- Strict Jensen with weights `1/2` and `1/2`, which are positive and sum to `1`.
    have strict := strictConvexOn_mul_log.2 (Set.mem_Ici.2 (hp k)) (Set.mem_Ici.2 (hq k)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [half_smul_add_half_smul] at strict
    simp only [smul_eq_mul] at strict
    have := each k (Finset.mem_univ k)
    linarith
  · rintro rfl
    exact jsDivergence_self p

/-! ### Double sums against weights that sum to zero -/

variable {κ : Type*} [Fintype κ]

/-- A double sum `∑_i ∑_j c_i c_j (a_i + a_j)` vanishes when the weights `c` sum to zero.
Such terms drop out of every conditional definiteness argument below. -/
theorem sum_mul_mul_add_eq_zero (c a : κ → ℝ) (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * (a i + a j) = 0 := by
  have split : ∀ i j, c i * c j * (a i + a j) = (c i * a i) * c j + c i * (c j * a j) :=
    fun i j => by ring
  simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hc,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- A double sum `∑_i ∑_j c_i c_j` is `(∑_i c_i)²`, so it vanishes when the weights sum to
zero. -/
theorem sum_mul_mul_eq_zero (c : κ → ℝ) (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j = 0 := by
  simp only [← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero]

/-- A double sum of integrals over `[0, 1]` is the integral of the double sum, when every
integrand is integrable. -/
theorem sum_sum_integral_eq {f : κ → κ → ℝ → ℝ}
    (hf : ∀ i j, IntervalIntegrable (f i j) volume 0 1) :
    ∑ i, ∑ j, ∫ r in (0 : ℝ)..1, f i j r = ∫ r in (0 : ℝ)..1, ∑ i, ∑ j, f i j r := by
  have inner : ∀ i, IntervalIntegrable (fun r => ∑ j, f i j r) volume 0 1 := fun i => by
    have summed := IntervalIntegrable.sum Finset.univ fun j _ => hf i j
    rwa [Finset.sum_fn] at summed
  rw [intervalIntegral.integral_finsetSum fun i _ => inner i]
  exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_finsetSum fun j _ => hf i j).symm

/-! ### Step 1: a positive definite kernel -/

/-- The integral `∫_0^1 r ^ (e - 1) dr = 1 / e` for `e > 0`. -/
private theorem integral_rpow_sub_one {e : ℝ} (he : 0 < e) :
    ∫ r in (0 : ℝ)..1, r ^ (e - 1) = 1 / e := by
  rw [integral_rpow (Or.inl (by linarith))]
  have shift : e - 1 + 1 = e := by ring
  rw [shift, one_rpow, zero_rpow he.ne']
  ring

/-- On `r > 0`, the double sum of `c_i c_j r ^ (α + β·x_i + β·x_j - 1)` equals
`r ^ (α - 1) (∑_i c_i r ^ (β·x_i))²`, a nonnegative multiple of a square. -/
private theorem sum_rpow_eq_sq {r : ℝ} (hr : 0 < r) (c x : κ → ℝ) (α β : ℝ) :
    ∑ i, ∑ j, c i * c j * r ^ (α + β * x i + β * x j - 1) =
      r ^ (α - 1) * (∑ i, c i * r ^ (β * x i)) ^ 2 := by
  have factor : ∀ i j, c i * c j * r ^ (α + β * x i + β * x j - 1) =
      r ^ (α - 1) * ((c i * r ^ (β * x i)) * (c j * r ^ (β * x j))) := by
    intro i j
    have exponent : α + β * x i + β * x j - 1 = (α - 1) + β * x i + β * x j := by ring
    rw [exponent, rpow_add hr, rpow_add hr]
    ring
  simp only [factor, ← Finset.mul_sum, sq, Finset.sum_mul_sum]

/-- **Step 1: the kernel `1 / (α + β x + β y)` is positive definite** on `x, y ≥ 0`, for
`α > 0` and `β ≥ 0`. For every real weights `c`, `∑_i ∑_j c_i c_j / (α + β x_i + β x_j) ≥ 0`.
We write each entry as `∫_0^1 r ^ (α + β x_i + β x_j - 1) dr`; the integrand of the double sum
is then a square. -/
theorem sum_mul_mul_div_nonneg (c x : κ → ℝ) (hx : ∀ i, 0 ≤ x i) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) : 0 ≤ ∑ i, ∑ j, c i * c j / (α + β * x i + β * x j) := by
  have hpos : ∀ i j, 0 < α + β * x i + β * x j := fun i j => by
    have := mul_nonneg hβ (hx i)
    have := mul_nonneg hβ (hx j)
    linarith
  have hint : ∀ i j, IntervalIntegrable
      (fun r : ℝ => c i * c j * r ^ (α + β * x i + β * x j - 1)) volume 0 1 := fun i j =>
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [hpos i j])).const_mul _
  have asIntegral : ∑ i, ∑ j, c i * c j / (α + β * x i + β * x j) =
      ∫ r in (0 : ℝ)..1, ∑ i, ∑ j, c i * c j * r ^ (α + β * x i + β * x j - 1) := by
    rw [← sum_sum_integral_eq hint]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow_sub_one (hpos i j)]
    ring
  rw [asIntegral, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_nonneg measurableSet_Ioc fun r hr => ?_
  rw [sum_rpow_eq_sq hr.1 c x α β]
  exact mul_nonneg (rpow_nonneg hr.1.le _) (sq_nonneg _)

/-! ### Step 2: an integral formula for `s log s` -/

/-- The integrand `s (s - 1) / (1 - t + t s)` whose integral over `t ∈ [0, 1]` is `s log s`. -/
noncomputable def mulLogIntegrand (s t : ℝ) : ℝ := s * (s - 1) / (1 - t + t * s)

/-- The denominator `1 - t + t s` is positive for `t ∈ [0, 1]` and `s > 0`: it is a convex
combination of `1` and `s`. -/
private theorem denominator_pos {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - t + t * s := by
  rcases ht0.eq_or_lt with rfl | ht
  · norm_num
  · have := mul_pos ht hs
    linarith

/-- The integrand of step 2 is continuous on `[0, 1]` for `s > 0`, since its denominator does
not vanish there. -/
private theorem mulLogIntegrand_continuousOn {s : ℝ} (hs : 0 < s) :
    ContinuousOn (mulLogIntegrand s) (uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hden : Continuous fun t : ℝ => 1 - t + t * s :=
    (continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)
  exact continuousOn_const.div hden.continuousOn fun t ht => (denominator_pos hs ht.1 ht.2).ne'

/-- **Step 2: `s log s = ∫_0^1 s (s - 1) / (1 - t + t s) dt`** for `s ≥ 0`. The integrand is
the derivative in `t` of `s log (1 - t + t s)`. -/
theorem mul_log_eq_integral {s : ℝ} (hs : 0 ≤ s) :
    s * log s = ∫ t in (0 : ℝ)..1, mulLogIntegrand s t := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [mulLogIntegrand]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => s * log (1 - t + t * s))
      (mulLogIntegrand s t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hden := denominator_pos hs ht.1 ht.2
    have inner : HasDerivAt (fun t : ℝ => 1 - t + t * s) (s - 1) t := by
      have h := ((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).mul_const s)
      convert h using 1
      ring
    convert (inner.log hden.ne').const_mul s using 1
    unfold mulLogIntegrand
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (mulLogIntegrand_continuousOn hs).intervalIntegrable]
  simp

/-- The integrand of step 2 is integrable on `[0, 1]` for every `s ≥ 0`. -/
private theorem mulLogIntegrand_intervalIntegrable {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (mulLogIntegrand s) volume 0 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · have vanishes : mulLogIntegrand 0 = fun _ => 0 := by
      funext t
      simp [mulLogIntegrand]
    rw [vanishes]
    exact intervalIntegrable_const
  exact (mulLogIntegrand_continuousOn hs).intervalIntegrable

/-- For `t ∈ (0, 1)` and `s ≥ 0`, the integrand splits into a part linear in `s` and a
positive multiple of the kernel of step 1:
`s (s - 1) / (1 - t + t s) = s / t - 1 / t² + (1 - t) / t² · 1 / (1 - t + t s)`. -/
private theorem mulLogIntegrand_split {s t : ℝ} (hs : 0 ≤ s) (ht0 : 0 < t) (ht1 : t < 1) :
    mulLogIntegrand s t = s / t - 1 / t ^ 2 + (1 - t) / t ^ 2 * (1 / (1 - t + t * s)) := by
  have hden : 0 < 1 - t + t * s := by nlinarith
  unfold mulLogIntegrand
  field_simp
  ring

/-- **Step 2, conclusion: `φ(x + y)` is conditionally positive definite** for
`φ(s) = s log s` on `x, y ≥ 0`. If the weights `c` sum to zero, then
`∑_i ∑_j c_i c_j φ(x_i + x_j) ≥ 0`. -/
theorem sum_mul_mul_mul_log_nonneg (c x : κ → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : ∑ i, c i = 0) :
    0 ≤ ∑ i, ∑ j, c i * c j * ((x i + x j) * log (x i + x j)) := by
  have hsum : ∀ i j, 0 ≤ x i + x j := fun i j => add_nonneg (hx i) (hx j)
  have hint : ∀ i j, IntervalIntegrable
      (fun t => c i * c j * mulLogIntegrand (x i + x j) t) volume 0 1 := fun i j =>
    (mulLogIntegrand_intervalIntegrable (hsum i j)).const_mul _
  have asIntegral : ∑ i, ∑ j, c i * c j * ((x i + x j) * log (x i + x j)) =
      ∫ t in (0 : ℝ)..1, ∑ i, ∑ j, c i * c j * mulLogIntegrand (x i + x j) t := by
    rw [← sum_sum_integral_eq hint]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, ← mul_log_eq_integral (hsum i j)]
  rw [asIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
  have split : ∀ i j, c i * c j * mulLogIntegrand (x i + x j) t =
      1 / t * (c i * c j * (x i + x j)) - 1 / t ^ 2 * (c i * c j) +
        (1 - t) / t ^ 2 * (c i * c j / (1 - t + t * x i + t * x j)) := by
    intro i j
    rw [mulLogIntegrand_split (hsum i j) ht.1 ht.2]
    have regroup : 1 - t + t * (x i + x j) = 1 - t + t * x i + t * x j := by ring
    rw [regroup]
    ring
  have linearPart : ∑ i, ∑ j, 1 / t * (c i * c j * (x i + x j)) = 0 := by
    simp_rw [← Finset.mul_sum, sum_mul_mul_add_eq_zero c x hc, mul_zero]
  have constantPart : ∑ i, ∑ j, 1 / t ^ 2 * (c i * c j) = 0 :=
    calc ∑ i, ∑ j, 1 / t ^ 2 * (c i * c j) = 1 / t ^ 2 * ∑ i, ∑ j, c i * c j := by
          simp_rw [Finset.mul_sum]
      _ = 0 := by rw [sum_mul_mul_eq_zero c hc, mul_zero]
  have kernelPart : ∑ i, ∑ j, (1 - t) / t ^ 2 * (c i * c j / (1 - t + t * x i + t * x j)) =
      (1 - t) / t ^ 2 * ∑ i, ∑ j, c i * c j / (1 - t + t * x i + t * x j) := by
    simp_rw [Finset.mul_sum]
  simp only [split, Finset.sum_add_distrib, Finset.sum_sub_distrib, linearPart, constantPart,
    kernelPart, sub_zero, zero_add]
  have weight : 0 ≤ (1 - t) / t ^ 2 := div_nonneg (by linarith [ht.2]) (sq_nonneg t)
  exact mul_nonneg weight (sum_mul_mul_div_nonneg c x hx (by linarith [ht.2]) ht.1.le)

/-! ### Step 3: the divergence is conditionally negative definite -/

/-- **Step 3: the Jensen-Shannon divergence is conditionally negative definite.** For
nonnegative vectors `P_i` and real weights `c_i` that sum to zero,
`∑_i ∑_j c_i c_j JS(P_i, P_j) ≤ 0`. The entropy terms of `P_i` and `P_j` drop out because the
weights sum to zero; what is left is step 2 at each coordinate, with `x_i = P_i k / 2`. -/
theorem sum_mul_mul_jsDivergence_nonpos (P : κ → ι → ℝ) (hP : ∀ i k, 0 ≤ P i k) (c : κ → ℝ)
    (hc : ∑ i, c i = 0) : ∑ i, ∑ j, c i * c j * jsDivergence (P i) (P j) ≤ 0 := by
  have swap : ∑ i, ∑ j, c i * c j * jsDivergence (P i) (P j) =
      ∑ k, ∑ i, ∑ j, c i * c j * (P i k * log (P i k) / 2 + P j k * log (P j k) / 2 -
        (P i k + P j k) / 2 * log ((P i k + P j k) / 2)) := by
    simp only [jsDivergence, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  rw [swap]
  refine Finset.sum_nonpos fun k _ => ?_
  have halve : ∀ i j, (P i k + P j k) / 2 = P i k / 2 + P j k / 2 := fun i j => by ring
  have split : ∀ i j, c i * c j * (P i k * log (P i k) / 2 + P j k * log (P j k) / 2 -
      (P i k + P j k) / 2 * log ((P i k + P j k) / 2)) =
        c i * c j * (P i k * log (P i k) / 2 + P j k * log (P j k) / 2) -
          c i * c j * ((P i k / 2 + P j k / 2) * log (P i k / 2 + P j k / 2)) := by
    intro i j
    rw [halve]
    ring
  simp only [split, Finset.sum_sub_distrib,
    sum_mul_mul_add_eq_zero c (fun i => P i k * log (P i k) / 2) hc, zero_sub, neg_nonpos]
  exact sum_mul_mul_mul_log_nonneg c (fun i => P i k / 2) (fun i => by linarith [hP i k]) hc

/-! ### Step 4: three points give the triangle inequality -/

/-- **The three-point inequality.** For nonnegative vectors `p, q, r` and all real `s, t`,
`s t JS(p, r) ≤ (s + t) (s JS(q, p) + t JS(q, r))`. This is step 3 on the three points
`q, p, r` with weights `(-(s + t), s, t)`. -/
theorem three_point (p q r : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (hr : ∀ k, 0 ≤ r k) (s t : ℝ) :
    s * t * jsDivergence p r ≤ (s + t) * (s * jsDivergence q p + t * jsDivergence q r) := by
  have hP : ∀ i k, 0 ≤ (![q, p, r] : Fin 3 → ι → ℝ) i k := by
    intro i k
    fin_cases i
    · exact hq k
    · exact hp k
    · exact hr k
  have cnd := sum_mul_mul_jsDivergence_nonpos ![q, p, r] hP ![-(s + t), s, t] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    ring)
  simp only [Fin.sum_univ_three, Matrix.cons_val, jsDivergence_self] at cnd
  rw [jsDivergence_comm p q, jsDivergence_comm r q, jsDivergence_comm r p] at cnd
  linarith

/-- The algebra behind step 4. If `a, b ≥ 0` and `s t D ≤ (s + t) (s a + t b)` for all real
`s, t`, then `√D ≤ √a + √b`. With `s = √b` and `t = √a` this is the claim when `a b > 0`; when
`a` or `b` is zero, a large `s` or `t` rules out `D` above the other one. -/
theorem sqrt_le_of_three_point {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s t : ℝ, s * t * D ≤ (s + t) * (s * a + t * b)) : √D ≤ √a + √b := by
  rw [sqrt_le_left (add_nonneg (sqrt_nonneg a) (sqrt_nonneg b))]
  have sqa := sq_sqrt ha
  have sqb := sq_sqrt hb
  rcases ha.eq_or_lt with rfl | ha'
  · by_contra hlt
    have key := h (b + 1) (D - b)
    simp only [sqrt_zero, zero_add, sq_sqrt hb] at hlt
    nlinarith
  rcases hb.eq_or_lt with rfl | hb'
  · by_contra hlt
    have key := h (D - a) (a + 1)
    simp only [sqrt_zero, add_zero, sq_sqrt ha] at hlt
    nlinarith
  have key := h (√b) (√a)
  have sqrtA_pos := sqrt_pos.2 ha'
  have sqrtB_pos := sqrt_pos.2 hb'
  -- Expand with `a = (√a)²` and `b = (√b)²`; the coefficients are those of that substitution.
  have expand : (√b + √a) * (√b * a + √a * b) = √b * √a * (√a + √b) ^ 2 := by
    linear_combination (-(√b ^ 2 + √b * √a)) * sqa + (-(√b * √a + √a ^ 2)) * sqb
  rw [expand] at key
  -- Now `√b √a D ≤ √b √a (√a + √b)²` with `√b √a > 0`.
  have productPos : 0 < √b * √a := mul_pos sqrtB_pos sqrtA_pos
  nlinarith

/-- **The triangle inequality for `√JS`** (Endres and Schindelin, 2003). For nonnegative
vectors `p, q, r` on a finite set, `√JS(p, r) ≤ √JS(p, q) + √JS(q, r)`. -/
theorem sqrt_jsDivergence_triangle (p q r : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (hr : ∀ k, 0 ≤ r k) :
    √(jsDivergence p r) ≤ √(jsDivergence p q) + √(jsDivergence q r) := by
  rw [jsDivergence_comm p q]
  exact sqrt_le_of_three_point (jsDivergence_nonneg hq hp) (jsDivergence_nonneg hq hr)
    (three_point p q r hp hq hr)

/-! ### A sanity check -/

/-- **Sanity check.** The theorem applies in a case that is not trivial. The three
distributions `(1, 0)`, `(1/2, 1/2)` and `(0, 1)` on two outcomes are nonnegative, every pair
of them has positive divergence, and the triangle inequality holds for them. -/
theorem jsDivergence_triangle_example :
    let p : Fin 2 → ℝ := ![1, 0]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let r : Fin 2 → ℝ := ![0, 1]
    0 < jsDivergence p q ∧ 0 < jsDivergence q r ∧ 0 < jsDivergence p r ∧
      √(jsDivergence p r) ≤ √(jsDivergence p q) + √(jsDivergence q r) := by
  intro p q r
  have hp : ∀ k, 0 ≤ p k := fun k => by fin_cases k <;> norm_num [p]
  have hq : ∀ k, 0 ≤ q k := fun k => by fin_cases k <;> norm_num [q]
  have hr : ∀ k, 0 ≤ r k := fun k => by fin_cases k <;> norm_num [r]
  have positive : ∀ {u v : Fin 2 → ℝ}, (∀ k, 0 ≤ u k) → (∀ k, 0 ≤ v k) → u 0 ≠ v 0 →
      0 < jsDivergence u v := fun hu hv hne =>
    (jsDivergence_nonneg hu hv).lt_of_ne fun h =>
      hne (congrFun ((jsDivergence_eq_zero_iff hu hv).1 h.symm) 0)
  exact ⟨positive hp hq (by norm_num [p, q]), positive hq hr (by norm_num [q, r]),
    positive hp hr (by norm_num [p, r]), sqrt_jsDivergence_triangle p q r hp hq hr⟩

end JensenShannon
