import LeanInterp.DifferentialTreatment.Covert
import LeanInterp.DifferentialTreatment.Product
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Hoeffding's inequality for independent replies, on a finite reply set

An auditor reads `n` independent replies and sums a score `g` with values in `[0, 1]` over
them. The total `∑ₖ g(yₖ)` concentrates around `n μ`, where `μ = E_p g = testMean p g` is the
mean of `g` under the reply law `p`. A **probability vector** is a nonnegative `p : Y → ℝ` of
total mass `1`; `p^⊗n` is the law of `n` independent replies. For an indicator `f`,
`testMean (p^⊗n) f` is the probability of the event. This file
proves the two tail bounds of Hoeffding's inequality for the product law `p^⊗n` of `Product.lean`,
stated with finite sums only.

* **Hoeffding's lemma, finite form** (`sum_mul_exp_le`): for a probability vector `p` and a score
  `g` in `[0, 1]` with mean `μ`, `∑ p(y) exp(t (g(y) - μ)) ≤ exp(t² / 8)`. It is Mathlib's
  Hoeffding lemma applied to the finite measure with weights `p`.
* **The exponential moment of a sum factorizes** (`sum_iidLaw_mul_prod`): under `p^⊗n` the mean of
  a product of per-reply factors is the `n`-th power of the mean of one factor.
* **Upper tail** (`testMean_iidLaw_sumAtLeast_le`): the total reaches `n (μ + s)` with probability
  at most `exp(-2 n s²)`.
* **Lower tail** (`testMean_iidLaw_sumAtMost_le`): the total falls to `n (μ - s)` with probability
  at most `exp(-2 n s²)`.

The proof of each tail is the Chernoff argument: bound the indicator of the event by an
exponential, factor the exponential moment over the independent replies, apply Hoeffding's lemma
to each factor, and choose the exponent `λ = 4 s`, which minimizes `n (λ² / 8 - λ s)` and gives
`-2 n s²`.

## Main declarations

* `sum_mul_exp_le`, `sum_iidLaw_mul_prod`.
* `sumAtLeast`, `sumAtMost`: the indicators of the two tail events.
* `testMean_iidLaw_sumAtLeast_le`, `testMean_iidLaw_sumAtMost_le`: the two tail bounds.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real MeasureTheory ProbabilityTheory

variable {Y : Type*} [Fintype Y]

/-- **Hoeffding's lemma, finite form.** For a probability vector `p` on a finite set and a score
`g` with values in `[0, 1]`, the exponential moment of the centered score is at most
`exp(t² / 8)`: `∑ p(y) exp(t (g(y) - E_p g)) ≤ exp(t² / 8)`. -/
theorem sum_mul_exp_le {p : Y → ℝ} (hp : IsProbabilityVector p) {g : Y → ℝ}
    (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ∑ y, p y * Real.exp (t * (g y - testMean p g)) ≤ Real.exp (t ^ 2 / 8) := by
  -- Mathlib states Hoeffding's lemma for measures, so give `Y` the discrete σ-algebra.
  let _ : MeasurableSpace Y := ⊤
  have mass : ∑ y, ENNReal.ofReal (p y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hp.1 y, hp.2, ENNReal.ofReal_one]
  -- The finite measure with weights `p`.
  set P : PMF Y := PMF.ofFintype (fun y => ENNReal.ofReal (p y)) mass
  have integral : ∀ f : Y → ℝ, ∫ y, f y ∂P.toMeasure = ∑ y, p y * f y := fun f => by
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 y), smul_eq_mul]
  have hoeffding := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := g) (a := 0) (b := 1)
    (Measurable.of_discrete).aemeasurable (ae_of_all _ hg)).mgf_le t
  rw [mgf, integral, integral g] at hoeffding
  -- Mathlib's variance proxy `((b - a) / 2)²` with `[a, b] = [0, 1]` gives `t² / 8`.
  have quarter_sq : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) * t ^ 2 / 2 = t ^ 2 / 8 := by
    norm_num
    ring
  rw [quarter_sq] at hoeffding
  simpa only [mul_comm t, testMean] using hoeffding

/-- **The exponential moment of independent replies factorizes.** Under the product law `p^⊗n`,
the mean of `∏ₖ h(yₖ)` is the `n`-th power of the mean of `h` under `p`. -/
theorem sum_iidLaw_mul_prod (p h : Y → ℝ) (n : ℕ) :
    ∑ ys, iidLaw p n ys * ∏ k, h (ys k) = (∑ y, p y * h y) ^ n := by
  have expand := Fintype.prod_sum fun (_ : Fin n) (y : Y) => p y * h y
  simp only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib] at expand
  rw [expand]
  rfl

/-- The indicator that a score `g`, summed over the replies, reaches the level `c`. -/
noncomputable def sumAtLeast (g : Y → ℝ) (c : ℝ) {n : ℕ} (ys : Fin n → Y) : ℝ :=
  if c ≤ ∑ k, g (ys k) then 1 else 0

/-- The indicator that a score `g`, summed over the replies, is at most the level `c`. -/
noncomputable def sumAtMost (g : Y → ℝ) (c : ℝ) {n : ℕ} (ys : Fin n → Y) : ℝ :=
  if ∑ k, g (ys k) ≤ c then 1 else 0

omit [Fintype Y] in
/-- **The Chernoff step.** For `λ ≥ 0` the indicator of `c ≤ S` is at most `exp(λ (S - c))`. -/
private theorem sumAtLeast_le_exp (g : Y → ℝ) (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ}
    (ys : Fin n → Y) : sumAtLeast g c ys ≤ Real.exp (lam * (∑ k, g (ys k) - c)) := by
  unfold sumAtLeast
  split_ifs with h
  · exact Real.one_le_exp (mul_nonneg hlam (by linarith))
  · exact (Real.exp_pos _).le

omit [Fintype Y] in
/-- The exponential of the centered sum, split into one factor per reply. -/
private theorem exp_centered_sum (g : Y → ℝ) (μ s lam : ℝ) {n : ℕ} (ys : Fin n → Y) :
    Real.exp (lam * (∑ k, g (ys k) - n * (μ + s))) =
      Real.exp (-(lam * n * s)) * ∏ k, Real.exp (lam * (g (ys k) - μ)) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Hoeffding's inequality, upper tail.** Draw `n` replies independently from a probability
vector `p`, and let the score `g` take values in `[0, 1]`. The total `∑ₖ g(yₖ)` reaches
`n (E_p g + s)` with probability at most `exp(-2 n s²)`, for every `s ≥ 0`. -/
theorem testMean_iidLaw_sumAtLeast_le {p : Y → ℝ} (hp : IsProbabilityVector p) {g : Y → ℝ}
    (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    testMean (iidLaw p n) (sumAtLeast g (n * (testMean p g + s))) ≤
      Real.exp (-2 * n * s ^ 2) := by
  set μ := testMean p g
  have lam : (0 : ℝ) ≤ 4 * s := by linarith
  have weight : ∀ ys, 0 ≤ iidLaw p n ys := (iidLaw_isProbabilityVector hp n).1
  -- One factor's exponential moment, by Hoeffding's lemma.
  have factor : ∑ y, p y * Real.exp (4 * s * (g y - μ)) ≤ Real.exp (2 * s ^ 2) := by
    refine (sum_mul_exp_le hp hg (4 * s)).trans_eq ?_
    congr 1
    ring
  have factor_nonneg : 0 ≤ ∑ y, p y * Real.exp (4 * s * (g y - μ)) :=
    sum_nonneg fun y _ => mul_nonneg (hp.1 y) (Real.exp_pos _).le
  calc testMean (iidLaw p n) (sumAtLeast g (n * (μ + s)))
      ≤ ∑ ys, iidLaw p n ys * (Real.exp (-(4 * s * n * s)) *
          ∏ k, Real.exp (4 * s * (g (ys k) - μ))) := by
        -- Chernoff step: the indicator is at most an exponential.
        refine sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left ?_ (weight ys)
        rw [← exp_centered_sum]
        exact sumAtLeast_le_exp g _ lam ys
    _ = Real.exp (-(4 * s * n * s)) * (∑ y, p y * Real.exp (4 * s * (g y - μ))) ^ n := by
        -- Factor the mean over the independent replies.
        rw [← sum_iidLaw_mul_prod, mul_sum]
        refine sum_congr rfl fun ys _ => ?_
        ring
    -- Hoeffding's lemma on each factor.
    _ ≤ Real.exp (-(4 * s * n * s)) * Real.exp (2 * s ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ factor_nonneg factor n) (Real.exp_pos _).le
    -- `-4 n s² + 2 n s² = -2 n s²`.
    _ = Real.exp (-2 * n * s ^ 2) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring

/-- **Hoeffding's inequality, lower tail.** Under the same hypotheses, the total `∑ₖ g(yₖ)` falls
to `n (E_p g - s)` or below with probability at most `exp(-2 n s²)`. It is the upper tail of the
complementary score `1 - g`. -/
theorem testMean_iidLaw_sumAtMost_le {p : Y → ℝ} (hp : IsProbabilityVector p) {g : Y → ℝ}
    (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    testMean (iidLaw p n) (sumAtMost g (n * (testMean p g - s))) ≤
      Real.exp (-2 * n * s ^ 2) := by
  have hg' : ∀ y, 1 - g y ∈ Set.Icc (0 : ℝ) 1 := fun y => ⟨by linarith [(hg y).2],
    by linarith [(hg y).1]⟩
  have mean' : testMean p (fun y => 1 - g y) = 1 - testMean p g := by
    simp only [testMean, mul_sub, mul_one, sum_sub_distrib, hp.2]
  have same : (sumAtMost g (n * (testMean p g - s)) : (Fin n → Y) → ℝ) =
      sumAtLeast (fun y => 1 - g y) (n * (testMean p (fun y => 1 - g y) + s)) := by
    funext ys
    unfold sumAtMost sumAtLeast
    rw [mean', sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  rw [same]
  exact testMean_iidLaw_sumAtLeast_le hp hg' hs n

end LeanInterp.DifferentialTreatment
