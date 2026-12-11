import LeanInterp.External.RLTheory.Convergence

/-!
# Bridge: convergence of stochastic training (rl-theory-in-lean)

Training a model by stochastic gradient descent updates parameters with a decreasing step size
`α n`. The standard convergence argument tracks a nonnegative error `f n` (a distance to the
optimum, or a Lyapunov value) that shrinks in conditional expectation, up to a noise term of order
`(α n)²`. Zhang's Robbins-Siegmund theorem, ported in
`LeanInterp/External/RLTheory/Convergence.lean`, turns that recursion into almost-sure
convergence `f n → 0`.

This file states the step-size condition as a structure, proves that the harmonic step sizes
`1 / (n + 1)` meet it, restates the theorem for such step sizes, and checks on a concrete
recursion that the hypotheses hold in a nontrivial case.

## Main declarations

* `RobbinsMonro`: the Robbins-Monro step-size conditions `α n > 0`, `∑ α n = ∞`, `∑ (α n)² < ∞`.
  Original: `StochasticApproximation.RobbinsMonro` in
  `RLTheory/StochasticApproximation/StepSize.lean` (rl-theory-in-lean, MIT), there a class.
* `harmonic_robbinsMonro`: the step sizes `1 / (n + 1)` are Robbins-Monro.
* `converges_of_robbinsMonro`: nonnegative errors that contract in conditional expectation under
  Robbins-Monro step sizes converge to `0` almost surely.
* `example_converges`: a concrete nonzero recursion meeting every hypothesis, with limit `0`.
-/

namespace LeanInterp.Bridges

open MeasureTheory Filter Finset
open scoped Topology

/-- **Robbins-Monro step sizes.** A sequence of positive step sizes whose sum diverges and whose
squares have a finite sum. The steps are large enough to reach any target and small enough to damp
the noise. Ported from `StochasticApproximation.RobbinsMonro` in
`RLTheory/StochasticApproximation/StepSize.lean` (rl-theory-in-lean, MIT). -/
structure RobbinsMonro (α : ℕ → ℝ) : Prop where
  /-- Every step size is positive. -/
  pos : ∀ n, 0 < α n
  /-- The step sizes sum to infinity. -/
  sum : Tendsto (fun n => ∑ k ∈ range n, α k) atTop atTop
  /-- The squares of the step sizes have a finite sum. -/
  sqsum : Summable fun n => α n ^ 2

/-- **The harmonic step sizes `1 / (n + 1)` are Robbins-Monro.** The harmonic series diverges and
the sum of inverse squares converges. -/
theorem harmonic_robbinsMonro : RobbinsMonro fun n : ℕ => 1 / ((n : ℝ) + 1) where
  pos n := by positivity
  sum := Real.tendsto_sum_range_one_div_nat_succ_atTop
  sqsum := by
    have h : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 :=
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
        |>.congr fun n => by push_cast; rfl
    exact h.congr fun n => by rw [one_div_pow]

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {f : ℕ → Ω → ℝ}

/-- **Stochastic training converges.** Let `f n ≥ 0` be an adapted integrable error with
`E[f (n+1) | ℱ n] ≤ (1 - α n) f n + C (α n)²` for Robbins-Monro step sizes `α`. Then `f n → 0`
almost surely. Nothing here is specific to reinforcement learning: this is the generic convergence
step of stochastic approximation, from Zhang's Robbins-Siegmund theorem. -/
theorem converges_of_robbinsMonro (hAdapt : Adapted ℱ f) (hfm : ∀ n, Measurable (f n))
    (hfInt : ∀ n, Integrable (f n) μ) (hfnonneg : ∀ n, 0 ≤ᵐ[μ] f n) {α : ℕ → ℝ}
    (hα : RobbinsMonro α)
    (hdrift : ∃ C ≥ 0, ∀ n, μ[f (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => (1 - α n) * f n ω + C * α n ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) :=
  External.RLTheory.ae_tendsto_zero_of_almost_supermartingale hAdapt hfm hfInt hfnonneg hα.pos
    hα.sum hα.sqsum hdrift

/-- **The error recursion `a (n+1) ≤ (1 - 1/(n+1)) a n + 2/(n+1)²` holds for `a n = 1/(n+1)`.**
The arithmetic behind `example_converges`. -/
private theorem harmonic_drift (n : ℕ) :
    1 / ((n + 1 : ℕ) + 1 : ℝ) ≤
      (1 - 1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) + 2 * (1 / ((n : ℝ) + 1)) ^ 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrhs : (1 - 1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) + 2 * (1 / ((n : ℝ) + 1)) ^ 2 =
      ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 := by
    field_simp
    ring
  rw [hrhs]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (n : ℝ)]

/-- **Sanity: the hypotheses of `converges_of_robbinsMonro` hold in a nontrivial case.** On a
one-point probability space, the nonzero error `f n = 1 / (n + 1)` with harmonic step sizes and
`C = 2` satisfies the drift inequality, and the conclusion `f n → 0` holds. The step-size and drift
hypotheses are not vacuous. -/
theorem example_converges :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (f : ℕ → Unit → ℝ),
      (∀ n, f n () ≠ 0) ∧ (∀ n, 0 ≤ᵐ[μ] f n) ∧ Adapted ℱ f ∧
      (∃ C ≥ 0, ∀ n, μ[f (n + 1) | ℱ n] ≤ᵐ[μ]
        fun ω => (1 - 1 / ((n : ℝ) + 1)) * f n ω + C * (1 / ((n : ℝ) + 1)) ^ 2) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ ((1 : ℝ) / ((n : ℝ) + 1)) := fun n => by positivity
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := Filtration.const ℕ ⊥ bot_le
  let f : ℕ → Unit → ℝ := fun n _ => 1 / ((n : ℝ) + 1)
  let μ : Measure Unit := Measure.dirac ()
  have hdrift : ∃ C ≥ 0, ∀ n, μ[f (n + 1) | ℱ n] ≤ᵐ[μ]
      fun ω => (1 - 1 / ((n : ℝ) + 1)) * f n ω + C * (1 / ((n : ℝ) + 1)) ^ 2 := by
    refine ⟨2, by norm_num, fun n => ?_⟩
    have hcond := condExp_const (μ := μ) (ℱ.le n) (1 / (((n + 1 : ℕ) : ℝ) + 1))
    rw [show f (n + 1) = fun _ => 1 / (((n + 1 : ℕ) : ℝ) + 1) from rfl, hcond]
    exact Filter.Eventually.of_forall fun _ => harmonic_drift n
  have hmeas : ∀ n, Measurable (f n) := fun n => measurable_const
  have hconv := converges_of_robbinsMonro (μ := μ) (ℱ := ℱ) (f := f)
    (fun n => measurable_const) hmeas
    (fun n => integrable_const _) (fun n => Filter.Eventually.of_forall fun _ => hnonneg n)
    harmonic_robbinsMonro hdrift
  exact ⟨μ, inferInstance, ℱ, f, fun n => by positivity,
    fun n => Filter.Eventually.of_forall fun _ => hnonneg n, fun n => measurable_const, hdrift,
    hconv⟩

end LeanInterp.Bridges
