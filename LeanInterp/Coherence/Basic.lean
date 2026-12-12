import Mathlib.Probability.ProbabilityMassFunction.Integrals
import LeanInterp.Common.Information

/-!
# Finite distributions as Mathlib measures

The repository works with distributions on a finite set as plain vectors of weights. Mathlib
works with measures. This file is the dictionary between the two, used by every coherence proof
in `LeanInterp/Coherence/`.

A `PMF` on a finite type `A` gives a measure `P.toMeasure`. Its **weights** are the real numbers
`P(a)`. We prove three facts.

* The measure of a point is its weight (`toMeasure_real_singleton`).
* The integral of `f` is the weighted sum `∑ P(a) f(a)` (`integral_eq_sum_weights`).
* `P ≪ Q` as measures exactly when every zero weight of `Q` is a zero weight of `P`
  (`absolutelyContinuous_iff`).

A function that is equal almost everywhere to another agrees with it at every point of positive
mass (`eq_of_ae_eq_of_ne_zero`). With full support, almost-everywhere equality is plain equality.

The σ-algebra on `A` is any one in which points are measurable. On a finite type this makes every
set measurable.
-/

namespace LeanInterp.Coherence

open MeasureTheory Finset

variable {A : Type*}

/-- The **weights** of a distribution: the probability `P(a)` of each outcome, as a real number.
This is how the repository stores a distribution. -/
noncomputable def weights (P : PMF A) : A → ℝ := fun a => (P a).toReal

/-- The weights of a `PMF` are nonnegative. -/
theorem weights_nonneg (P : PMF A) (a : A) : 0 ≤ weights P a := ENNReal.toReal_nonneg

section Finite

variable [Fintype A]

/-- The weights of a `PMF` form a probability vector. -/
theorem weights_isProbabilityVector (P : PMF A) : IsProbabilityVector (weights P) :=
  isProbabilityVector_pmf P

/-- The weights of the `PMF` built from a probability vector are that vector. -/
@[simp] theorem weights_toPMF {p : A → ℝ} (hp : IsProbabilityVector p) : weights hp.toPMF = p :=
  funext hp.toPMF_toReal

end Finite

/-- **Almost everywhere is everywhere on atoms.** Two functions equal almost everywhere agree at
every outcome of positive mass. -/
theorem eq_of_ae_eq_of_ne_zero [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ}
    (h : f =ᵐ[μ] g) {a : A} (ha : μ {a} ≠ 0) : f a = g a := by
  by_contra hne
  have hbad : μ {x | f x ≠ g x} = 0 := ae_iff.1 h
  exact ha (measure_mono_null (Set.singleton_subset_iff.2 hne) hbad)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The measure of a single outcome is its weight. -/
theorem toMeasure_real_singleton (P : PMF A) (a : A) : P.toMeasure.real {a} = weights P a := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton P a (measurableSet_singleton a), weights]

/-- The measure of a finite set of outcomes is the sum of their weights. -/
theorem toMeasure_real_finset (P : PMF A) (s : Finset A) :
    P.toMeasure.real (s : Set A) = ∑ a ∈ s, weights P a := by
  rw [measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun a _ => P.apply_ne_top a]
  rfl

/-- **The integral under a finite distribution is the weighted sum** `∑ P(a) f(a)`. -/
theorem integral_eq_sum_weights [Fintype A] (P : PMF A) (f : A → ℝ) :
    ∫ a, f a ∂P.toMeasure = ∑ a, weights P a * f a := by
  rw [PMF.integral_eq_sum]
  rfl

/-- Every real function is integrable under a finite distribution. -/
theorem integrable_of_fintype [Finite A] (P : PMF A) (f : A → ℝ) : Integrable f P.toMeasure :=
  Integrable.of_finite

/-- **Absolute continuity on a finite set.** `P ≪ Q` as measures exactly when each outcome
that `Q` rules out is also ruled out by `P`. -/
theorem absolutelyContinuous_iff (P Q : PMF A) :
    P.toMeasure ≪ Q.toMeasure ↔ ∀ a, Q a = 0 → P a = 0 := by
  constructor
  · intro h a hQ
    have hQa : Q.toMeasure {a} = 0 := by
      rw [PMF.toMeasure_apply_singleton Q a (measurableSet_singleton a), hQ]
    have := h hQa
    rwa [PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)] at this
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs => ?_
    rw [PMF.toMeasure_apply_eq_zero_iff P hs]
    rw [PMF.toMeasure_apply_eq_zero_iff Q hs] at hQs
    refine Set.disjoint_left.2 fun a haP has => ?_
    have hQa : Q a = 0 := by
      by_contra hne
      exact Set.disjoint_left.1 hQs ((PMF.mem_support_iff Q a).2 hne) has
    exact (PMF.mem_support_iff P a).1 haP (h a hQa)

/-- With full support, almost-everywhere equality under a finite distribution is equality. -/
theorem eq_of_ae_eq_of_pos (P : PMF A) (hP : ∀ a, P a ≠ 0) {f g : A → ℝ}
    (h : f =ᵐ[P.toMeasure] g) : f = g :=
  funext fun a => eq_of_ae_eq_of_ne_zero h
    (by rw [PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)]; exact hP a)

end LeanInterp.Coherence
