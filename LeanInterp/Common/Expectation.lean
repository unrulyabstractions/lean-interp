import Mathlib

/-!
# Expectations under discrete distributions

Several formalizations average a real quantity over a discrete distribution `P : PMF ι`.

* Geiger et al. (Definition 41) summarize similarity scores by their expected value over a
  distribution on interventions.
* Zhu et al. (Remark 1) average an outcome over the micro implementations of a stochastic
  intervention.

This file gives one definition of the expected value, `∑ᵢ P(i) f(i)`, with the facts both use.

## Main declarations

* `expectation`: the expected value of a real function under a `PMF`.
* `expectation_eq_sum`: on a finite type, the expectation is a finite sum.
* `expectation_eq_one`, `expectation_const`, `expectation_add`: basic laws.
* `expectation_bind`: the expectation under a two-stage experiment is the average of the inner
  expectations. This is the averaging of channel composition in `DStoch`.
* `uniformPMF`, `expectation_uniformPMF`: the uniform distribution on a finite set and its
  average.
-/

namespace LeanInterp

open scoped ENNReal

open Finset

/-- The **expected value** of a real random variable `f` under the distribution `P`: the sum
`∑ᵢ P(i) f(i)`. Geiger et al. use it as the statistic of Definition 41. -/
noncomputable def expectation {ι : Type*} (P : PMF ι) (f : ι → ℝ) : ℝ :=
  ∑' i, (P i).toReal * f i

/-- On a finite type the expectation is the finite sum `∑ₓ P(x) f(x)`. -/
theorem expectation_eq_sum {ι : Type*} [Fintype ι] (P : PMF ι) (f : ι → ℝ) :
    expectation P f = ∑ i, (P i).toReal * f i :=
  tsum_fintype _

/-- The expectation of a random variable that is `1` on the support of `P` is `1`. -/
theorem expectation_eq_one {ι : Type*} (P : PMF ι) (f : ι → ℝ) (hf : ∀ i ∈ P.support, f i = 1) :
    expectation P f = 1 := by
  have hterm : ∀ i, (P i).toReal * f i = (P i).toReal := by
    intro i
    by_cases hi : i ∈ P.support
    · rw [hf i hi, mul_one]
    · rw [(P.apply_eq_zero_iff i).2 hi]; simp
  unfold expectation
  simp_rw [hterm]
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]

/-- The expectation of a constant is that constant. -/
theorem expectation_const {ι : Type*} (P : PMF ι) (c : ℝ) : expectation P (fun _ ↦ c) = c := by
  have hone : ∑' i, (P i).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]
  rw [expectation, tsum_mul_right, hone, one_mul]

/-- On a finite type, expectation is additive in the random variable. -/
theorem expectation_add {ι : Type*} [Finite ι] (P : PMF ι) (f g : ι → ℝ) :
    expectation P (f + g) = expectation P f + expectation P g := by
  have := Fintype.ofFinite ι
  simp only [expectation_eq_sum, Pi.add_apply, mul_add, sum_add_distrib]

/-- **Expectations of two-stage experiments.** Draw `a` from `μ`, then `b` from `k a`. On finite
types the expected value of `f b` is the average over `a` of the expected value of `f` under
`k a`. In `DStoch` the two-stage experiment is the composite of the state `μ` with the channel
`k`. -/
theorem expectation_bind {α β : Type*} [Finite α] [Finite β] (μ : PMF α) (k : α → PMF β)
    (f : β → ℝ) :
    expectation (μ.bind k) f = expectation μ fun a ↦ expectation (k a) f := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hbind (b : β) : ((μ.bind k) b).toReal = ∑ a, (μ a).toReal * (k a b).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (k a) b)]
    simp only [ENNReal.toReal_mul]
  simp only [expectation_eq_sum, hbind, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

/-- The uniform distribution on a nonempty finite set. -/
noncomputable def uniformPMF {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) : PMF ι :=
  PMF.ofFinset (fun i ↦ if i ∈ s then (s.card : ENNReal)⁻¹ else 0) s
    (by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (by simp))
    (fun i hi ↦ ite_eq_right hi)

/-- The expectation under the uniform distribution on a finite set is the average. -/
theorem expectation_uniformPMF {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) :
    expectation (uniformPMF s hs) f = (∑ i ∈ s, f i) / s.card := by
  unfold expectation
  rw [tsum_eq_sum (s := s) fun i hi ↦ by simp [uniformPMF, PMF.ofFinset_apply, hi],
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [uniformPMF, PMF.ofFinset_apply, ite_eq_left hi, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp

end LeanInterp
