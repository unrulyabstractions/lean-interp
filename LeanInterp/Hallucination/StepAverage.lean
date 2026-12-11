import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Averaging a step function over a random threshold

Theorem 4 of Kalai et al. draws the threshold `t` uniformly from `[0, 1]`. A classifier that
says "valid" when `p̂(r | c) > t` is wrong on a given pair with probability `p̂(r | c)` or
`1 - p̂(r | c)`, because `Pr_t[t < x] = x`. The misclassification rate as a function of `t` is a
finite sum of terms `a + b · 1[t < x]`. Such a function is at most its average at some `t`.

This file proves that fact, once, for any finite family of such terms.

* `integral_step`: `∫₀¹ 1[t < x] dt = x` for `x ∈ [0, 1]`.
* `exists_le_sum_step`: some `t ∈ [0, 1]` has `∑ᵢ (aᵢ + bᵢ 1[t < xᵢ]) ≤ ∑ᵢ (aᵢ + bᵢ xᵢ)`.
-/

noncomputable section

namespace LeanInterp.Hallucination

open MeasureTheory Set Finset

/-- The step function `t ↦ 1[t < x]`. -/
def step (x t : ℝ) : ℝ := if t < x then 1 else 0

lemma step_eq_indicator (x : ℝ) : step x = (Iio x).indicator fun _ => (1 : ℝ) := by
  funext t; simp [step, Set.indicator]

lemma integrableOn_step (x : ℝ) : IntegrableOn (step x) (Icc (0 : ℝ) 1) := by
  rw [step_eq_indicator]
  exact (integrableOn_const (by simp)).indicator measurableSet_Iio

/-- **The probability that a uniform threshold lies below `x` is `x`.** -/
theorem integral_step {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∫ t in Icc (0 : ℝ) 1, step x t = x := by
  rw [step_eq_indicator, integral_indicator_const _ measurableSet_Iio]
  have : Iio x ∩ Icc (0 : ℝ) 1 = Ico 0 x := by
    ext t; simp only [mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h, h2, _⟩; exact ⟨h2, h⟩
    · rintro ⟨h2, h⟩; exact ⟨h, h2, h.le.trans h1⟩
  simp [Measure.real, Measure.restrict_apply measurableSet_Iio, this, h0]

/-- **A finite sum of steps is at most its average somewhere.** For coefficients `aᵢ, bᵢ` and
points `xᵢ ∈ [0, 1]`, some threshold `t ∈ [0, 1]` has
`∑ᵢ (aᵢ + bᵢ 1[t < xᵢ]) ≤ ∑ᵢ (aᵢ + bᵢ xᵢ)`. -/
theorem exists_le_sum_step {ι : Type*} [Fintype ι] (a b x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∑ i, (a i + b i * step (x i) t) ≤ ∑ i, (a i + b i * x i) := by
  have hint : ∀ i, IntegrableOn (fun t => a i + b i * step (x i) t) (Icc (0 : ℝ) 1) := fun i =>
    (integrableOn_const (by simp)).add ((integrableOn_step (x i)).const_mul (b i))
  have hF : IntegrableOn (fun t => ∑ i, (a i + b i * step (x i) t)) (Icc (0 : ℝ) 1) :=
    integrable_finsetSum _ fun i _ => hint i
  obtain ⟨t, ht, hle⟩ := exists_le_setAverage (μ := volume) (s := Icc (0 : ℝ) 1)
    (by simp) (by simp) hF
  refine ⟨t, ht, hle.trans (le_of_eq ?_)⟩
  rw [setAverage_eq, integral_finsetSum _ fun i _ => hint i]
  simp only [Real.volume_real_Icc, sub_zero, zero_le_one, max_eq_left, inv_one,
    smul_eq_mul, one_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_add (integrableOn_const (by simp)) ((integrableOn_step (x i)).const_mul (b i)),
    integral_const_mul, integral_step (hx i).1 (hx i).2]
  simp

end LeanInterp.Hallucination

end
