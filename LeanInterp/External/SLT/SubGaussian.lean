import Mathlib

/-!
# Sub-Gaussian random variables (ported from AI4SLT)

Ported from `SLT/SubGaussian.lean` in `YuanheZ/lean-stat-learning-theory`
(Zhang, Lee and Liu, *AI4SLT: Empirical Processes in Lean 4*, arXiv:2602.02285),
Copyright (c) 2026 Yuanhe Zhang, released under the Apache License 2.0. The license text is in
`LeanInterp/External/licenses/lean-stat-learning-theory-Apache-2.0.txt`. Changes are listed below,
as the license requires.

Changes: the file imports all of Mathlib and sits in namespace `LeanInterp.External.SLT`. The
definition and the monotonicity lemma are copied without change of statement. The tail bound
`IsSubGaussian.measure_ge_le` for a single variable is our own, a one-variable version of the
original's `subGaussian_tail_bound_one_sided`, which is stated for processes. We did not port the
process results, because nothing in this repository uses them.

## Main declarations

* `IsSubGaussian`: a real random variable has a Gaussian-bounded moment generating function with
  a nonnegative variance proxy. Original: `IsSubGaussian`.
* `hasSubgaussianMGF_mono_param`: a larger variance proxy is still valid. Original:
  `hasSubgaussianMGF_mono_param`.
* `IsSubGaussian.measure_ge_le`: Chernoff tail bound `P(X ≥ ε) ≤ exp(-ε² / (2σ²))`.
* `isSubGaussian_of_mem_Icc`: a bounded variable minus its mean is sub-Gaussian (Hoeffding's
  lemma, from Mathlib).
-/

namespace LeanInterp.External.SLT

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Sub-Gaussian with variance proxy `σ²`.** A real random variable `X` is sub-Gaussian when its
moment generating function is bounded by the one of a centered Gaussian: `E[exp(tX)] ≤
exp(σ² t² / 2)` for every `t`. The proxy `σ²` must be nonnegative.

Ported from `IsSubGaussian` in `SLT/SubGaussian.lean` (AI4SLT, Apache-2.0). -/
def IsSubGaussian (X : Ω → ℝ) (σ_sq : ℝ) (μ : Measure Ω) : Prop :=
  ∃ h : 0 ≤ σ_sq, HasSubgaussianMGF X ⟨σ_sq, h⟩ μ

/-- **A larger variance proxy is still valid.** If `X` is sub-Gaussian with proxy `c`, it is
sub-Gaussian with every proxy `d ≥ c`.

Ported from `hasSubgaussianMGF_mono_param` in `SLT/SubGaussian.lean` (AI4SLT, Apache-2.0). -/
lemma hasSubgaussianMGF_mono_param {X : Ω → ℝ} {μ : Measure Ω} {c d : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hcd : (c : ℝ) ≤ d) : HasSubgaussianMGF X d μ where
  integrable_exp_mul t := h.integrable_exp_mul t
  mgf_le t := by
    have hmul : (c : ℝ) * t ^ 2 ≤ (d : ℝ) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hcd (sq_nonneg t)
    calc
      mgf X μ t ≤ exp ((c : ℝ) * t ^ 2 / 2) := h.mgf_le t
      _ ≤ exp ((d : ℝ) * t ^ 2 / 2) := exp_le_exp.mpr (by linarith)

/-- **One-sided Chernoff bound.** A sub-Gaussian variable with proxy `σ²` exceeds `ε ≥ 0` with
probability at most `exp(-ε² / (2σ²))`. Our own one-variable version of
`subGaussian_tail_bound_one_sided` in `SLT/SubGaussian.lean` (AI4SLT, Apache-2.0), which is stated
for increments of a process. -/
theorem IsSubGaussian.measure_ge_le {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω}
    (h : IsSubGaussian X σ_sq μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * σ_sq)) := by
  obtain ⟨hσ, hX⟩ := h
  exact hX.measure_ge_le hε

/-- **Bounded variables are sub-Gaussian after centering** (Hoeffding's lemma). If `X` takes
values in `[a, b]` almost surely, then `X - E[X]` is sub-Gaussian with proxy `((b - a) / 2)²`.
The statement is Mathlib's `hasSubgaussianMGF_of_mem_Icc`, repackaged as `IsSubGaussian`. -/
theorem isSubGaussian_of_mem_Icc {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    IsSubGaussian (fun ω => X ω - μ[X]) (((b - a) / 2) ^ 2) μ := by
  refine ⟨sq_nonneg _, ?_⟩
  have h := hasSubgaussianMGF_of_mem_Icc hm hb
  have hba : a ≤ b := by
    obtain ⟨ω, hω⟩ := hb.exists
    exact hω.1.trans hω.2
  have hcoe : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = ⟨((b - a) / 2) ^ 2, sq_nonneg _⟩ := by
    ext
    simp [abs_of_nonneg (sub_nonneg.2 hba), div_eq_mul_inv]
    rfl
  rwa [hcoe] at h

end LeanInterp.External.SLT
