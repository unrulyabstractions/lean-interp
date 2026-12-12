import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.ProductMeasure
import LeanInterp.Coherence.Basic
import LeanInterp.Homogenization.Measurement
import LeanInterp.RewardHacking.Laidlaw
import LeanInterp.SwarmCollusion.Run
import LeanInterp.DifferentialTreatment.Product
import LeanInterp.ModelCollapse.AbsorbingChain

/-!
# Our moments, entropy, product laws and stochastic matrices against Mathlib's

Several formalizations define moments and product laws of finite distributions directly as
finite sums. Mathlib defines them with integrals and product measures. This file proves that the
home-made expectation, variance, covariance, product laws and stochastic matrices are Mathlib's.
Mathlib has no entropy of a measure, so for entropy we prove the formula used by another
library.

* `expectation_eq_integral`: the shared `LeanInterp.expectation` is Mathlib's integral.
* `variance_eq`: the reward-hacking `RewardHacking.variance` (with the weights of a distribution)
  is Mathlib's `ProbabilityTheory.variance`.
* `covariance_eq`: the homogenization `Homogenization.covariance` is Mathlib's
  `ProbabilityTheory.covariance`.
* `shannonEntropy_eq_tsum_negMulLog`: the shared Shannon entropy is the sum of `negMulLog` of the
  masses of points, normalized by the total mass. This is the defining formula of
  `measureEntropy` in the PFR project (the Lean proof of the Polynomial Freiman-Ruzsa
  conjecture), which this repository does not import.
* `productPMF_toMeasure`, `iidPMF_toMeasure`: the product laws `SwarmCollusion.productPMF` and
  `Homogenization.iidPMF` are Mathlib's product measure `Measure.pi`.
* `iidPMF_eq_productPMF`, `weights_iidPMF`: the three home-made product laws (`productPMF`,
  `iidPMF` and the real-valued `DifferentialTreatment.iidLaw`) agree with each other.
-/

namespace LeanInterp.Coherence

open MeasureTheory ProbabilityTheory Finset

section Moments

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] in
/-- **Expectation is Mathlib's integral.** On a finite type, `expectation P f = ∫ f ∂P`. -/
theorem expectation_eq_integral [Finite A] (P : PMF A) (f : A → ℝ) :
    expectation P f = ∫ a, f a ∂P.toMeasure := by
  have := Fintype.ofFinite A
  rw [expectation_eq_sum, integral_eq_sum_weights]
  rfl

/-- The reward-hacking mean, with the weights of `P`, is Mathlib's integral. -/
theorem mean_eq_integral (P : PMF A) (f : A → ℝ) :
    RewardHacking.mean (weights P) f = ∫ a, f a ∂P.toMeasure :=
  (integral_eq_sum_weights P f).symm

/-- **Variance is Mathlib's variance.** The reward-hacking `variance`, with the weights of `P`,
is `ProbabilityTheory.variance f P`. -/
theorem variance_eq (P : PMF A) (f : A → ℝ) :
    RewardHacking.variance (weights P) f = ProbabilityTheory.variance f P.toMeasure := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, ← mean_eq_integral,
    RewardHacking.variance, ← mean_eq_integral]

omit [Fintype A] in
/-- **Covariance is Mathlib's covariance.** The homogenization `covariance` of two real functions
is
`ProbabilityTheory.covariance f g P`. -/
theorem covariance_eq [Finite A] (P : PMF A) (f g : A → ℝ) :
    Homogenization.covariance P f g = ProbabilityTheory.covariance f g P.toMeasure := by
  rw [Homogenization.covariance, ProbabilityTheory.covariance, expectation_eq_integral,
    expectation_eq_integral, expectation_eq_integral]

/-- **Shannon entropy is the PFR formula.** Our entropy of the weights of `P` is
`∑' a, negMulLog (((P univ)⁻¹ • P).real {a})`, the body of PFR's `measureEntropy`. For a
probability measure the normalization `(P univ)⁻¹` is `1`. -/
theorem shannonEntropy_eq_tsum_negMulLog (P : PMF A) :
    shannonEntropy (weights P) =
      ∑' a, Real.negMulLog (((P.toMeasure Set.univ)⁻¹ • P.toMeasure).real {a}) := by
  rw [measure_univ, inv_one, one_smul, tsum_fintype, shannonEntropy]
  exact sum_congr rfl fun a _ => by rw [toMeasure_real_singleton]

end Moments

/-! ### Product laws -/

section Product

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β]

/-- **The product PMF is Mathlib's product measure.** Drawing each coordinate independently from
`p i` gives the measure `Measure.pi (fun i => p i)`. -/
theorem productPMF_toMeasure (p : ι → PMF β) :
    (SwarmCollusion.productPMF p).toMeasure = Measure.pi fun i => (p i).toMeasure := by
  refine Measure.ext_iff_singleton.2 fun x => ?_
  have box : ({x} : Set (ι → β)) = Set.univ.pi fun i => {x i} := (Set.univ_pi_singleton x).symm
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), box, Measure.pi_pi,
    SwarmCollusion.productPMF_apply]
  exact prod_congr rfl fun i _ =>
    (PMF.toMeasure_apply_singleton (p i) (x i) (measurableSet_singleton (x i))).symm

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- **The two i.i.d. laws agree.** The law of `N` independent draws from `P`
(`Homogenization.iidPMF`) is the product PMF with every coordinate equal to `P`
(`SwarmCollusion.productPMF`). -/
theorem iidPMF_eq_productPMF (P : PMF β) (N : ℕ) :
    Homogenization.iidPMF P N = SwarmCollusion.productPMF fun _ : Fin N => P := by
  ext ys
  rw [SwarmCollusion.productPMF_apply, Homogenization.iidPMF, PMF.ofFintype_apply]

/-- **The i.i.d. law is Mathlib's product measure** `Measure.pi (fun _ => P)`. -/
theorem iidPMF_toMeasure (P : PMF β) (N : ℕ) :
    (Homogenization.iidPMF P N).toMeasure = Measure.pi fun _ : Fin N => P.toMeasure := by
  rw [iidPMF_eq_productPMF, productPMF_toMeasure]

omit [DecidableEq ι] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- **The real-valued i.i.d. law agrees.** The weights of `Homogenization.iidPMF P N` are the
differential-treatment `iidLaw` of the weights of `P`. -/
theorem weights_iidPMF (P : PMF β) (N : ℕ) :
    weights (Homogenization.iidPMF P N) = DifferentialTreatment.iidLaw (weights P) N := by
  funext ys
  rw [weights, Homogenization.iidPMF, PMF.ofFintype_apply, ENNReal.toReal_prod]
  rfl

end Product

/-! ### Stochastic matrices -/

/-- **Column-stochastic matrices are Mathlib's.** The model-collapse `IsColumnStochastic` is
membership in Mathlib's submonoid `Matrix.colStochastic ℝ σ`. Mathlib proves that this submonoid
is closed under products. -/
theorem isColumnStochastic_iff {σ : Type*} [Fintype σ] [DecidableEq σ] (T : Matrix σ σ ℝ) :
    ModelCollapse.IsColumnStochastic T ↔ T ∈ Matrix.colStochastic ℝ σ :=
  Matrix.mem_colStochastic_iff_sum.symm

/-- The repository's swap chain is column stochastic, so it lies in Mathlib's submonoid. -/
theorem swapChain_mem_colStochastic :
    ModelCollapse.swapChain ∈ Matrix.colStochastic ℝ (Fin 2 ⊕ Fin 1) :=
  (isColumnStochastic_iff _).1 ModelCollapse.swapChain_isColumnStochastic

/-! ### Sanity check on a non-degenerate case -/

/-- The variance bridge in a non-degenerate case. The witness is a fair coin on `{0, 1}` with the
identity score: its Mathlib variance and its reward-hacking variance are both `1/4`. -/
theorem variance_eq_nondegenerate :
    ∃ P : PMF (Fin 2), RewardHacking.variance (weights P) (fun y : Fin 2 => ((y : ℕ) : ℝ)) = 1 / 4 ∧
      ProbabilityTheory.variance (fun y : Fin 2 => ((y : ℕ) : ℝ)) P.toMeasure = 1 / 4 := by
  have hp : IsProbabilityVector (![1/2, 1/2] : Fin 2 → ℝ) :=
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have ours :
      RewardHacking.variance (weights hp.toPMF) (fun y : Fin 2 => ((y : ℕ) : ℝ)) = 1 / 4 := by
    rw [weights_toPMF]
    simp only [RewardHacking.variance, RewardHacking.mean, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨hp.toPMF, ours, (variance_eq hp.toPMF _).symm.trans ours⟩

end LeanInterp.Coherence
