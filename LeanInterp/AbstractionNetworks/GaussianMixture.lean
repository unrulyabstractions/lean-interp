import Mathlib

/-!
# Gaussian mixtures and their moments (D'Acunto, Di Lorenzo and Barbarossa, Section 4 and Equation 78)

A **Gaussian mixture** in `ℝ^d` with `S` components draws a component `s` with probability `w_s`
and then a sample from the Gaussian `N(μ_s, Σ_s)` (Equation 3). The paper describes the causal
knowledge of each agent by such a mixture.

Everything the paper proves about mixtures goes through two numbers per mixture: the **mixture
mean** `μ = Σ_s w_s μ_s` (Equation 4) and the **mixture covariance**
`Σ = Σ_s w_s (Σ_s + (μ_s - μ)(μ_s - μ)ᵀ)` (Equation 5). We therefore describe a Gaussian mixture
by its parameters: the weights, the component means and the component covariances. We do not
build the Gaussian measures themselves.

A linear map `V` pushes a Gaussian mixture forward component by component: the weights stay, the
means become `V μ_s` and the covariances `V Σ_s Vᵀ` (Section 6.1, after Equation 11). The main
result of this file is Equation (78): the mixture mean and covariance transform in the same way,
`μ ↦ V μ` and `Σ ↦ V Σ Vᵀ`. This is the step behind Corollary 24.

## Main declarations

* `GaussianMixture`: weights in the simplex, component means and covariances.
* `GaussianMixture.mean`, `GaussianMixture.covariance`: Equations (4) and (5).
* `GaussianMixture.covariance_posSemidef`: the mixture covariance is positive semidefinite.
* `GaussianMixture.map`: the linear pushforward of a mixture.
* `GaussianMixture.mean_map`, `GaussianMixture.covariance_map`: Equation (78).
-/

namespace AbstractionNetworks

open Matrix

/-- A **Gaussian mixture** in `ℝ^d` with `S` components (Equation 3), described by its parameters.
Component `s` has weight `w_s`, mean `μ_s` and covariance `Σ_s`. -/
structure GaussianMixture (d S : ℕ) where
  /-- The mixture weights `w = (w_1, …, w_S)`. -/
  weight : Fin S → ℝ
  /-- The weights are nonnegative. -/
  weight_nonneg : ∀ s, 0 ≤ weight s
  /-- The weights sum to one: `w` lies in the probability simplex `Δ^S`. -/
  weight_sum : ∑ s, weight s = 1
  /-- The mean `μ_s` of each component. -/
  componentMean : Fin S → Fin d → ℝ
  /-- The covariance `Σ_s` of each component. -/
  componentCov : Fin S → Matrix (Fin d) (Fin d) ℝ
  /-- Each covariance is positive semidefinite. -/
  componentCov_posSemidef : ∀ s, (componentCov s).PosSemidef

namespace GaussianMixture

variable {d h S : ℕ} (χ : GaussianMixture d S)

/-- **Equation (4).** The mixture mean `μ = Σ_s w_s μ_s`. -/
def mean : Fin d → ℝ := ∑ s, χ.weight s • χ.componentMean s

/-- **Equation (5).** The mixture covariance `Σ = Σ_s w_s (Σ_s + (μ_s - μ)(μ_s - μ)ᵀ)`. -/
def covariance : Matrix (Fin d) (Fin d) ℝ :=
  ∑ s, χ.weight s • (χ.componentCov s +
    vecMulVec (χ.componentMean s - χ.mean) (χ.componentMean s - χ.mean))

/-- The mixture covariance is positive semidefinite. -/
theorem covariance_posSemidef : χ.covariance.PosSemidef := by
  refine posSemidef_sum _ fun s _ ↦ ?_
  refine PosSemidef.smul ?_ (χ.weight_nonneg s)
  refine (χ.componentCov_posSemidef s).add ?_
  simpa using posSemidef_vecMulVec_self_star (χ.componentMean s - χ.mean)

/-- The **linear pushforward** of a Gaussian mixture along `V : ℝ^d → ℝ^h`: the weights stay, and
component `s` becomes `N(V μ_s, V Σ_s Vᵀ)` (Section 6.1, after Equation 11). -/
def map (V : Matrix (Fin h) (Fin d) ℝ) : GaussianMixture h S where
  weight := χ.weight
  weight_nonneg := χ.weight_nonneg
  weight_sum := χ.weight_sum
  componentMean s := V *ᵥ χ.componentMean s
  componentCov s := V * χ.componentCov s * Vᵀ
  componentCov_posSemidef s := by
    simpa using (χ.componentCov_posSemidef s).mul_mul_conjTranspose_same V

/-- **Equation (78a).** The mean of the pushforward is the pushforward of the mean. -/
theorem mean_map (V : Matrix (Fin h) (Fin d) ℝ) : (χ.map V).mean = V *ᵥ χ.mean := by
  simp [mean, map, mulVec_sum, mulVec_smul]

/-- The outer product transforms by conjugation: `(V a)(V a)ᵀ = V (a aᵀ) Vᵀ`. -/
theorem vecMulVec_mulVec (V : Matrix (Fin h) (Fin d) ℝ) (a : Fin d → ℝ) :
    vecMulVec (V *ᵥ a) (V *ᵥ a) = V * vecMulVec a a * Vᵀ := by
  ext i j
  simp only [vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Equation (78b).** The covariance of the pushforward is `V Σ Vᵀ`. This is the step behind
Corollary 24: abstraction acts on the mixture covariance as it acts on a single Gaussian. -/
theorem covariance_map (V : Matrix (Fin h) (Fin d) ℝ) :
    (χ.map V).covariance = V * χ.covariance * Vᵀ := by
  have hsub : ∀ s, (χ.map V).componentMean s - (χ.map V).mean =
      V *ᵥ (χ.componentMean s - χ.mean) := by
    intro s
    rw [mean_map, mulVec_sub]
    rfl
  simp only [covariance, hsub, vecMulVec_mulVec, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rfl

/-- Pushing forward twice is pushing forward along the product: `(χ.map A).map B = χ.map (B A)`. -/
theorem map_map {k : ℕ} (A : Matrix (Fin h) (Fin d) ℝ) (B : Matrix (Fin k) (Fin h) ℝ) :
    (χ.map A).map B = χ.map (B * A) := by
  simp only [map, mk.injEq, true_and]
  constructor
  · funext s
    rw [mulVec_mulVec]
  · funext s
    simp only [transpose_mul, Matrix.mul_assoc]

/-- Pushing forward along the identity does nothing. -/
theorem map_one : χ.map 1 = χ := by
  cases χ
  simp [map]

end GaussianMixture

end AbstractionNetworks
