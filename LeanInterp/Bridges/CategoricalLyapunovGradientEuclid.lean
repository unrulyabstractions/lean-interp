import LeanInterp.Bridges.CategoricalLyapunovGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Bridge: gradient descent on a quadratic form in an inner product space

Ames, Moeller and Tabuada, *Categorical Lyapunov Theory I* (arXiv 2502.15276), Section 4.2,
read for gradient descent in a real inner product space `E`.

The loss is the quadratic form `L(x) = ½ ⟪x − x*, A (x − x*)⟫` of a symmetric operator `A`. Its
gradient is `A (x − x*)` (`hasGradientAt_quadFormLoss`), so gradient descent with step size `η`
is `F(x) = x − η A (x − x*)`. We bound `A` by its Rayleigh quotient:
`m ‖v‖² ≤ ⟪v, A v⟫ ≤ M ‖v‖²` for all `v`, with `m > 0`. In finite dimension a symmetric
positive definite `A` has such bounds, and the best ones are its smallest and largest
eigenvalues. We do not prove that link here. `rayleigh_le_opNorm` shows that `M = ‖A‖` always
works.

Under `0 ≤ η` and `η M ≤ 2` the loss is a Lyapunov function at `x*`, squeezed between
`r ↦ (m/2) r²` and `r ↦ (max m M / 2) r²`. So `x*` is stable, pointwise and categorically. When
`0 < η` and `η M < 2` the loss drops strictly away from `x*`. The one-dimensional file
`CategoricalLyapunovGradient` is the case `E = ℝ`, `A = a`, with the sharp range of `η`.

Main declarations:

* `quadFormLoss`, `gdStepE`, `lossE`: the loss, the gradient step and the loss in `ℝ≥0`.
* `hasGradientAt_quadFormLoss`: `∇L(x) = A (x − x*)` for symmetric `A`.
* `quadFormLoss_gdStepE`: the exact drop of the loss in one step.
* `lossE_lyapunov`, `gdStepE_stable`, `gdStepE_isStable`: the Lyapunov property and stability.
* `quadFormLoss_gdStepE_lt`: strict decrease away from `x*`.
* `rankOne`: the operator `v ↦ v + ⟪u, v⟫ u` for a unit vector `u`, with Rayleigh bounds `1`
  and `2` (`rankOne_bounds`), and the instance `rankOne_example`.
* `example_R2`: the instance on `ℝ²`, where the operator is not a multiple of the identity
  (`rankOne_unitR2_not_scalar`).
-/

open CategoryTheory NNReal
open scoped InnerProductSpace

namespace LeanInterp.Bridges.CategoricalLyapunovGradient

open CategoricalLyapunov.TypeSetting

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ## The loss and its gradient -/

/-- The **quadratic-form loss** `L(x) = ½ ⟪x − x*, A (x − x*)⟫` with minimum at `x*`. -/
noncomputable def quadFormLoss (A : E →L[ℝ] E) (xstar x : E) : ℝ :=
  1 / 2 * ⟪x - xstar, A (x - xstar)⟫_ℝ

/-- One step of **gradient descent** on `quadFormLoss` with step size `η`:
`F(x) = x − η ∇L(x)`, with Mathlib's `gradient`. -/
noncomputable def gdStepE (A : E →L[ℝ] E) (xstar : E) (η : ℝ) (x : E) : E :=
  x - η • gradient (quadFormLoss A xstar) x

/-- For a symmetric operator the **gradient** of the loss is `A (x − x*)`. -/
theorem hasGradientAt_quadFormLoss {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (xstar x : E) : HasGradientAt (quadFormLoss A xstar) (A (x - xstar)) x := by
  have h1 : HasFDerivAt (fun y : E => y - xstar) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const xstar
  have h2 : HasFDerivAt (fun y : E => A (y - xstar)) (A.comp (ContinuousLinearMap.id ℝ E)) x :=
    A.hasFDerivAt.comp x h1
  have h : HasFDerivAt (quadFormLoss A xstar) ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ
      (x - xstar, A (x - xstar))).comp ((ContinuousLinearMap.id ℝ E).prod
        (A.comp (ContinuousLinearMap.id ℝ E))))) x :=
    (h1.inner ℝ h2).const_mul (1 / 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  have hs : ⟪x - xstar, A v⟫_ℝ = ⟪A (x - xstar), v⟫_ℝ := (hA _ _).symm
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, hs,
    smul_eq_mul, real_inner_comm v]
  ring

/-- The gradient of the loss, as an equation. -/
theorem gradient_quadFormLoss {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (xstar x : E) :
    gradient (quadFormLoss A xstar) x = A (x - xstar) :=
  (hasGradientAt_quadFormLoss hA xstar x).gradient

/-- The gradient step shrinks the offset `e = x − x*` to `e − η A e`. -/
theorem gdStepE_sub {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (xstar : E) (η : ℝ)
    (x : E) : gdStepE A xstar η x - xstar = (x - xstar) - η • A (x - xstar) := by
  rw [gdStepE, gradient_quadFormLoss hA]
  abel

/-- The minimum `x*` is a **fixed point** of the gradient step. -/
theorem gdStepE_xstar {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (xstar : E) (η : ℝ) :
    gdStepE A xstar η xstar = xstar := by
  rw [← sub_eq_zero, gdStepE_sub hA]
  simp

/-- **The drop of the loss in one step.** With `e = x − x*` and `u = A e`,
`L(F x) = L(x) − η ‖u‖² + (η²/2) ⟪u, A u⟫`. -/
theorem quadFormLoss_gdStepE {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (xstar : E)
    (η : ℝ) (x : E) :
    quadFormLoss A xstar (gdStepE A xstar η x) = quadFormLoss A xstar x
      - η * ‖A (x - xstar)‖ ^ 2 + η ^ 2 / 2 * ⟪A (x - xstar), A (A (x - xstar))⟫_ℝ := by
  rw [quadFormLoss, quadFormLoss, gdStepE_sub hA]
  generalize x - xstar = e
  have hs : ⟪e, A (A e)⟫_ℝ = ⟪A e, A e⟫_ℝ := (hA _ _).symm
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hs, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  ring

/-! ## The loss as a Lyapunov function -/

/-- The loss as a function to `ℝ≥0`, the type of Lyapunov candidates. -/
noncomputable def lossE (A : E →L[ℝ] E) (xstar x : E) : ℝ≥0 :=
  Real.toNNReal (quadFormLoss A xstar x)

omit [CompleteSpace E] in
/-- The Rayleigh quotient of any operator is at most its operator norm: `⟪v, A v⟫ ≤ ‖A‖ ‖v‖²`.
So the upper bound `M = ‖A‖` is always available. -/
theorem rayleigh_le_opNorm (A : E →L[ℝ] E) (v : E) : ⟪v, A v⟫_ℝ ≤ ‖A‖ * ‖v‖ ^ 2 :=
  calc ⟪v, A v⟫_ℝ ≤ ‖v‖ * ‖A v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg v)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

omit [CompleteSpace E] in
/-- Under the lower Rayleigh bound with `m > 0` the loss is at least `(m/2) ‖x − x*‖²`. -/
theorem quadFormLoss_ge {A : E →L[ℝ] E} {m : ℝ} (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ)
    (xstar x : E) : m / 2 * ‖x - xstar‖ ^ 2 ≤ quadFormLoss A xstar x := by
  have := hm (x - xstar)
  rw [quadFormLoss]
  linarith

omit [CompleteSpace E] in
/-- The real loss is the real part of `lossE` when the loss is nonnegative. -/
theorem coe_lossE {A : E →L[ℝ] E} {m : ℝ} (hm0 : 0 < m) (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ)
    (xstar x : E) : (lossE A xstar x : ℝ) = quadFormLoss A xstar x := by
  refine Real.coe_toNNReal _ ((by positivity : 0 ≤ m / 2 * ‖x - xstar‖ ^ 2).trans ?_)
  exact quadFormLoss_ge hm xstar x

omit [CompleteSpace E] in
/-- The squeeze, in real numbers: `(m/2) r² ≤ L(x) ≤ (max m M / 2) r²` with `r = ‖x − x*‖`. -/
theorem quadFormLoss_le {A : E →L[ℝ] E} {M : ℝ} (hM : ∀ v, ⟪v, A v⟫_ℝ ≤ M * ‖v‖ ^ 2) (m : ℝ)
    (xstar x : E) : quadFormLoss A xstar x ≤ max m M / 2 * ‖x - xstar‖ ^ 2 := by
  have h1 := hM (x - xstar)
  have h2 : M * ‖x - xstar‖ ^ 2 ≤ max m M * ‖x - xstar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right m M) (by positivity)
  rw [quadFormLoss]
  linarith

/-- The loss does not increase along one step when `0 ≤ η` and `η M ≤ 2`. -/
theorem quadFormLoss_gdStepE_le {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {M η : ℝ}
    (hM : ∀ v, ⟪v, A v⟫_ℝ ≤ M * ‖v‖ ^ 2) (hη : 0 ≤ η) (hηM : η * M ≤ 2) (xstar x : E) :
    quadFormLoss A xstar (gdStepE A xstar η x) ≤ quadFormLoss A xstar x := by
  rw [quadFormLoss_gdStepE hA]
  set u := A (x - xstar)
  have hu := hM u
  have hsq : 0 ≤ ‖u‖ ^ 2 := by positivity
  have h1 : η ^ 2 * ⟪u, A u⟫_ℝ ≤ η ^ 2 * (M * ‖u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have h2 : η * (η * M) * ‖u‖ ^ 2 ≤ η * 2 * ‖u‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hηM hη
    exact mul_le_mul_of_nonneg_right this hsq
  nlinarith

/-- **The loss is a Lyapunov function** for gradient descent at `x*`, for a symmetric `A` with
Rayleigh bounds `m > 0` and `M`, and a step size with `0 ≤ η` and `η M ≤ 2`. -/
theorem lossE_lyapunov {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {m M η : ℝ}
    (hm0 : 0 < m) (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (hM : ∀ v, ⟪v, A v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hη : 0 ≤ η) (hηM : η * M ≤ 2) (xstar : E) :
    DiscreteLyapunov (gdStepE A xstar η) xstar (lossE A xstar) := by
  have hmax : 0 < max m M := lt_max_of_lt_left hm0
  refine ⟨scaledSquare (halfCurv m) (halfCurv_pos hm0),
    scaledSquare (halfCurv (max m M)) (halfCurv_pos hmax), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← NNReal.coe_le_coe, scaledSquare_apply, coe_lossE hm0 hm, NNReal.coe_mul, NNReal.coe_pow,
      coe_nnDist, dist_eq_norm, halfCurv, Real.coe_toNNReal _ (half_pos hm0).le]
    exact quadFormLoss_ge hm xstar x
  · rw [← NNReal.coe_le_coe, scaledSquare_apply, coe_lossE hm0 hm, NNReal.coe_mul, NNReal.coe_pow,
      coe_nnDist, dist_eq_norm, halfCurv, Real.coe_toNNReal _ (half_pos hmax).le]
    exact quadFormLoss_le hM m xstar x
  · rw [← NNReal.coe_le_coe, coe_lossE hm0 hm, coe_lossE hm0 hm]
    exact quadFormLoss_gdStepE_le hA hM hη hηM xstar x

/-- **The minimum is stable** under gradient descent, by Theorem 1 applied to the loss. -/
theorem gdStepE_stable {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {m M η : ℝ}
    (hm0 : 0 < m) (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (hM : ∀ v, ⟪v, A v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hη : 0 ≤ η) (hηM : η * M ≤ 2) (xstar : E) : DiscreteStable (gdStepE A xstar η) xstar :=
  (discreteStable_iff_exists_lyapunov _ _).2
    ⟨lossE A xstar, lossE_lyapunov hA hm0 hm hM hη hηM xstar⟩

/-- **Categorical stability** of the minimum for the flow `k ↦ Fᵏ` in the metric setting. -/
theorem gdStepE_isStable {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {m M η : ℝ}
    (hm0 : 0 < m) (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (hM : ∀ v, ⟪v, A v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hη : 0 ≤ η) (hηM : η * M ≤ 2) (xstar : E) :
    (metricSetting ℕ E).IsStable (discreteFlow (gdStepE A xstar η)) (pt xstar) :=
  (discrete_isStable_iff _ _).2 (gdStepE_stable hA hm0 hm hM hη hηM xstar)

/-- **Strict decrease.** When `0 < η` and `η M < 2`, one step strictly lowers the loss at every
point other than `x*`. -/
theorem quadFormLoss_gdStepE_lt {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {m M η : ℝ}
    (hm0 : 0 < m) (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (hM : ∀ v, ⟪v, A v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hη : 0 < η) (hηM : η * M < 2) {xstar x : E} (hx : x ≠ xstar) :
    quadFormLoss A xstar (gdStepE A xstar η x) < quadFormLoss A xstar x := by
  rw [quadFormLoss_gdStepE hA]
  set e := x - xstar
  set u := A e
  have he : 0 < ‖e‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hpos : 0 < ⟪e, u⟫_ℝ := lt_of_lt_of_le (by positivity) (hm e)
  have hu : 0 < ‖u‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl _ hpos
  have hsq : 0 < ‖u‖ ^ 2 := by positivity
  have h1 : η ^ 2 * ⟪u, A u⟫_ℝ ≤ η ^ 2 * (M * ‖u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hM u) (by positivity)
  have h2 : η * (η * M) * ‖u‖ ^ 2 < η * 2 * ‖u‖ ^ 2 :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hηM hη) hsq
  nlinarith

/-! ## A non-scalar operator: `v ↦ v + ⟪u, v⟫ u` -/

omit [CompleteSpace E] in
/-- The operator `A v = v + ⟪u, v⟫ u`. For a unit vector `u` it stretches the direction `u` by
`2` and fixes the orthogonal complement. -/
noncomputable def rankOne (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ u).smulRight u

omit [CompleteSpace E] in
/-- `rankOne u` sends `v` to `v + ⟪u, v⟫ u`. -/
theorem rankOne_apply (u v : E) : rankOne u v = v + ⟪u, v⟫_ℝ • u := rfl

omit [CompleteSpace E] in
/-- `rankOne u` is symmetric. -/
theorem rankOne_isSymmetric (u : E) : ((rankOne u : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.coe_coe, rankOne_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm u v, real_inner_comm w u]
  ring

omit [CompleteSpace E] in
/-- The Rayleigh form of `rankOne u` is `‖v‖² + ⟪u, v⟫²`. -/
theorem rayleigh_rankOne (u v : E) : ⟪v, rankOne u v⟫_ℝ = ‖v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 := by
  rw [rankOne_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm u v]
  ring

omit [CompleteSpace E] in
/-- For a unit vector `u`, `rankOne u` has Rayleigh bounds `1` and `2`. -/
theorem rankOne_bounds {u : E} (hu : ‖u‖ = 1) :
    (∀ v, 1 * ‖v‖ ^ 2 ≤ ⟪v, rankOne u v⟫_ℝ) ∧ ∀ v, ⟪v, rankOne u v⟫_ℝ ≤ 2 * ‖v‖ ^ 2 := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [rayleigh_rankOne]
    nlinarith [sq_nonneg ⟪u, v⟫_ℝ]
  · rw [rayleigh_rankOne]
    have hcs : |⟪u, v⟫_ℝ| ≤ ‖v‖ := by
      simpa [hu] using abs_real_inner_le_norm u v
    have : ⟪u, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith

/-- **Sanity check.** For a unit vector `u`, `x* = 0` and `η = 1/4` (so `η M = 1/2 < 2`),
gradient descent on `½ ⟪x, A x⟫` moves `u` to `u/2`, and the loss drops from `1` to `1/4`.
The minimum is stable. -/
theorem rankOne_example {u : E} (hu : ‖u‖ = 1) :
    gdStepE (rankOne u) 0 (1 / 4) u = (1 / 2 : ℝ) • u ∧
      quadFormLoss (rankOne u) 0 u = 1 ∧
      quadFormLoss (rankOne u) 0 (gdStepE (rankOne u) 0 (1 / 4) u) = 1 / 4 ∧
      DiscreteStable (gdStepE (rankOne u) 0 (1 / 4)) 0 := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hAu : rankOne u u = (2 : ℝ) • u := by
    rw [rankOne_apply, huu, two_smul, one_smul]
  have hstep : gdStepE (rankOne u) 0 (1 / 4) u = (1 / 2 : ℝ) • u := by
    rw [gdStepE, gradient_quadFormLoss (rankOne_isSymmetric u), sub_zero, hAu]
    module
  have hhalf : rankOne u ((1 / 2 : ℝ) • u) = u := by
    rw [map_smul, hAu, smul_smul]
    norm_num
  obtain ⟨hlo, hhi⟩ := rankOne_bounds hu
  refine ⟨hstep, ?_, ?_, gdStepE_stable (rankOne_isSymmetric u) one_pos hlo hhi (by norm_num)
    (by norm_num) 0⟩
  · rw [quadFormLoss, sub_zero, hAu, inner_smul_right, huu]
    norm_num
  · rw [hstep, quadFormLoss, sub_zero, hhalf, inner_smul_left, huu]
    norm_num

/-- The unit vector `e₁ = (0, 1)` of `ℝ²`, the stretched direction of the example. -/
noncomputable def unitR2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- `e₁` is a unit vector. -/
theorem norm_unitR2 : ‖unitR2‖ = 1 := by
  simp [unitR2]

/-- On `ℝ²`, `rankOne e₁` fixes `e₀ = (1, 0)` and doubles `e₁`: its eigenvalues are `1`
and `2`. -/
theorem rankOne_unitR2_eigen :
    rankOne unitR2 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      rankOne unitR2 unitR2 = (2 : ℝ) • unitR2 := by
  have huu : ⟪unitR2, unitR2⟫_ℝ = 1 := by simp [unitR2]
  have h01 : ⟪unitR2, EuclideanSpace.single 0 1⟫_ℝ = 0 := by
    simp [unitR2, EuclideanSpace.inner_single_left]
  refine ⟨?_, ?_⟩
  · rw [rankOne_apply, h01, zero_smul, add_zero]
  · rw [rankOne_apply, huu, one_smul, two_smul]

/-- **The operator is not scalar** on `ℝ²`: no `c` has `rankOne e₁ v = c v` for all `v`. So the
Euclidean theorems apply beyond multiples of the identity. -/
theorem rankOne_unitR2_not_scalar : ¬ ∃ c : ℝ, ∀ v, rankOne unitR2 v = c • v := by
  rintro ⟨c, hc⟩
  obtain ⟨h0, h1⟩ := rankOne_unitR2_eigen
  have hne0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← norm_ne_zero_iff]
    simp
  have hne1 : unitR2 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_unitR2]
    exact one_ne_zero
  have hc1 : c = 1 := by
    have := (hc _).symm.trans h0
    nth_rw 2 [← one_smul ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))] at this
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
    exact sub_eq_zero.1 (this.resolve_right hne0)
  have hc2 : c = 2 := by
    have := (hc _).symm.trans h1
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
    exact sub_eq_zero.1 (this.resolve_right hne1)
  norm_num [hc1] at hc2

/-- **Sanity check on `ℝ²`.** With `A = rankOne e₁` (eigenvalues `1` and `2`), `x* = 0`,
`η = 1/4` and the start `e₁`, one step lands at `e₁/2`, the loss drops from `1` to `1/4`, and
the origin is stable. -/
theorem example_R2 :
    gdStepE (rankOne unitR2) 0 (1 / 4) unitR2 = (1 / 2 : ℝ) • unitR2 ∧
      quadFormLoss (rankOne unitR2) 0 unitR2 = 1 ∧
      quadFormLoss (rankOne unitR2) 0 (gdStepE (rankOne unitR2) 0 (1 / 4) unitR2) = 1 / 4 ∧
      DiscreteStable (gdStepE (rankOne unitR2) 0 (1 / 4)) 0 :=
  rankOne_example norm_unitR2

end LeanInterp.Bridges.CategoricalLyapunovGradient
