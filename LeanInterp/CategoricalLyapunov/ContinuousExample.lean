import LeanInterp.CategoricalLyapunov.Classical
import LeanInterp.CategoricalLyapunov.Discrete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# A continuous-time example: `ẋ = -x`

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Section 4.1 (classical stability) with time `ℝ≥0`.

The ODE `ẋ = -x` on `ℝ` has the flow `ϕ_t(x) = e^{-t} x`. Take `V(x) = x²`. The vector field
condition `V̇(x) = 2x · (-x) ≤ 0` gives, by `antitone_comp_flow`, the flow condition
`V(ϕ_t(x)) ≤ V(x)`. With `V` squeezed between the order isomorphism `r ↦ r²` of `ℝ≥0` applied to
the distance, `V` is a Lyapunov morphism and the origin is stable, by Theorem 1.

Main declarations:

* `expFlow`: the flow of `ẋ = -x` as a categorical `Flow` with time `ℝ≥0`.
* `expFlow_lyapunov`: `x ↦ x²` is a Lyapunov morphism for it.
* `expFlow_stable`: the origin is a stable equilibrium.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory NNReal

namespace LeanInterp.CategoricalLyapunov.TypeSetting

attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-- The time monoid `ℝ≥0` of continuous time, as a monoid object of `Type`. -/
instance nnrealMonObj : MonObj (ℝ≥0 : Type) := timeMonObj ℝ≥0

/-- The flow `ϕ_t(x) = e^{-t} x` of `ẋ = -x`. -/
noncomputable def expFlow : Flow (ℝ≥0 : Type) ℝ :=
  flowOfAction ℝ≥0 ℝ (fun t x => Real.exp (-(t : ℝ)) * x)
    (fun x => by
      change Real.exp (-((0 : ℝ≥0) : ℝ)) * x = x
      simp)
    (fun s t x => by
      change Real.exp (-((s + t : ℝ≥0) : ℝ)) * x = Real.exp (-(s : ℝ)) * (Real.exp (-(t : ℝ)) * x)
      rw [NNReal.coe_add, neg_add, Real.exp_add, mul_assoc])

/-- The Lyapunov function `x ↦ x²`, with values in `ℝ≥0`. -/
noncomputable def sqV (y : ℝ) : ℝ≥0 := Real.toNNReal (y ^ 2)

theorem coe_sqV (y : ℝ) : (sqV y : ℝ) = y ^ 2 := Real.coe_toNNReal _ (sq_nonneg y)

/-- `x ↦ x²` is the square of the distance to the origin. -/
theorem sqV_eq (y : ℝ) : sqV y = nnDist y 0 ^ (2 : ℝ) := by
  apply NNReal.eq
  rw [coe_sqV, NNReal.coe_rpow, coe_nnDist, Real.dist_eq, sub_zero]
  simp

/-- **The vector field condition gives the flow condition** (Paper I, Proposition 3). For every
`x` and `t ≥ 0`, `V(ϕ_t(x)) ≤ V(x)`, derived from `V̇ = 2x (-x) ≤ 0`. -/
theorem sqV_decrescent (t : ℝ≥0) (x : ℝ) :
    sqV (Real.exp (-(t : ℝ)) * x) ≤ sqV x := by
  have hanti := antitone_comp_flow (E := ℝ) (fun s x => Real.exp (-s) * x) (fun y => -y)
    (fun y => y ^ 2) (fun y => ContinuousLinearMap.toSpanSingleton ℝ (2 * y))
    (fun x t _ => by
      have h := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const x)
      simpa [mul_assoc] using h.hasDerivWithinAt)
    (fun y => by simpa using (hasDerivAt_pow 2 y).hasFDerivAt)
    (fun y => by simp; nlinarith [sq_nonneg y]) x
  have := hanti (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 t.property) t.property
  have h' : (Real.exp (-(t : ℝ)) * x) ^ 2 ≤ x ^ 2 := by simpa using this
  rw [sqV, sqV]
  exact Real.toNNReal_le_toNNReal h'

/-- **`x ↦ x²` is a Lyapunov morphism** for the flow of `ẋ = -x` at the origin (Paper I,
Definition 13), with class K bounds `r ↦ r²` on both sides. -/
noncomputable def expFlow_lyapunov :
    (metricSetting ℝ≥0 ℝ).LyapunovMorphism expFlow (pt 0) (↾sqV) where
  posDef :=
    { lower := classKOfOrderIso (NNReal.orderIsoRpow 2 two_pos)
      upper := classKOfOrderIso (NNReal.orderIsoRpow 2 two_pos)
      lower_le := fun y => (sqV_eq y).ge
      le_upper := fun y => (sqV_eq y).le }
  decrescent := fun p => sqV_decrescent p.1 p.2

/-- **The origin is a stable equilibrium** of `ẋ = -x`, by Theorem 1. -/
theorem expFlow_stable : (metricSetting ℝ≥0 ℝ).IsStable expFlow (pt 0) :=
  expFlow_lyapunov.isStable expFlow_lyapunov.isEquilibrium

/-- Sanity check: the flow is not the identity and `V` is not constant, so the hypotheses of
Theorem 1 are met by a non-degenerate example. -/
theorem expFlow_nondegenerate : (∃ t : ℝ≥0, Real.exp (-(t : ℝ)) * 1 ≠ 1) ∧ sqV 1 ≠ sqV 0 := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · simp only [mul_one, NNReal.coe_one]
    simp
  · simp [sqV]

end LeanInterp.CategoricalLyapunov.TypeSetting
