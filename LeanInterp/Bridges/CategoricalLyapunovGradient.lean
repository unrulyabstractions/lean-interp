import LeanInterp.CategoricalLyapunov.Discrete
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Bridge: gradient descent on a quadratic loss has the loss as a Lyapunov function

Ames, Moeller and Tabuada, *Categorical Lyapunov Theory I* (arXiv 2502.15276), Section 4.2,
read for gradient descent on the line.

Take the quadratic loss `L(w) = (a/2)(w − w*)²` with curvature `a > 0` and minimum at `w*`.
Gradient descent with step size `η` is the map `F(w) = w − η ∇L(w)`, where `∇` is Mathlib's
`gradient`, the same gradient that `GradientLearning.ParaMap.learner` uses. Here
`∇L(w) = a (w − w*)`, so `F(w) − w* = (1 − η a)(w − w*)`.

The loss is then a discrete Lyapunov function at `w*` in the sense of `DiscreteLyapunov`. It
is squeezed between `r ↦ (a/2) r²` and itself, applied to the distance to `w*`. It does not
increase along `F` exactly when `0 ≤ η a ≤ 2`. So `w*` is stable, also in the categorical
sense of `metricSetting`. When `0 < η a < 2` the loss drops strictly, by the factor
`(1 − η a)² < 1`. When `η a > 2` the iterates run away from `w*`, so no Lyapunov function
exists at all.

Main declarations:

* `quadLoss`, `gdStep`, `lossNN`: the loss, the gradient step and the loss as a map to `ℝ≥0`.
* `gradient_quadLoss`: `∇L(w) = a (w − w*)`.
* `quadLoss_gdStep`: one step multiplies the loss by `(1 − η a)²`.
* `lossNN_lyapunov`, `lossNN_lyapunov_iff`: the loss is a Lyapunov function exactly when
  `0 ≤ η a ≤ 2`.
* `gdStep_stable`, `gdStep_isStable`: `w*` is stable, pointwise and categorically.
* `quadLoss_gdStep_lt`: strict decrease away from `w*` when `0 < η a < 2`.
* `not_discreteStable_of_two_lt`: for `η a > 2` the minimum is not stable.
* `example_*`: the instance `a = 2`, `η = 1/4`, `w* = 3`, started at `0`.

`CategoricalLyapunovGradientEuclid` treats a quadratic form in a real inner product space.
-/

open CategoryTheory NNReal

namespace LeanInterp.Bridges.CategoricalLyapunovGradient

open CategoricalLyapunov.TypeSetting

/-! ## The loss and the gradient step -/

/-- The **quadratic loss** `L(w) = (a/2)(w − w*)²` on the line, with curvature `a` and
minimum at `w*`. -/
noncomputable def quadLoss (a wstar w : ℝ) : ℝ := a / 2 * (w - wstar) ^ 2

/-- One step of **gradient descent** on `quadLoss` with step size `η`:
`F(w) = w − η ∇L(w)`, with Mathlib's `gradient`. -/
noncomputable def gdStep (a wstar η w : ℝ) : ℝ := w - η * gradient (quadLoss a wstar) w

/-- The derivative of the quadratic loss is `a (w − w*)`. -/
theorem hasDerivAt_quadLoss (a wstar w : ℝ) :
    HasDerivAt (quadLoss a wstar) (a * (w - wstar)) w := by
  have h := (((hasDerivAt_id' w).sub_const wstar).pow 2).const_mul (a / 2)
  convert h using 1
  · funext y
    simp only [quadLoss, Pi.pow_apply]
  · norm_num
    ring

/-- The **gradient** of the quadratic loss is `a (w − w*)`. On the line Mathlib's `gradient`
is the derivative. -/
theorem gradient_quadLoss (a wstar w : ℝ) : gradient (quadLoss a wstar) w = a * (w - wstar) := by
  rw [gradient_eq_deriv']
  exact (hasDerivAt_quadLoss a wstar w).deriv

/-- The gradient step in closed form: `F(w) = w − η a (w − w*)`. -/
theorem gdStep_eq (a wstar η w : ℝ) : gdStep a wstar η w = w - η * (a * (w - wstar)) := by
  rw [gdStep, gradient_quadLoss]

/-- The gradient step shrinks the offset from the minimum by the factor `1 − η a`. -/
theorem gdStep_sub (a wstar η w : ℝ) :
    gdStep a wstar η w - wstar = (1 - η * a) * (w - wstar) := by
  rw [gdStep_eq]
  ring

/-- The minimum `w*` is a **fixed point** of the gradient step. -/
theorem gdStep_wstar (a wstar η : ℝ) : gdStep a wstar η wstar = wstar := by
  rw [gdStep_eq]
  ring

/-- After `k` steps the offset from the minimum is `(1 − η a)ᵏ (w − w*)`. -/
theorem iterate_gdStep_sub (a wstar η w : ℝ) (k : ℕ) :
    (gdStep a wstar η)^[k] w - wstar = (1 - η * a) ^ k * (w - wstar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', gdStep_sub, ih]
    ring

/-- One gradient step multiplies the loss by `(1 − η a)²`. -/
theorem quadLoss_gdStep (a wstar η w : ℝ) :
    quadLoss a wstar (gdStep a wstar η w) = (1 - η * a) ^ 2 * quadLoss a wstar w := by
  rw [quadLoss, quadLoss, gdStep_sub]
  ring

/-- The distance to the minimum after one step is `|1 − η a|` times the distance before. -/
theorem dist_gdStep (a wstar η w : ℝ) :
    dist (gdStep a wstar η w) wstar = |1 - η * a| * dist w wstar := by
  rw [Real.dist_eq, Real.dist_eq, gdStep_sub, abs_mul]

/-! ## The loss as a Lyapunov function -/

/-- The loss as a function to `ℝ≥0`, the type of Lyapunov candidates in `DiscreteLyapunov`.
For `a ≥ 0` its value is the real loss (`coe_lossNN`). -/
noncomputable def lossNN (a wstar w : ℝ) : ℝ≥0 := Real.toNNReal (quadLoss a wstar w)

/-- For nonnegative curvature the loss is nonnegative. -/
theorem quadLoss_nonneg {a : ℝ} (ha : 0 ≤ a) (wstar w : ℝ) : 0 ≤ quadLoss a wstar w := by
  unfold quadLoss
  positivity

/-- For nonnegative curvature `lossNN` is the real loss. -/
theorem coe_lossNN {a : ℝ} (ha : 0 ≤ a) (wstar w : ℝ) :
    (lossNN a wstar w : ℝ) = quadLoss a wstar w :=
  Real.coe_toNNReal _ (quadLoss_nonneg ha wstar w)

/-- The order isomorphism `r ↦ c r²` of `ℝ≥0`, for a positive constant `c`. -/
noncomputable def scaledSquare (c : ℝ≥0) (hc : 0 < c) : ℝ≥0 ≃o ℝ≥0 :=
  (orderIsoRpow 2 two_pos).trans (OrderIso.mulLeft₀ c hc)

/-- `scaledSquare c` sends `r` to `c r²`. -/
theorem scaledSquare_apply (c : ℝ≥0) (hc : 0 < c) (r : ℝ≥0) : scaledSquare c hc r = c * r ^ 2 := by
  simp [scaledSquare]

/-- The constant `a/2` as an element of `ℝ≥0`. -/
noncomputable def halfCurv (a : ℝ) : ℝ≥0 := Real.toNNReal (a / 2)

/-- For positive curvature `a/2` is positive. -/
theorem halfCurv_pos {a : ℝ} (ha : 0 < a) : 0 < halfCurv a :=
  Real.toNNReal_pos.2 (half_pos ha)

/-- The loss is `(a/2) r²`, where `r` is the distance to `w*`. -/
theorem lossNN_eq {a : ℝ} (ha : 0 < a) (wstar w : ℝ) :
    lossNN a wstar w = scaledSquare (halfCurv a) (halfCurv_pos ha) (nnDist w wstar) := by
  apply NNReal.eq
  rw [scaledSquare_apply, coe_lossNN ha.le, NNReal.coe_mul, NNReal.coe_pow, coe_nnDist,
    halfCurv, Real.coe_toNNReal _ (half_pos ha).le, Real.dist_eq, sq_abs, quadLoss]

/-- The loss does not increase along one step when `0 ≤ η a ≤ 2`, because then the factor
`(1 − η a)²` is at most `1`. -/
theorem lossNN_gdStep_le {a η : ℝ} (ha : 0 < a) (h0 : 0 ≤ η * a) (h2 : η * a ≤ 2)
    (wstar w : ℝ) : lossNN a wstar (gdStep a wstar η w) ≤ lossNN a wstar w := by
  have hfac : (1 - η * a) ^ 2 ≤ 1 := by nlinarith
  have hL := quadLoss_nonneg ha.le wstar w
  rw [← NNReal.coe_le_coe, coe_lossNN ha.le, coe_lossNN ha.le, quadLoss_gdStep]
  exact mul_le_of_le_one_left hL hfac

/-- **The loss is a Lyapunov function** for gradient descent at `w*`, whenever
`0 ≤ η a ≤ 2`. The lower and the upper bound are both `r ↦ (a/2) r²`. -/
theorem lossNN_lyapunov {a η : ℝ} (ha : 0 < a) (h0 : 0 ≤ η * a) (h2 : η * a ≤ 2) (wstar : ℝ) :
    DiscreteLyapunov (gdStep a wstar η) wstar (lossNN a wstar) := by
  refine ⟨scaledSquare (halfCurv a) (halfCurv_pos ha), scaledSquare (halfCurv a) (halfCurv_pos ha),
    fun w => (lossNN_eq ha wstar w).ge, fun w => (lossNN_eq ha wstar w).le,
    fun w => lossNN_gdStep_le ha h0 h2 wstar w⟩

/-- The step-size condition is sharp: for `a > 0` the loss is a Lyapunov function **exactly**
when `0 ≤ η a ≤ 2`. Outside this range one step from `w* + 1` raises the loss. -/
theorem lossNN_lyapunov_iff {a η : ℝ} (ha : 0 < a) (wstar : ℝ) :
    DiscreteLyapunov (gdStep a wstar η) wstar (lossNN a wstar) ↔ 0 ≤ η * a ∧ η * a ≤ 2 := by
  refine ⟨fun ⟨_, _, _, _, hdec⟩ => ?_, fun h => lossNN_lyapunov ha h.1 h.2 wstar⟩
  have h1 := hdec (wstar + 1)
  rw [← NNReal.coe_le_coe, coe_lossNN ha.le, coe_lossNN ha.le, quadLoss_gdStep] at h1
  have hL : quadLoss a wstar (wstar + 1) = a / 2 := by
    rw [quadLoss]
    ring
  rw [hL] at h1
  have hfac : (1 - η * a) ^ 2 ≤ 1 := le_of_mul_le_mul_right (by linarith) (half_pos ha)
  constructor <;> nlinarith

/-- **The minimum is stable** under gradient descent when `0 ≤ η a ≤ 2`, by Theorem 1
(`discreteStable_iff_exists_lyapunov`) applied to the loss. -/
theorem gdStep_stable {a η : ℝ} (ha : 0 < a) (h0 : 0 ≤ η * a) (h2 : η * a ≤ 2) (wstar : ℝ) :
    DiscreteStable (gdStep a wstar η) wstar :=
  (discreteStable_iff_exists_lyapunov _ _).2 ⟨lossNN a wstar, lossNN_lyapunov ha h0 h2 wstar⟩

/-- **Categorical stability.** The minimum is stable for the flow `k ↦ Fᵏ` of the gradient step,
in the metric setting of Paper I, Section 4.1. -/
theorem gdStep_isStable {a η : ℝ} (ha : 0 < a) (h0 : 0 ≤ η * a) (h2 : η * a ≤ 2) (wstar : ℝ) :
    (metricSetting ℕ ℝ).IsStable (discreteFlow (gdStep a wstar η)) (pt wstar) :=
  (discrete_isStable_iff _ _).2 (gdStep_stable ha h0 h2 wstar)

/-- **Categorical Lyapunov morphism.** The loss is a Lyapunov morphism of the gradient flow in
the metric setting, when `0 ≤ η a ≤ 2`. -/
theorem lossNN_lyapunovMorphism {a η : ℝ} (ha : 0 < a) (h0 : 0 ≤ η * a) (h2 : η * a ≤ 2)
    (wstar : ℝ) :
    Nonempty ((metricSetting ℕ ℝ).LyapunovMorphism (discreteFlow (gdStep a wstar η)) (pt wstar)
      (↾(lossNN a wstar))) :=
  (discrete_lyapunov_iff _ _ _).2 (lossNN_lyapunov ha h0 h2 wstar)

/-! ## Strict decrease and the unstable regime -/

/-- **Strict decrease.** When `0 < η a < 2`, one step strictly lowers the loss at every point
other than the minimum. The factor is `(1 − η a)² < 1`. -/
theorem quadLoss_gdStep_lt {a η : ℝ} (ha : 0 < a) (h0 : 0 < η * a) (h2 : η * a < 2)
    {wstar w : ℝ} (hw : w ≠ wstar) :
    quadLoss a wstar (gdStep a wstar η w) < quadLoss a wstar w := by
  have hfac : (1 - η * a) ^ 2 < 1 := by nlinarith
  have hpos : 0 < quadLoss a wstar w := by
    have : 0 < (w - wstar) ^ 2 := by
      have := sub_ne_zero.2 hw
      positivity
    unfold quadLoss
    positivity
  rw [quadLoss_gdStep]
  exact mul_lt_of_lt_one_left hpos hfac

/-- **Instability for large steps.** When `η a > 2` the minimum is not stable: from `w* + 1`
the distance to `w*` after `k` steps is `|1 − η a|ᵏ`, which is unbounded. -/
theorem not_discreteStable_of_two_lt {a η : ℝ} (h2 : 2 < η * a) (wstar : ℝ) :
    ¬ DiscreteStable (gdStep a wstar η) wstar := by
  rintro ⟨_, α, hα⟩
  have hq : 1 < |1 - η * a| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (α (nnDist (wstar + 1) wstar) : ℝ) hq
  have hb := hα k (wstar + 1)
  rw [← NNReal.coe_le_coe, coe_nnDist, Real.dist_eq, iterate_gdStep_sub] at hb
  simp only [add_sub_cancel_left, mul_one, abs_pow] at hb
  linarith

/-- For `η a > 2` there is **no Lyapunov function at all**, by Theorem 1. So the hypothesis
`η a ≤ 2` cannot be dropped. -/
theorem no_lyapunov_of_two_lt {a η : ℝ} (h2 : 2 < η * a) (wstar : ℝ) :
    ¬ ∃ V : ℝ → ℝ≥0, DiscreteLyapunov (gdStep a wstar η) wstar V := fun h =>
  not_discreteStable_of_two_lt h2 wstar ((discreteStable_iff_exists_lyapunov _ _).2 h)

/-! ## A concrete instance: `a = 2`, `η = 1/4`, `w* = 3`, start at `0` -/

/-- The hypotheses `a > 0` and `0 < η a < 2` hold for `a = 2`, `η = 1/4` (here `η a = 1/2`). -/
theorem example_hyps : (0 : ℝ) < 2 ∧ 0 < (1 / 4 : ℝ) * 2 ∧ (1 / 4 : ℝ) * 2 < 2 := by
  norm_num

/-- From `0`, one gradient step on `L(w) = (w − 3)²` with `η = 1/4` lands at `3/2`. -/
theorem example_step : gdStep 2 3 (1 / 4) 0 = 3 / 2 := by
  rw [gdStep_eq]
  norm_num

/-- The loss drops from `9` to `9/4`, by the factor `(1 − 1/2)² = 1/4`. So the Lyapunov function
is not constant along the trajectory. -/
theorem example_loss_drops :
    quadLoss 2 3 0 = 9 ∧ quadLoss 2 3 (gdStep 2 3 (1 / 4) 0) = 9 / 4 := by
  rw [example_step, quadLoss, quadLoss]
  norm_num

/-- In the example the loss is a Lyapunov function and `w* = 3` is stable. -/
theorem example_stable :
    DiscreteLyapunov (gdStep 2 3 (1 / 4)) 3 (lossNN 2 3) ∧ DiscreteStable (gdStep 2 3 (1 / 4)) 3 :=
  ⟨lossNN_lyapunov (by norm_num) (by norm_num) (by norm_num) 3,
    gdStep_stable (by norm_num) (by norm_num) (by norm_num) 3⟩

/-- With the step `η = 2` (so `η a = 4 > 2`) the step from `0` overshoots to `12`, the loss rises
from `9` to `81`, and `w* = 3` is not stable. -/
theorem example_large_step :
    gdStep 2 3 2 0 = 12 ∧ quadLoss 2 3 (gdStep 2 3 2 0) = 81 ∧
      ¬ DiscreteStable (gdStep 2 3 2) 3 := by
  have h : gdStep 2 3 2 0 = 12 := by
    rw [gdStep_eq]
    norm_num
  refine ⟨h, ?_, not_discreteStable_of_two_lt (by norm_num) 3⟩
  rw [h, quadLoss]
  norm_num

end LeanInterp.Bridges.CategoricalLyapunovGradient
