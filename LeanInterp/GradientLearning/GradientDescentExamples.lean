import LeanInterp.GradientLearning.GradientDescentFunctor
import LeanInterp.GradientLearning.ErrorFnAdditive

/-!
# Gradient descent on scalars (Fong, Spivak and Tuyéras, Examples III.4 and V.3)

The smallest non-trivial parametrised functions live on the line `ℝ`. These examples check
that the hypotheses of Theorem III.2 are met, and that the formulas of the paper come out.

* `scalarMul`: the parametrised function `(w, x) ↦ w x` of Example V.3, with parameter `w`.
* `scalarMul_update`, `scalarMul_request`: for quadratic error its learner has update
  `w − ε x (w x − y)` and request `x − w (w x − y)`, as in Example V.3.
* `scalarMul_comp_update`: the composite `λ ∗ λ`, trained by gradient descent, updates the first
  weight by `w₁ − ε x w₂ (w₂ w₁ x − y)`. This is the gradient of the total error of the
  composite, found by passing the request of the second factor to the first.
-/

namespace LeanInterp.GradientLearning

open WithLp

/-- The real line as a Euclidean space. -/
noncomputable abbrev line : Euclid := Euclid.of ℝ

namespace ParaMap

/-- **Scalar multiplication** (Example V.3): the parametrised function `(w, x) ↦ w x`. -/
noncomputable abbrev scalarMul : ParaMap line line where
  Param := line
  map := ⟨fun x ↦ x.fst * x.snd, contDiff_fst'.mul contDiff_snd'⟩

/-- The multiplication map evaluates to the product `w * x`. -/
theorem scalarMul_eval (w x : ℝ) : scalarMul.eval w x = w * x := rfl

/-- The gradient of `½ (f s)²` on the line is `f t · f′(t)`. -/
theorem gradient_sq_half (f : ℝ → ℝ) (f' t : ℝ) (hf : HasDerivAt f f' t) :
    gradient (fun s : ℝ ↦ ‖f s‖ ^ 2 / 2) t = f t * f' := by
  rw [gradient_eq_deriv']
  have h : HasDerivAt (fun s : ℝ ↦ f s ^ 2 / 2) (f t * f') t := by
    convert (hf.pow 2).div_const 2 using 1
    ring
  simp only [Real.norm_eq_abs, sq_abs]
  exact h.deriv

/-- **Example V.3, update.** For quadratic error the learner of scalar multiplication updates
`w` to `w − ε x (w x − y)`. -/
theorem scalarMul_update (ε w x y : ℝ) :
    (scalarMul.learner ErrorFn.quadratic ε).update w x y = w - ε * (x * (w * x - y)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ s * x - y) x w := by
    simpa using ((hasDerivAt_id w).mul_const x).sub_const y
  have h := gradient_sq_half (fun s ↦ s * x - y) x w hd
  change w - ε • gradient (fun p' : ℝ ↦ ‖p' * x - y‖ ^ 2 / 2) w = _
  rw [h]
  simp only [smul_eq_mul]
  ring

/-- **Example V.3, request.** For quadratic error the learner of scalar multiplication requests
`x − w (w x − y)` from the learner before it. -/
theorem scalarMul_request (ε w x y : ℝ) :
    (scalarMul.learner ErrorFn.quadratic ε).request w x y = x - w * (w * x - y) := by
  have hd : HasDerivAt (fun s : ℝ ↦ w * s - y) w x := by
    simpa using ((hasDerivAt_id x).const_mul w).sub_const y
  have h := gradient_sq_half (fun s ↦ w * s - y) w x hd
  change ErrorFn.quadratic.target line x (gradient (fun a' : ℝ ↦ ‖w * a' - y‖ ^ 2 / 2) x) = _
  rw [h, ErrorFn.quadratic_target]
  ring

/-- **Backpropagation through two scalar multiplications** (Section VI in miniature). The
composite `λ ∗ λ` computes `w₂ (w₁ x)`. By functoriality its gradient-descent update on the
first weight is `w₁ − ε x w₂ (w₂ w₁ x − y)`, the derivative of `½ (w₂ w₁ x − y)²`. -/
theorem scalarMul_comp_update (ε w₁ w₂ x y : ℝ) :
    (((scalarMul.comp scalarMul).learner ErrorFn.quadratic ε).update (toLp 2 (w₁, w₂)) x y).fst
      = w₁ - ε * (x * w₂ * (w₂ * w₁ * x - y)) := by
  rw [update_comp]
  change (scalarMul.learner ErrorFn.quadratic ε).update w₁ x
    ((scalarMul.learner ErrorFn.quadratic ε).request w₂ (w₁ * x) y) = _
  rw [scalarMul_update, scalarMul_request]
  ring

end ParaMap

end LeanInterp.GradientLearning
