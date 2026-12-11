import LeanInterp.GradientLearning.ErrorFn
import LeanInterp.GradientLearning.GradientCalculus

/-!
# Additive error functions (Fong, Spivak and Tuyéras, Theorem III.2)

The paper builds the error on `ℝⁿ` by summing a scalar error `e(x, y)` over the coordinates. So
the error of a pair is the sum of the errors of its parts. We state this as the condition
`ErrorFn.Additive`. It is what makes gradient descent respect the monoidal product.

* `ErrorFn.Additive`: the error of a pair is the sum of the errors.
* `ErrorFn.grad_prod`: the gradient of the error on a pair is the pair of gradients.
* `ErrorFn.target_prod`: the request map of a pair is the pair of request maps.
* `ErrorFn.quadratic_additive`, `ErrorFn.innerProduct_additive`: both examples are additive.
-/

namespace LeanInterp.GradientLearning

open WithLp InnerProductSpace

namespace ErrorFn

/-- **Additive error function.** The error of a pair `(y₁, y₂)` against `(b₁, b₂)` in the
product space is the sum of the two errors, as for a coordinatewise error `∑ᵢ e(yᵢ, bᵢ)`. -/
structure Additive (e : ErrorFn) : Prop where
  /-- The error on a product is the sum of the errors. -/
  prod : ∀ (V W : Euclid) (y₁ b₁ : V) (y₂ b₂ : W),
    e.err (V.prod W) (toLp 2 (y₁, y₂)) (toLp 2 (b₁, b₂)) = e.err V y₁ b₁ + e.err W y₂ b₂

variable {e : ErrorFn}

/-- **The gradient of the error on a pair is the pair of gradients.** -/
theorem grad_prod (h : e.Additive) (V W : Euclid) (y₁ b₁ : V) (y₂ b₂ : W) :
    e.grad (V.prod W) (toLp 2 (y₁, y₂)) (toLp 2 (b₁, b₂)) =
      toLp 2 (e.grad V y₁ b₁, e.grad W y₂ b₂) := by
  have hφ : DifferentiableAt ℝ (fun y ↦ e.err (V.prod W) y (toLp 2 (b₁, b₂)))
      (toLp 2 (y₁, y₂)) := e.differentiable _ _ _
  unfold grad
  rw [gradient_prod hφ]
  simp only [h.prod]
  rw [gradient_add_const, gradient_const_add]

/-- **The request map of a pair is the pair of request maps.** -/
theorem target_prod (h : e.Additive) (V W : Euclid) (y₁ w₁ : V) (y₂ w₂ : W) :
    e.target (V.prod W) (toLp 2 (y₁, y₂)) (toLp 2 (w₁, w₂)) =
      toLp 2 (e.target V y₁ w₁, e.target W y₂ w₂) := by
  apply (e.invertible (V.prod W) (toLp 2 (y₁, y₂))).1
  change e.grad _ _ _ = e.grad _ _ _
  rw [e.grad_target, grad_prod h, e.grad_target, e.grad_target]

/-- Quadratic error is additive over products. -/
theorem quadratic_additive : quadratic.Additive where
  prod V W y₁ b₁ y₂ b₂ := by
    change ‖toLp 2 (y₁, y₂) - toLp 2 (b₁, b₂)‖ ^ 2 / 2 = ‖y₁ - b₁‖ ^ 2 / 2 + ‖y₂ - b₂‖ ^ 2 / 2
    rw [← toLp_sub, prod_norm_sq_eq_of_L2]
    simp [WithLp.fst, WithLp.snd]
    ring

/-- The inner-product error is additive over products. -/
theorem innerProduct_additive : innerProduct.Additive where
  prod V W y₁ b₁ y₂ b₂ := by
    change inner ℝ (toLp 2 (y₁, y₂) : WithLp 2 (V × W)) (toLp 2 (b₁, b₂)) =
      inner ℝ y₁ b₁ + inner ℝ y₂ b₂
    simp

end ErrorFn

end LeanInterp.GradientLearning
