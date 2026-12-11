import LeanInterp.GradientLearning.Euclid
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Error functions (Fong, Spivak and Tuyéras, Theorem III.2 and Example III.4)

Gradient descent needs an **error function** that scores an output against a training target.
The paper takes a function `e(x, y)` of two reals and sums it over coordinates. The main theorem
asks that the derivative `∂e/∂x (x₀, −)` be invertible for every `x₀`. That condition is what
lets a learner turn a gradient back into a *requested target* for the learner before it.

We state the condition once for all Euclidean spaces. An `ErrorFn` scores `y` against `b` on
every space `V`, is differentiable in `y`, and has a gradient in `y` that determines `b`.

* `ErrorFn`: the data and the invertibility condition.
* `ErrorFn.grad e V y b`: the gradient `∇ₓ e(y, b)` in the first argument.
* `ErrorFn.target e V y w`: the inverse. It is the target `b` whose gradient at `y` is `w`.
* `ErrorFn.quadratic`: `e(y, b) = ½‖y − b‖²` (Example III.4).
* `ErrorFn.inner`: `e(y, b) = ⟪y, b⟫` (Remark V.2). It is not quadratic.
-/

namespace LeanInterp.GradientLearning

open InnerProductSpace

/-- A finite dimensional Euclidean space is complete. We need this to take gradients. -/
instance (V : Euclid) : CompleteSpace V := FiniteDimensional.completeSpace ℝ V

/-- **Error function** on all Euclidean spaces (Theorem III.2). `err V y b` scores the output
`y` against the target `b`. The two conditions are the paper's: `e` is differentiable in its
first argument, and `∂e/∂x (x₀, −)` is invertible. -/
structure ErrorFn where
  /-- The error `e(y, b)` of an output `y` against a target `b` in the space `V`. -/
  err : (V : Euclid) → V → V → ℝ
  /-- The error is differentiable in the output. -/
  differentiable : ∀ (V : Euclid) (b : V), Differentiable ℝ (fun y ↦ err V y b)
  /-- The gradient in the output, `b ↦ ∇ₓ e(y, b)`, is a bijection of `V` for every `y`. -/
  invertible : ∀ (V : Euclid) (y : V),
    Function.Bijective (fun b ↦ gradient (fun y' ↦ err V y' b) y)

namespace ErrorFn

variable (e : ErrorFn) (V : Euclid)

/-- The gradient of the error in the first argument, `∇ₓ e(y, b)`. -/
noncomputable def grad (y b : V) : V := gradient (fun y' ↦ e.err V y' b) y

/-- **The request map** `f_y`: the inverse of `b ↦ ∇ₓ e(y, b)` (Theorem III.2). Given a gradient
`w`, it returns the target `b` that would produce that gradient at `y`. -/
noncomputable def target (y w : V) : V := (Equiv.ofBijective _ (e.invertible V y)).symm w

/-- The gradient of the error at the target for a change `w` is `w`. -/
theorem grad_target (y w : V) : e.grad V y (e.target V y w) = w :=
  (Equiv.ofBijective _ (e.invertible V y)).apply_symm_apply w

/-- The target of the gradient of `b` is `b`. -/
theorem target_grad (y b : V) : e.target V y (e.grad V y b) = b :=
  (Equiv.ofBijective _ (e.invertible V y)).symm_apply_apply b

section Instances

variable {V : Euclid}

/-- The gradient of `b ↦ ‖y - b‖² / 2` at `b` is `b - y`. -/
theorem hasGradientAt_half_sq (y b : V) :
    HasGradientAt (fun y' : V ↦ ‖y' - b‖ ^ 2 / 2) (y - b) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasStrictFDerivAt_norm_sq (y - b)).hasFDerivAt).comp y
    ((hasFDerivAt_id y).sub_const b)
  have h2 := h1.const_mul (1 / 2 : ℝ)
  convert h2 using 1
  · ext y'
    simp [Function.comp, div_eq_inv_mul]
  · ext z
    simp [toDual_apply_apply]

/-- The gradient of `b ↦ ⟪y, b⟫` is `y`. -/
theorem hasGradientAt_inner_left (y b : V) :
    HasGradientAt (fun y' : V ↦ inner ℝ y' b) b y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (innerSL ℝ b).hasFDerivAt (x := y) using 1
  · ext z
    simp [real_inner_comm]
  · ext z
    simp

end Instances

/-- **Quadratic error** `e(y, b) = ½‖y − b‖²` (Example III.4). Its request map is
`f_y(w) = y − w`. -/
noncomputable def quadratic : ErrorFn where
  err V y b := ‖y - b‖ ^ 2 / 2
  differentiable V b y := ((hasGradientAt_half_sq y b).differentiableAt)
  invertible V y := by
    have : (fun b : V ↦ gradient (fun y' ↦ ‖y' - b‖ ^ 2 / 2) y) = fun b ↦ y - b :=
      funext fun b ↦ (hasGradientAt_half_sq y b).gradient
    rw [this]
    exact ⟨sub_right_injective, fun w ↦ ⟨y - w, sub_sub_cancel y w⟩⟩

/-- **The inner product as an error** `e(y, b) = ⟪y, b⟫` (Remark V.2, the paper's
`e(x, y) = x y`). Minimising it sends outputs to zero, but it meets the condition of
Theorem III.2: the gradient in `y` is `b`, so the request map is the identity. -/
noncomputable def innerProduct : ErrorFn where
  err V y b := inner ℝ y b
  differentiable V b y := ((hasGradientAt_inner_left y b).differentiableAt)
  invertible V y := by
    have : (fun b : V ↦ gradient (fun y' ↦ inner ℝ y' b) y) = fun b ↦ b :=
      funext fun b ↦ (hasGradientAt_inner_left y b).gradient
    rw [this]
    exact Function.bijective_id

/-- For quadratic error the target of `w` at `y` is `y - w` (FST, Example III.4). -/
theorem quadratic_target (V : Euclid) (y w : V) : quadratic.target V y w = y - w := by
  apply (quadratic.invertible V y).1
  change quadratic.grad V y _ = quadratic.grad V y _
  rw [quadratic.grad_target V y w]
  exact (((hasGradientAt_half_sq y (y - w)).gradient).trans (sub_sub_cancel y w)).symm

/-- For the inner-product error the target of `w` at `y` is `w` (FST, Remark V.2). -/
theorem innerProduct_target (V : Euclid) (y w : V) : innerProduct.target V y w = w := by
  apply (innerProduct.invertible V y).1
  change innerProduct.grad V y _ = innerProduct.grad V y _
  rw [innerProduct.grad_target V y w]
  exact ((hasGradientAt_inner_left y w).gradient).symm

end ErrorFn

end LeanInterp.GradientLearning
