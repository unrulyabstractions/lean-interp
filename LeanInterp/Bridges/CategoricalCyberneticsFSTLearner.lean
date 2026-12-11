import LeanInterp.CategoricalCybernetics.ParaLens
import LeanInterp.GradientLearning.GradientDescent
import LeanInterp.GradientLearning.SmoothCRDC
import LeanInterp.Bridges.CategoricalCyberneticsLearner

/-!
# Bridge: the learner of Fong, Spivak and Tuyéras is a controlled `Para(R)` cell

The gradient-descent learner of `GradientLearning.ParaMap.learner` updates by
`p - ε ∇ₚ e(I(p, a), b)` and requests `f_a(∇ₐ e(I(p, a), b))`. We show that both are read off
the reverse derivative `R[I]` of the model, fed the loss gradient.

* `gradient_comp_adjoint`: the gradient of a composite is the adjoint derivative applied to the
  gradient.
* `gradient_error_eq_reverse`: the pair of partial gradients of `(p, a) ↦ e(I(p, a), b)` is
  `R[I](p, a, ∇ₓ e(I(p, a), b))`.
* `fst_update_eq`: the update is that of `rdParaLens I.map` reparametrised along `gd_ε`.
* `fst_request_eq`: the request is the input change of the same cell, translated by
  `ErrorFn.target`.

This is a statement for each cell. That the two assignments agree as functors on all morphisms
of `Para` is not proved.
-/

open CategoryTheory MonoidalCategory

namespace LeanInterp.Bridges

open GradientLearning SmoothCat CategoricalCybernetics

section ChainRule

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **The gradient of a composite is the adjoint derivative applied to the gradient.** -/
theorem gradient_comp_adjoint {g : X → Y} {ψ : Y → ℝ} {x : X} (hg : DifferentiableAt ℝ g x)
    (hψ : DifferentiableAt ℝ ψ (g x)) :
    gradient (fun x' ↦ ψ (g x')) x =
      ContinuousLinearMap.adjoint (fderiv ℝ g x) (gradient ψ (g x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  exact congrArg (fun L ↦ L v) (fderiv_comp x hψ hg)

end ChainRule

section Learner

variable {A B : Euclid}

/-- The gradient of the error at the output of a parametrised map, as a point of the output
space: the change `w` that the loss feeds backwards. -/
noncomputable def lossChange (e : ErrorFn) (I : ParaMap A B) (p : I.Param) (a : A) (b : B) : B :=
  gradient (fun y ↦ e.err B y b) (I.eval p a)

/-- **The gradient of the total error is the reverse derivative of the model applied to the
loss change.** The pair of partial gradients `(∇ₚ, ∇ₐ)` of `(p, a) ↦ e(I(p, a), b)` is
`R[I](p, a, ∇ₓ e(I(p, a), b))`. -/
theorem gradient_error_eq_reverse (e : ErrorFn) (I : ParaMap A B) (p : I.Param) (a : A) (b : B) :
    gradient (fun x : WithLp 2 (I.Param × A) ↦ e.err B (I.map.toFun x) b) (WithLp.toLp 2 (p, a)) =
      (reverse I.map).toFun (WithLp.toLp 2 (WithLp.toLp 2 (p, a), lossChange e I p a b)) :=
  gradient_comp_adjoint (I.map.smooth.differentiable (by simp) _)
    ((e.differentiable B b) _)

/-- **The update of Fong et al. is the update of the reparametrised `Para(R)` cell.** Gradient
descent on `e(I(p, a), b)` in `p` equals the learner of `rdParaLens I.map` (reparametrisation
along `gd_ε`) fed the loss change. -/
theorem fst_update_eq (e : ErrorFn) (ε : ℝ) (I : ParaMap A B) (p : I.Param) (a : A) (b : B) :
    (I.learner e ε).update p a b =
      (((rdParaLens I.map).learner ε).put p a (lossChange e I p a b)).1 := by
  have hφ : DifferentiableAt ℝ (fun x : WithLp 2 (I.Param × A) ↦ e.err B (I.map.toFun x) b)
      (WithLp.toLp 2 (p, a)) :=
    ((e.differentiable B b) _).comp _ (I.map.smooth.differentiable (by simp) _)
  have h1 := congrArg (fun z : WithLp 2 (I.Param × A) ↦ z.ofLp.1)
    ((gradient_prod hφ).symm.trans (gradient_error_eq_reverse e I p a b))
  change p - ε • gradient (fun p' ↦ e.err B (I.eval p' a) b) p = _
  simp only [ParaLens.learner, ParaLens.reparam, gradientDescent, rdParaLens]
  rw [← h1]
  rfl

/-- **The request of Fong et al. is the input change of the `Para(R)` cell, translated.** The
request is `f_a` of the gradient of the error in the input, where `f_a` inverts the gradient of
the error in the target (`ErrorFn.target`). The input change of `rdParaLens I.map` is that
gradient. So the two learners differ only by the translation `f_a`, which Fong et al. need to
turn a change of the input into a request for a new input. -/
theorem fst_request_eq (e : ErrorFn) (ε : ℝ) (I : ParaMap A B) (p : I.Param) (a : A) (b : B) :
    (I.learner e ε).request p a b =
      e.target A a (((rdParaLens I.map).put p a (lossChange e I p a b)).2) := by
  have hφ : DifferentiableAt ℝ (fun x : WithLp 2 (I.Param × A) ↦ e.err B (I.map.toFun x) b)
      (WithLp.toLp 2 (p, a)) :=
    ((e.differentiable B b) _).comp _ (I.map.smooth.differentiable (by simp) _)
  have h2 := congrArg (fun z : WithLp 2 (I.Param × A) ↦ z.ofLp.2)
    ((gradient_prod hφ).symm.trans (gradient_error_eq_reverse e I p a b))
  change e.target A a (gradient (fun a' ↦ e.err B (I.eval p a') b) a) = _
  simp only [rdParaLens]
  rw [← h2]
  rfl

end Learner

end LeanInterp.Bridges
