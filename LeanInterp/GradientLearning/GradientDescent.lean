import LeanInterp.GradientLearning.Para
import LeanInterp.GradientLearning.ErrorFn
import LeanInterp.GradientLearning.GradientCalculus
import LeanInterp.GradientLearning.Learner

/-!
# Gradient descent as a learner (Fong, Spivak and Tuyéras, Theorem III.2)

Fix a step size `ε` and an error function `e`. A parametrised function `I : P × A → B` becomes
a learner `(P, I, U_I, r_I)` (`ParaMap.learner`):

* the update is **gradient descent** on the total error,
  `U_I(p, a, b) = p − ε ∇ₚ e(I(p, a), b)`;
* the request is the **backpropagated target**,
  `r_I(p, a, b) = f_a(∇ₐ e(I(p, a), b))`, where `f_a` inverts `∂e/∂x (a, −)`.

The main theorem says that this assignment preserves composition. Training a composite
`I ∗ J` by gradient descent is the same as training `I` and `J` separately, where `J` asks `I`
for a better intermediate value (`ParaMap.learner_comp`). This is **backpropagation**. The
proof is the chain rule: `J`'s request is chosen so that `I` sees exactly the gradient of the
total error at its output.

* `ParaMap.learner`: the learner of a parametrised function.
* `ParaMap.learner_comp`: composition is preserved (Theorem III.2, the heart of the paper).
* `ParaMap.update_comp`, `ParaMap.request_comp`: the two components of a composite learner.
-/

namespace LeanInterp.GradientLearning

open WithLp

namespace ParaMap

variable {A B C : Euclid}

/-- **The gradient-descent learner of a parametrised function** (Theorem III.2): update by
gradient descent with step size `ε` on the error `e`, request the backpropagated target. -/
noncomputable abbrev learner (e : ErrorFn) (ε : ℝ) (I : ParaMap A B) : Learner A B where
  Param := I.Param
  implement := fun p a ↦ I.eval p a
  update := fun p a b ↦ p - ε • gradient (fun p' ↦ e.err B (I.eval p' a) b) p
  request := fun p a b ↦ e.target A a (gradient (fun a' ↦ e.err B (I.eval p a') b) a)

/-- For a fixed input `a`, the output is differentiable in the parameter. -/
theorem eval_differentiable_left (I : ParaMap A B) (a : A) :
    Differentiable ℝ (fun p ↦ I.eval p a) := fun p ↦
  (I.eval_smooth.differentiable (by simp)).differentiableAt.comp p
    ((differentiableAt_id.prodMk (differentiableAt_const a)))

/-- For a fixed parameter `p`, the output is differentiable in the input. -/
theorem eval_differentiable_right (I : ParaMap A B) (p : I.Param) :
    Differentiable ℝ (fun a ↦ I.eval p a) := fun a ↦
  (I.eval_smooth.differentiable (by simp)).differentiableAt.comp a
    ((differentiableAt_const p).prodMk differentiableAt_id)

/-- **The chain rule of backpropagation.** Let `g : X → B` and `K : B → C` be differentiable,
and let `s` be a target in `B` whose error gradient at `g x` equals the gradient of the
downstream error `b ↦ e(K b, c)`. Then the error of `g` against `s` and the downstream error of
`K ∘ g` have the same gradient at `x`. This is why the request of the second learner is the
right training target for the first. -/
theorem gradient_backprop (e : ErrorFn) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {g : X → B} {K : B → C} (hg : Differentiable ℝ g)
    (hK : Differentiable ℝ K) (c : C) (x : X) (s : B)
    (hs : e.grad B (g x) s = gradient (fun b ↦ e.err C (K b) c) (g x)) :
    gradient (fun x' ↦ e.err B (g x') s) x = gradient (fun x' ↦ e.err C (K (g x')) c) x :=
  gradient_comp_congr (ψ₁ := fun b ↦ e.err B b s) (ψ₂ := fun b ↦ e.err C (K b) c)
    (e.differentiable B s _) ((e.differentiable C c).comp hK _) (hg x) hs

/-- **Backpropagation, request formula** (Theorem III.2). The request of a composite is the
request of the first factor applied to the request of the second. -/
theorem request_comp (e : ErrorFn) (ε : ℝ) (I : ParaMap A B) (J : ParaMap B C) (p : I.Param)
    (q : J.Param) (a : A) (c : C) :
    ((I.comp J).learner e ε).request (toLp 2 (p, q)) a c =
      (I.learner e ε).request p a ((J.learner e ε).request q (I.eval p a) c) := by
  have hp := gradient_backprop e (I.eval_differentiable_right p) (J.eval_differentiable_right q)
    c a _ (e.grad_target B (I.eval p a) _)
  change e.target A a (gradient (fun a' ↦ e.err C (J.eval q (I.eval p a')) c) a) =
    e.target A a (gradient (fun a' ↦ e.err B (I.eval p a') (e.target B (I.eval p a)
      (gradient (fun b ↦ e.err C (J.eval q b) c) (I.eval p a)))) a)
  rw [hp]

/-- **Backpropagation, update formula** (Theorem III.2). Gradient descent on a composite updates
the pair of parameters. The first factor updates on the target requested by the second. -/
theorem update_comp (e : ErrorFn) (ε : ℝ) (I : ParaMap A B) (J : ParaMap B C) (p : I.Param)
    (q : J.Param) (a : A) (c : C) :
    ((I.comp J).learner e ε).update (toLp 2 (p, q)) a c =
      toLp 2 ((I.learner e ε).update p a ((J.learner e ε).request q (I.eval p a) c),
        (J.learner e ε).update q (I.eval p a) c) := by
  have hφ : DifferentiableAt ℝ (fun v ↦ e.err C ((I.comp J).eval v a) c) (toLp 2 (p, q)) :=
    ((e.differentiable C c).comp ((I.comp J).eval_differentiable_left a)) _
  have key := gradient_prod hφ
  have hp := gradient_backprop e (I.eval_differentiable_left a) (J.eval_differentiable_right q)
    c p _ (e.grad_target B (I.eval p a) _)
  change toLp 2 (p, q) - ε • gradient (fun v ↦ e.err C ((I.comp J).eval v a) c)
    (toLp 2 (p, q)) = _
  rw [key]
  change toLp 2 (p - ε • gradient (fun p' ↦ e.err C (J.eval q (I.eval p' a)) c) p,
    q - ε • gradient (fun q' ↦ e.err C (J.eval q' (I.eval p a)) c) q) = _
  rw [← hp]

/-- **Backpropagation is compositional** (Theorem III.2, update and request). The learner of a
composite `I ∗ J` is equivalent to the composite of the learners of `I` and `J`.

The parameters of the composite are `WithLp 2 (P × Q)`, and those of the learner composite are
`P × Q`. The equivalence is the identity on pairs. -/
theorem learner_comp (e : ErrorFn) (ε : ℝ) (I : ParaMap A B) (J : ParaMap B C) :
    ((I.comp J).learner e ε).Equiv ((I.learner e ε).comp (J.learner e ε)) := by
  refine ⟨WithLp.equiv 2 _, ?_, ?_, ?_⟩
  · rintro ⟨⟨p, q⟩⟩ a
    rfl
  · rintro ⟨⟨p, q⟩⟩ a c
    exact (congrArg (WithLp.equiv 2 _) (update_comp e ε I J p q a c)).symm
  · rintro ⟨⟨p, q⟩⟩ a c
    exact (request_comp e ε I J p q a c).symm

end ParaMap

end LeanInterp.GradientLearning
