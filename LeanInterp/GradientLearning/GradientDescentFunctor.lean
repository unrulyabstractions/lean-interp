import LeanInterp.GradientLearning.GradientDescentRespects
import LeanInterp.GradientLearning.ParaCategory
import LeanInterp.GradientLearning.LearnCategory

/-!
# The gradient descent functor `Para → Learn` (Fong, Spivak and Tuyéras, Theorem III.2)

For a step size `ε` and an error function `e` that meets the condition of the paper, gradient
descent and backpropagation form a functor `L_{ε,e} : Para → Learn`. On objects it forgets the
inner product. On morphisms it sends a parametrised function to its gradient-descent learner.

* `EuclidPara.gradientDescent`: the functor `L_{ε,e}`.
* `EuclidPara.gradientDescent_map_comp`: the heart of the paper. The functor preserves
  composition, which is backpropagation.
-/

open CategoryTheory

namespace LeanInterp.GradientLearning

namespace EuclidPara

/-- **The gradient descent functor** `L_{ε,e} : Para ⥤ Learn` (Theorem III.2). A parametrised
function goes to the learner that trains it by gradient descent with step size `ε` on the error
`e`. It is well defined on morphisms because reparametrising by a linear isometry gives an
equivalent learner. -/
noncomputable def gradientDescent (e : ErrorFn) (ε : ℝ) : EuclidPara ⥤ Learn.{0} where
  obj A := Learn.mk A.space.carrier
  map {A B} f := Quotient.map (ParaMap.learner e ε) (fun _ _ h ↦ ParaMap.learner_equiv e ε h) f
  map_id A := Learn.ofLearner_eq_ofLearner (ParaMap.learner_id e ε A.space)
  map_comp {A B C} f g := by
    induction f using Quotient.ind with | _ I =>
    induction g using Quotient.ind with | _ J =>
    exact Learn.ofLearner_eq_ofLearner (ParaMap.learner_comp e ε I J)

/-- **Functoriality** (Theorem III.2): gradient descent on a composite of parametrised
functions is the composite of the gradient-descent learners. -/
theorem gradientDescent_map_comp (e : ErrorFn) (ε : ℝ) {A B C : EuclidPara} (f : A ⟶ B)
    (g : B ⟶ C) : (gradientDescent e ε).map (f ≫ g) =
      (gradientDescent e ε).map f ≫ (gradientDescent e ε).map g :=
  (gradientDescent e ε).map_comp f g

end EuclidPara

end LeanInterp.GradientLearning
