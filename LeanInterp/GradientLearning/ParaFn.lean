import LeanInterp.GradientLearning.Learner

/-!
# Parametrised functions on plain types

The category `Para` of Fong, Spivak and Tuyéras has smooth maps between Euclidean spaces. Its
composition rule makes sense for any functions. This file records it on plain types, with no
smoothness and no inner product. A **parametrised function** `A → B` is a type of parameters
`P` and a function `P → A → B`.

* `ParaFn`, `ParaFn.comp`, `ParaFn.id`: the data and the composition rule of Definition III.1.
* `Learner.toParaFn`: every learner has an underlying parametrised function, its implementation.
  It forgets the update and the request. Series composition of learners goes to `ParaFn.comp`.

So the forward pass of a learner of Fong et al. is a composite of parametrised functions, and
it does not depend on the error function or the step size.
-/

universe u

namespace LeanInterp.GradientLearning

/-- A **parametrised function** from `A` to `B` on plain types: a parameter type and a function
that turns each parameter into a map `A → B`. -/
structure ParaFn (A B : Type u) where
  /-- The type of parameters. -/
  Param : Type u
  /-- The function `P → A → B`. -/
  map : Param → A → B

namespace ParaFn

variable {A B C : Type u}

/-- The identity: no parameters, the identity function. -/
abbrev id (A : Type u) : ParaFn A A where
  Param := PUnit
  map := fun _ a ↦ a

/-- **Composite** (Definition III.1): `(I ∗ J)(p, q, a) = J(q, I(p, a))`. -/
abbrev comp (I : ParaFn A B) (J : ParaFn B C) : ParaFn A C where
  Param := I.Param × J.Param
  map := fun p a ↦ J.map p.2 (I.map p.1 a)

end ParaFn

namespace Learner

variable {A B C : Type u}

/-- The parametrised function underlying a learner: its implementation. -/
abbrev toParaFn (L : Learner A B) : ParaFn A B where
  Param := L.Param
  map := L.implement

/-- **The forward pass of a composite learner is the composite of forward passes.** -/
theorem toParaFn_comp (L : Learner A B) (M : Learner B C) :
    (L.comp M).toParaFn = L.toParaFn.comp M.toParaFn := rfl

/-- The underlying parametrised function of the identity learner is the identity. -/
theorem toParaFn_id (A : Type u) : (Learner.id A).toParaFn = ParaFn.id A := rfl

end Learner

end LeanInterp.GradientLearning
