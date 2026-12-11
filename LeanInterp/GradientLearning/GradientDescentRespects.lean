import LeanInterp.GradientLearning.GradientDescent

/-!
# Gradient descent respects identities and reparametrisation

Two more facts for the functor of Theorem III.2 of Fong, Spivak and Tuyéras.

* `ParaMap.learner_id`: the learner of the identity is the identity learner. This uses the
  invertibility condition on the error function: the request of the identity returns the
  training output.
* `ParaMap.learner_equiv`: parametrised functions that differ by a linear isometry of the
  parameters give equivalent learners. So the assignment is well defined on morphisms of `Para`.
-/

namespace LeanInterp.GradientLearning

namespace ParaMap

variable {A B : Euclid}

/-- **Identities are preserved** (Theorem III.2). The learner of the identity parametrised
function is the identity learner. -/
theorem learner_id (e : ErrorFn) (ε : ℝ) (A : Euclid) :
    ((ParaMap.id A).learner e ε).Equiv (Learner.id A.carrier) := by
  refine ⟨_root_.Equiv.ofUnique _ _, fun _ _ ↦ rfl, fun _ _ _ ↦ Subsingleton.elim _ _, ?_⟩
  intro p a b
  exact (e.target_grad A a b).symm

/-- **Reparametrisation is respected.** Equivalent parametrised functions give equivalent
learners. A linear isometry of the parameters carries the gradient along with it. -/
theorem learner_equiv (e : ErrorFn) (ε : ℝ) {I J : ParaMap A B} (h : I.Equiv J) :
    (I.learner e ε).Equiv (J.learner e ε) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.toLinearEquiv.toEquiv, hφ, ?_, ?_⟩
  · intro p a b
    have hg := gradient_comp_linearIsometryEquiv φ (fun p' ↦ e.err B (J.eval p' a) b) p
    have hc : ((fun p' ↦ e.err B (J.eval p' a) b) ∘ φ) = fun p' ↦ e.err B (I.eval p' a) b :=
      funext fun p' ↦ by simp [hφ]
    rw [hc] at hg
    change φ p - ε • gradient (fun p' ↦ e.err B (J.eval p' a) b) (φ p) =
      φ (p - ε • gradient (fun p' ↦ e.err B (I.eval p' a) b) p)
    rw [map_sub, map_smul, hg]
  · intro p a b
    change e.target A a (gradient (fun a' ↦ e.err B (J.eval (φ p) a') b) a) =
      e.target A a (gradient (fun a' ↦ e.err B (I.eval p a') b) a)
    simp [hφ]

end ParaMap

end LeanInterp.GradientLearning
