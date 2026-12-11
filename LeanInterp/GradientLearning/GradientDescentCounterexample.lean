import LeanInterp.GradientLearning.GradientDescentExamples

/-!
# The paper's equivalence of parametrised functions is too coarse

Fong, Spivak and Tuyéras call two parametrised functions equivalent when a differentiable
bijection `f` of parameter spaces satisfies `I'(f(p), a) = I(p, a)`. Cruttwell et al. remark in
their Section 6 that the functor of Theorem III.2 does not respect this relation. We prove it.

Take `I(p, a) = p` and `J(q, a) = q / 2` on the line. The map `f(p) = 2 p` is a differentiable
bijection with `J(f(p), a) = I(p, a)`. The learners of `I` and `J` for quadratic error and any
step size `ε ≠ 0` are not equivalent as learners. A rescaling of the parameters that is not an
isometry changes the gradient, and so changes the update.

* `ParaMap.identityParam`, `ParaMap.halvedParam`: the pair `I`, `J`.
* `ParaMap.not_learner_equiv_of_rescaling`: the learners are not equivalent.
-/

namespace LeanInterp.GradientLearning

open WithLp

namespace ParaMap

/-- The parametrised function `(p, a) ↦ p` on the line. -/
noncomputable abbrev identityParam : ParaMap line line where
  Param := line
  map := ⟨fun x ↦ x.fst, contDiff_fst'⟩

/-- The parametrised function `(q, a) ↦ q / 2` on the line. It is `identityParam` with the
parameter rescaled by `f(p) = 2 p`. -/
noncomputable abbrev halvedParam : ParaMap line line where
  Param := line
  map := ⟨fun x ↦ x.fst / 2, contDiff_fst'.div_const 2⟩

/-- `f(p) = 2 p` is a bijection of the parameter line that carries `identityParam` to
`halvedParam`, as the equivalence of the paper asks. -/
theorem halvedParam_eval_double (p a : ℝ) : halvedParam.eval (2 * p) a = identityParam.eval p a :=
  by
  change 2 * p / 2 = p
  ring

/-- **The paper's equivalence relation does not give a well defined functor.** The
parametrised functions `identityParam` and `halvedParam` are related by the differentiable
bijection `p ↦ 2 p`, but their quadratic-error learners with step size `ε ≠ 0` are not
equivalent. -/
theorem not_learner_equiv_of_rescaling {ε : ℝ} (hε : ε ≠ 0) :
    ¬ (identityParam.learner ErrorFn.quadratic ε).Equiv
      (halvedParam.learner ErrorFn.quadratic ε) := by
  rintro ⟨g, hI, hU, -⟩
  have hg : ∀ p : ℝ, g p = 2 * p := fun p ↦ by
    have := hI p 0
    change g p / 2 = p at this
    linarith
  have h := hU 0 0 1
  have hI0 : (identityParam.learner ErrorFn.quadratic ε).update 0 0 1 = ε := by
    have hd : HasDerivAt (fun s : ℝ ↦ s - 1) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).sub_const 1
    change (0 : ℝ) - ε • gradient (fun p' : ℝ ↦ ‖p' - 1‖ ^ 2 / 2) 0 = ε
    rw [gradient_sq_half _ _ _ hd]
    simp
  have hJ0 : (halvedParam.learner ErrorFn.quadratic ε).update (g 0) 0 1 = ε / 2 := by
    have hd : HasDerivAt (fun s : ℝ ↦ s / 2 - 1) (1 / 2) (2 * 0) := by
      simpa using ((hasDerivAt_id (2 * 0 : ℝ)).div_const 2).sub_const 1
    change g 0 - ε • gradient (fun p' : ℝ ↦ ‖p' / 2 - 1‖ ^ 2 / 2) (g 0) = ε / 2
    rw [hg 0, gradient_sq_half _ _ _ hd]
    simp only [smul_eq_mul]
    ring
  rw [hI0, hg ε] at h
  exact hε (by linarith)

end ParaMap

end LeanInterp.GradientLearning
