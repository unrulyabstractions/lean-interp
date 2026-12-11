import LeanInterp.GradientLearning.GradientDescentRespects
import LeanInterp.GradientLearning.ErrorFnAdditive

/-!
# Gradient descent is monoidal (Fong, Spivak and Tuyéras, Theorem III.2)

The functor `L_{ε,e}` of the paper is symmetric monoidal. The monoidal product of
parametrised functions runs them side by side. The product of Euclidean spaces is
`WithLp 2 (V × W)`, while the product of sets in `Learn` is `V × W`. So the comparison between
the two sides is the identity map `WithLp.equiv`, which we write as the learner
`Learner.ofEquiv` of a bijection.

* `ParaMap.learner_tensor`: running two parametrised functions side by side and training the
  pair is the same as training each and running the learners side by side.
* `ParaMap.learner_swap`: the braiding goes to the braiding.

Both need the error function to be additive (`ErrorFn.Additive`).
-/

namespace LeanInterp.GradientLearning

open WithLp

namespace ParaMap

variable {A B C D : Euclid}

/-- The update of a side-by-side learner updates each side separately (additive error). -/
theorem update_tensor (e : ErrorFn) (h : e.Additive) (ε : ℝ) (I : ParaMap A B)
    (J : ParaMap C D) (p : I.Param) (q : J.Param) (a : A) (c : C) (b : B) (d : D) :
    ((I.tensor J).learner e ε).update (toLp 2 (p, q)) (toLp 2 (a, c)) (toLp 2 (b, d)) =
      toLp 2 ((I.learner e ε).update p a b, (J.learner e ε).update q c d) := by
  have hφ : DifferentiableAt ℝ
      (fun v ↦ e.err (B.prod D) ((I.tensor J).eval v (toLp 2 (a, c))) (toLp 2 (b, d)))
      (toLp 2 (p, q)) :=
    ((e.differentiable _ _).comp ((I.tensor J).eval_differentiable_left _)) _
  have key := gradient_prod hφ
  have e1 : (fun p' ↦ e.err (B.prod D) ((I.tensor J).eval (toLp 2 (p', q)) (toLp 2 (a, c)))
      (toLp 2 (b, d))) = fun p' ↦ e.err B (I.eval p' a) b + e.err D (J.eval q c) d :=
    funext fun p' ↦ h.prod B D _ _ _ _
  have e2 : (fun q' ↦ e.err (B.prod D) ((I.tensor J).eval (toLp 2 (p, q')) (toLp 2 (a, c)))
      (toLp 2 (b, d))) = fun q' ↦ e.err B (I.eval p a) b + e.err D (J.eval q' c) d :=
    funext fun q' ↦ h.prod B D _ _ _ _
  change toLp 2 (p, q) - ε • gradient (fun v ↦ e.err (B.prod D)
    ((I.tensor J).eval v (toLp 2 (a, c))) (toLp 2 (b, d))) (toLp 2 (p, q)) = _
  rw [key, e1, e2, gradient_add_const, gradient_const_add]
  rfl

/-- The request of a side-by-side learner is the pair of requests (additive error). -/
theorem request_tensor (e : ErrorFn) (h : e.Additive) (ε : ℝ) (I : ParaMap A B)
    (J : ParaMap C D) (p : I.Param) (q : J.Param) (a : A) (c : C) (b : B) (d : D) :
    ((I.tensor J).learner e ε).request (toLp 2 (p, q)) (toLp 2 (a, c)) (toLp 2 (b, d)) =
      toLp 2 ((I.learner e ε).request p a b, (J.learner e ε).request q c d) := by
  have hφ : DifferentiableAt ℝ
      (fun x ↦ e.err (B.prod D) ((I.tensor J).eval (toLp 2 (p, q)) x) (toLp 2 (b, d)))
      (toLp 2 (a, c)) :=
    ((e.differentiable _ _).comp ((I.tensor J).eval_differentiable_right _)) _
  have key := gradient_prod hφ
  have e1 : (fun a' ↦ e.err (B.prod D) ((I.tensor J).eval (toLp 2 (p, q)) (toLp 2 (a', c)))
      (toLp 2 (b, d))) = fun a' ↦ e.err B (I.eval p a') b + e.err D (J.eval q c) d :=
    funext fun a' ↦ h.prod B D _ _ _ _
  have e2 : (fun c' ↦ e.err (B.prod D) ((I.tensor J).eval (toLp 2 (p, q)) (toLp 2 (a, c')))
      (toLp 2 (b, d))) = fun c' ↦ e.err B (I.eval p a) b + e.err D (J.eval q c') d :=
    funext fun c' ↦ h.prod B D _ _ _ _
  change e.target (A.prod C) (toLp 2 (a, c)) (gradient (fun x ↦ e.err (B.prod D)
    ((I.tensor J).eval (toLp 2 (p, q)) x) (toLp 2 (b, d))) (toLp 2 (a, c))) = _
  rw [key, e1, e2, gradient_add_const, gradient_const_add, ErrorFn.target_prod h]

/-- **Gradient descent preserves the monoidal product** (Theorem III.2). The comparison maps
between `V × W` and `WithLp 2 (V × W)` are the learners `Learner.ofEquiv` of the identity. -/
theorem learner_tensor (e : ErrorFn) (h : e.Additive) (ε : ℝ) (I : ParaMap A B)
    (J : ParaMap C D) :
    ((Learner.ofEquiv (WithLp.equiv 2 (A × C)).symm).comp ((I.tensor J).learner e ε)).Equiv
      (((I.learner e ε).tensor (J.learner e ε)).comp
        (Learner.ofEquiv (WithLp.equiv 2 (B × D)).symm)) := by
  refine ⟨((_root_.Equiv.punitProd _).trans (WithLp.equiv 2 _)).trans
    (_root_.Equiv.prodPUnit _).symm, ?_, ?_, ?_⟩
  · rintro ⟨u, ⟨⟨p, q⟩⟩⟩ x
    rfl
  · rintro ⟨u, ⟨⟨p, q⟩⟩⟩ x ⟨⟨b, d⟩⟩
    have hu := update_tensor e h ε I J p q x.1 x.2 b d
    refine Prod.ext ?_ rfl
    change _ = WithLp.ofLp (((I.tensor J).learner e ε).update (toLp 2 (p, q)) (toLp 2 x)
      (toLp 2 (b, d)))
    rw [hu]
    rfl
  · rintro ⟨u, ⟨⟨p, q⟩⟩⟩ x ⟨⟨b, d⟩⟩
    have hr := request_tensor e h ε I J p q x.1 x.2 b d
    change _ = WithLp.ofLp (((I.tensor J).learner e ε).request (toLp 2 (p, q)) (toLp 2 x)
      (toLp 2 (b, d)))
    rw [hr]
    rfl

/-- The request of the swap is the swap of the training output (additive error). -/
theorem request_swap (e : ErrorFn) (h : e.Additive) (ε : ℝ) (p : (swap A B).Param) (a : A)
    (b : B) (y₁ : B) (y₂ : A) :
    ((swap A B).learner e ε).request p (toLp 2 (a, b)) (toLp 2 (y₁, y₂)) = toLp 2 (y₂, y₁) := by
  have hf : (fun x : WithLp 2 (A × B) ↦
      e.err (B.prod A) ((swap A B).eval p x) (toLp 2 (y₁, y₂))) =
      fun x ↦ e.err (A.prod B) x (toLp 2 (y₂, y₁)) := by
    funext x
    change e.err (B.prod A) (toLp 2 (x.snd, x.fst)) (toLp 2 (y₁, y₂)) = _
    rw [h.prod, add_comm]
    exact (h.prod A B x.fst y₂ x.snd y₁).symm
  change e.target (A.prod B) (toLp 2 (a, b)) (gradient (fun x : WithLp 2 (A × B) ↦
    e.err (B.prod A) ((swap A B).eval p x) (toLp 2 (y₁, y₂))) (toLp 2 (a, b))) = _
  rw [hf]
  exact e.target_grad (A.prod B) _ _

/-- **Gradient descent preserves the braiding** (Theorem III.2): the learner of the swap is the
swap, whose request swaps the training output back. -/
theorem learner_swap (e : ErrorFn) (h : e.Additive) (ε : ℝ) (A B : Euclid) :
    ((Learner.ofEquiv (WithLp.equiv 2 (A × B)).symm).comp ((swap A B).learner e ε)).Equiv
      ((Learner.ofEquiv (_root_.Equiv.prodComm A B)).comp
        (Learner.ofEquiv (WithLp.equiv 2 (B × A)).symm)) := by
  refine ⟨_root_.Equiv.ofUnique _ _, fun _ _ ↦ rfl, fun _ _ _ ↦ Subsingleton.elim _ _, ?_⟩
  rintro ⟨u, p⟩ x ⟨⟨y₁, y₂⟩⟩
  have hr := request_swap e h ε p x.1 x.2 y₁ y₂
  change _ = WithLp.ofLp (((swap A B).learner e ε).request p (toLp 2 x) (toLp 2 (y₁, y₂)))
  rw [hr]
  rfl

end ParaMap

end LeanInterp.GradientLearning
