import Mathlib

/-!
# Calculus facts about gradients

Three small facts about the gradient `∇ f x` of a real function on a real inner product space,
used for the chain rule behind backpropagation (Fong, Spivak and Tuyéras, Theorem III.2).

* `gradient_eq_iff_fderiv_eq`: two functions have the same gradient exactly when they have the
  same derivative.
* `gradient_comp_congr`: composing two functions that have the same gradient with a
  differentiable map keeps the gradients equal. This is the chain rule in the form we need.
* `gradient_prod`: the gradient of a function on a product space is the pair of its two partial
  gradients.
-/

namespace LeanInterp.GradientLearning

open WithLp InnerProductSpace

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Two real functions have equal gradients at a point exactly when their derivatives agree
there. -/
theorem gradient_eq_iff_fderiv_eq {f g : X → ℝ} {x : X} :
    gradient f x = gradient g x ↔ fderiv ℝ f x = fderiv ℝ g x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [gradient, h]⟩
  have hf := toDual_gradient (𝕜 := ℝ) (f := f) (x := x)
  have hg := toDual_gradient (𝕜 := ℝ) (f := g) (x := x)
  rw [← hf, ← hg, h]

/-- Adding a constant does not change the gradient. -/
theorem gradient_add_const (f : X → ℝ) (c : ℝ) :
    gradient (fun x ↦ f x + c) = gradient f := by
  funext x
  simp [gradient, fderiv_add_const]

/-- Adding a constant on the left does not change the gradient. -/
theorem gradient_const_add (f : X → ℝ) (c : ℝ) :
    gradient (fun x ↦ c + f x) = gradient f := by
  simp only [add_comm c]
  exact gradient_add_const f c

/-- **Chain rule for gradients, in the form used for backpropagation.** If `ψ₁` and `ψ₂` have
the same gradient at `g x`, then `ψ₁ ∘ g` and `ψ₂ ∘ g` have the same gradient at `x`. -/
theorem gradient_comp_congr {ψ₁ ψ₂ : Y → ℝ} {g : X → Y} {x : X}
    (h₁ : DifferentiableAt ℝ ψ₁ (g x)) (h₂ : DifferentiableAt ℝ ψ₂ (g x))
    (hg : DifferentiableAt ℝ g x) (h : gradient ψ₁ (g x) = gradient ψ₂ (g x)) :
    gradient (ψ₁ ∘ g) x = gradient (ψ₂ ∘ g) x := by
  rw [gradient_eq_iff_fderiv_eq] at h ⊢
  rw [fderiv_comp x h₁ hg, fderiv_comp x h₂ hg, h]

/-- **Gradients are equivariant under linear isometries.** If `φ` is a linear isometry
equivalence, the gradient of `g ∘ φ` at `x` is `φ⁻¹` of the gradient of `g` at `φ x`. A rotation
or a reflection of the parameters rotates or reflects the gradient. -/
theorem gradient_comp_linearIsometryEquiv (φ : X ≃ₗᵢ[ℝ] Y) (g : Y → ℝ) (x : X) :
    φ (gradient (g ∘ φ) x) = gradient g (φ x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z, rfl⟩ := φ.surjective y
  rw [φ.inner_map_map, inner_gradient_left, inner_gradient_left]
  exact congrArg (fun L ↦ L z) (φ.toContinuousLinearEquiv.comp_right_fderiv (f := g) (x := x))

section Product

variable {P Q : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The derivative of a function on a product along the first factor. -/
theorem fderiv_comp_inl {φ : WithLp 2 (P × Q) → ℝ} {p : P} {q : Q}
    (hφ : DifferentiableAt ℝ φ (toLp 2 (p, q))) (h : P) :
    fderiv ℝ (fun p' ↦ φ (toLp 2 (p', q))) p h = fderiv ℝ φ (toLp 2 (p, q)) (toLp 2 (h, 0)) := by
  have hι : HasFDerivAt (fun p' : P ↦ (toLp 2 (p', q) : WithLp 2 (P × Q)))
      ((prodContinuousLinearEquiv 2 ℝ P Q).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ P Q)) p := by
    have := ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) q p))
    exact (prodContinuousLinearEquiv 2 ℝ P Q).symm.hasFDerivAt.comp p this
  have h2 := (hφ.hasFDerivAt.comp p hι).fderiv
  rw [show (fun p' : P ↦ φ (toLp 2 (p', q))) = φ ∘ fun p' : P ↦ (toLp 2 (p', q) : WithLp 2 (P × Q))
    from rfl, h2]
  rfl

/-- The derivative of a function on a product along the second factor. -/
theorem fderiv_comp_inr {φ : WithLp 2 (P × Q) → ℝ} {p : P} {q : Q}
    (hφ : DifferentiableAt ℝ φ (toLp 2 (p, q))) (h : Q) :
    fderiv ℝ (fun q' ↦ φ (toLp 2 (p, q'))) q h = fderiv ℝ φ (toLp 2 (p, q)) (toLp 2 (0, h)) := by
  have hι : HasFDerivAt (fun q' : Q ↦ (toLp 2 (p, q') : WithLp 2 (P × Q)))
      ((prodContinuousLinearEquiv 2 ℝ P Q).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ P Q)) q := by
    have := ((hasFDerivAt_const (𝕜 := ℝ) p q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q))
    exact (prodContinuousLinearEquiv 2 ℝ P Q).symm.hasFDerivAt.comp q this
  have h2 := (hφ.hasFDerivAt.comp q hι).fderiv
  rw [show (fun q' : Q ↦ φ (toLp 2 (p, q'))) = φ ∘ fun q' : Q ↦ (toLp 2 (p, q') : WithLp 2 (P × Q))
    from rfl, h2]
  rfl

/-- **The gradient on a product is the pair of partial gradients.** -/
theorem gradient_prod [CompleteSpace P] [CompleteSpace Q] {φ : WithLp 2 (P × Q) → ℝ} {p : P} {q : Q}
    (hφ : DifferentiableAt ℝ φ (toLp 2 (p, q))) :
    gradient φ (toLp 2 (p, q)) = toLp 2 (gradient (fun p' ↦ φ (toLp 2 (p', q))) p,
      gradient (fun q' ↦ φ (toLp 2 (p, q'))) q) := by
  apply (toDual ℝ (WithLp 2 (P × Q))).injective
  rw [toDual_gradient]
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hsplit : h = toLp 2 (h.fst, 0) + toLp 2 (0, h.snd) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  rw [hsplit, map_add, ← fderiv_comp_inl hφ, ← fderiv_comp_inr hφ]
  simp [toDual_apply_apply, inner_gradient_left]

end Product

end LeanInterp.GradientLearning
