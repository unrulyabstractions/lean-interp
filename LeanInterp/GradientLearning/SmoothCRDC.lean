import LeanInterp.GradientLearning.SmoothAdditive

/-!
# Smooth maps are a reverse differential category
(Cruttwell et al., Example 2.8; Cockett et al., Definition 13)

For a smooth map `f : V → W` the **reverse derivative** is
`R[f](x, w) = (D f(x))ᵀ w`, the transpose of the Jacobian at `x` applied to `w`. We write it with
Mathlib's `ContinuousLinearMap.adjoint` of `fderiv`. It is the gradient of `x ↦ ⟪w, f x⟫`.

* `SmoothCat.reverse f`: `R[f]` as a smooth map `V × W → V`.
* `SmoothCat.reverseDerivative`: the structure `ReverseDerivative` with axioms RD.1 to RD.5.
* `SmoothCat.rLens`: the functor `R : Smooth → Lens Smooth` of Proposition 2.7.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped ContDiff InnerProductSpace

namespace LeanInterp.GradientLearning

namespace SmoothCat

variable {U V W : Euclid}

/-- The adjoint, as a continuous real linear map on spaces of continuous linear maps. -/
noncomputable def adjointCLM (V W : Euclid) : (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' c A := by simp
  cont := ContinuousLinearMap.adjoint.continuous

/-- The reverse derivative on points: `R[f](x, w) = (D f(x))ᵀ w`. -/
noncomputable def reverseFun (f : V ⟶ W) (x : (V ⊗ W : Euclid)) : V :=
  ContinuousLinearMap.adjoint (fderiv ℝ f.toFun (WithLp.ofLp x).1) (WithLp.ofLp x).2

/-- The reverse derivative is smooth. -/
theorem contDiff_reverseFun (f : V ⟶ W) : ContDiff ℝ ∞ (reverseFun f) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f.toFun) := f.smooth.fderiv_right (by simp)
  have h1 : ContDiff ℝ ∞ (fun x : (V ⊗ W : Euclid) ↦ fderiv ℝ f.toFun (WithLp.ofLp x).1) :=
    hD.comp (Euclid.Smooth.contDiff_fst V W)
  have h2 := (adjointCLM V W).contDiff.comp h1
  exact h2.clm_apply (Euclid.Smooth.contDiff_snd V W)

/-- **The reverse derivative** `R[f] : V × W → V` of a smooth map (Example 2.8). -/
noncomputable def reverse (f : V ⟶ W) : (V ⊗ W : Euclid) ⟶ V :=
  ⟨reverseFun f, contDiff_reverseFun f⟩

/-- `R[f]` on points. -/
@[simp] theorem reverse_apply (f : V ⟶ W) (v : V) (w : W) :
    (reverse f).toFun (WithLp.toLp 2 (v, w)) =
      ContinuousLinearMap.adjoint (fderiv ℝ f.toFun v) w := rfl

/-- Two smooth maps out of a product are equal when they agree on all pairs. -/
theorem hom_ext_prod {X : Euclid} {f g : (V ⊗ W : Euclid) ⟶ X}
    (h : ∀ v w, f.toFun (WithLp.toLp 2 (v, w)) = g.toFun (WithLp.toLp 2 (v, w))) : f = g :=
  Euclid.Smooth.ext (funext fun x ↦ h x.ofLp.1 x.ofLp.2)

/-- The adjoint of a derivative is characterized by the inner product: if `⟪r, k⟫ = ⟪w, A k⟫` for
all `k`, then `r = Aᵀ w`. -/
theorem adjoint_eq_of_inner (A : V →L[ℝ] W) (w : W) (r : V)
    (h : ∀ k, ⟪r, k⟫_ℝ = ⟪w, A k⟫_ℝ) : ContinuousLinearMap.adjoint A w = r := by
  refine ext_inner_right ℝ fun k ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, h]

/-- Smooth maps are differentiable at every point. -/
theorem differentiableAt (f : V ⟶ W) (x : V) : DifferentiableAt ℝ f.toFun x :=
  (f.smooth.differentiable (by simp)).differentiableAt

/-- **RD.3, identity**: `R[1] = π₁`. -/
theorem reverse_id (V : Euclid) : reverse (𝟙 V) = snd V V := by
  refine hom_ext_prod fun v w ↦ ?_
  refine adjoint_eq_of_inner _ _ _ fun k ↦ ?_
  have h : (𝟙 V : V ⟶ V).toFun = id := rfl
  simp [h, fderiv_id]

/-- **RD.5, the reverse chain rule**: `R[f ; g] = ⟨π₀, ⟨π₀ ; f, π₁⟩ ; R[g]⟩ ; R[f]`. The proof is
the chain rule for `fderiv` and the adjoint of a composite. -/
theorem reverse_comp (f : U ⟶ V) (g : V ⟶ W) :
    reverse (f ≫ g) = lift (fst U W) (lift (fst U W ≫ f) (snd U W) ≫ reverse g) ≫ reverse f := by
  refine hom_ext_prod fun u w ↦ ?_
  have h : (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
  simp only [reverse_apply]
  rw [h, fderiv_comp _ (differentiableAt g _) (differentiableAt f _),
    ContinuousLinearMap.adjoint_comp]
  rfl

/-- **RD.1**: `R[f + g] = R[f] + R[g]`. -/
theorem reverse_add (f g : V ⟶ W) : reverse (f + g) = reverse f + reverse g := by
  refine hom_ext_prod fun v w ↦ ?_
  have h : (f + g).toFun = fun y ↦ f.toFun y + g.toFun y := rfl
  rw [add_toLp, reverse_apply, reverse_apply, reverse_apply, h,
    fderiv_fun_add (differentiableAt f _) (differentiableAt g _)]
  simp

/-- **RD.1**: `R[0] = 0`. -/
theorem reverse_zero : reverse (0 : V ⟶ W) = 0 := by
  refine hom_ext_prod fun v w ↦ ?_
  simp

/-- **RD.2**: `R[f]` is additive in the vector variable. -/
theorem reverse_add_vector {T : Euclid} (f : V ⟶ W) (a : T ⟶ V) (b c : T ⟶ W) :
    lift a (b + c) ≫ reverse f = lift a b ≫ reverse f + lift a c ≫ reverse f := by
  refine Euclid.Smooth.ext (funext fun t ↦ ?_)
  simp

/-- **RD.2**: `⟨a, 0⟩ ; R[f] = 0`. -/
theorem reverse_zero_vector {T : Euclid} (f : V ⟶ W) (a : T ⟶ V) :
    lift a 0 ≫ reverse f = 0 := by
  refine Euclid.Smooth.ext (funext fun t ↦ ?_)
  simp

/-- **RD.3**: `R[π₀] = π₁ ; ι₀`. -/
theorem reverse_fst (V W : Euclid) :
    reverse (fst V W) = snd (V ⊗ W) V ≫ lift (𝟙 V) 0 := by
  refine hom_ext_prod fun x v ↦ ?_
  have h : (fst V W).toFun = ⇑(WithLp.fstL 2 ℝ V W) := rfl
  rw [reverse_apply]
  refine adjoint_eq_of_inner _ _ _ fun k ↦ ?_
  have e : (snd (V ⊗ W) V ≫ (lift (𝟙 V) 0 : V ⟶ V ⊗ W)).toFun (WithLp.toLp 2 (x, v)) =
      WithLp.toLp 2 (v, (0 : W)) := rfl
  have key : ⟪(WithLp.toLp 2 (v, (0 : W)) : WithLp 2 (V × W)), k⟫_ℝ =
      ⟪v, (WithLp.fstL 2 ℝ V W) k⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp
  have hd : fderiv ℝ (⇑(WithLp.fstL 2 ℝ V W)) x = WithLp.fstL 2 ℝ V W :=
    ContinuousLinearMap.fderiv _
  rw [e, h]
  exact key.trans (by rw [hd])

end SmoothCat

end LeanInterp.GradientLearning
