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

/-- **RD.3**: `R[π₁] = π₁ ; ι₁`. -/
theorem reverse_snd (V W : Euclid) :
    reverse (snd V W) = snd (V ⊗ W) W ≫ (lift 0 (𝟙 W) : W ⟶ V ⊗ W) := by
  refine hom_ext_prod fun x w ↦ ?_
  have h : (snd V W).toFun = ⇑(WithLp.sndL 2 ℝ V W) := rfl
  rw [reverse_apply]
  refine adjoint_eq_of_inner _ _ _ fun k ↦ ?_
  have e : (snd (V ⊗ W) W ≫ (lift 0 (𝟙 W) : W ⟶ V ⊗ W)).toFun (WithLp.toLp 2 (x, w)) =
      WithLp.toLp 2 ((0 : V), w) := rfl
  have key : ⟪(WithLp.toLp 2 ((0 : V), w) : WithLp 2 (V × W)), k⟫_ℝ =
      ⟪w, (WithLp.sndL 2 ℝ V W) k⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp
  rw [e, h, ContinuousLinearMap.fderiv]
  exact key

/-- **RD.4**: `R[⟨f, g⟩] = (1 × π₀) ; R[f] + (1 × π₁) ; R[g]`. -/
theorem reverse_lift (f : U ⟶ V) (g : U ⟶ W) :
    reverse (lift f g) = (𝟙 U ⊗ₘ fst V W) ≫ reverse f + (𝟙 U ⊗ₘ snd V W) ≫ reverse g := by
  refine hom_ext_prod fun u vw ↦ ?_
  have hf := (differentiableAt f u).hasFDerivAt
  have hg := (differentiableAt g u).hasFDerivAt
  have hd : HasFDerivAt (lift f g).toFun
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap ∘L
        (fderiv ℝ f.toFun u).prod (fderiv ℝ g.toFun u)) u :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.hasFDerivAt.comp u (hf.prodMk hg)
  rw [add_toLp, comp_apply, comp_apply, tensorHom_toLp, tensorHom_toLp, reverse_apply,
    reverse_apply, reverse_apply]
  refine adjoint_eq_of_inner _ _ _ fun k ↦ ?_
  rw [hd.fderiv, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply]
  simp

/-- **RD.4**: `R[!_A] = 0`. -/
theorem reverse_toUnit (V : Euclid) : reverse (toUnit V) = 0 := by
  refine hom_ext_prod fun v w ↦ ?_
  have h : (toUnit V).toFun = fun _ ↦ 0 := rfl
  change ContinuousLinearMap.adjoint (fderiv ℝ (toUnit V).toFun v) w = 0
  rw [h]
  simp

/-- **Smooth maps are a Cartesian reverse differential category** (Example 2.8), for the axioms
RD.1 to RD.5. The reverse derivative is `R[f](x, w) = (D f(x))ᵀ w`. -/
noncomputable def reverseDerivative : ReverseDerivative Euclid where
  reverse := reverse
  reverse_id := reverse_id
  reverse_comp := reverse_comp
  reverse_add := reverse_add
  reverse_zero := reverse_zero
  reverse_add_vector := reverse_add_vector
  reverse_zero_vector := reverse_zero_vector
  reverse_fst := reverse_fst
  reverse_snd := reverse_snd
  reverse_lift := reverse_lift
  reverse_toUnit := reverse_toUnit

/-- **Proposition 2.7 for smooth maps**: the functor `R : Smooth → Lens Smooth` sending `V` to
`(V, V)` and `f` to `(f, R[f])`. -/
noncomputable def rLens : Euclid ⥤ Lens Euclid := reverseDerivative.toReverseDerivativeCore.functor

end SmoothCat

end LeanInterp.GradientLearning
