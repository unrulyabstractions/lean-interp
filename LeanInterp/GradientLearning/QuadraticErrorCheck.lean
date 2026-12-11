import LeanInterp.GradientLearning.SmoothCRDC

/-!
# Checking the reverse derivatives of Examples 3.4 and 3.7
(Cruttwell, Gavranović, Ghani, Wilson and Zanasi)

Example 3.4 gives the quadratic error `e(b_t, b_p) = ½ ∑ (b_p - b_t)²` and states
`R[e](b_t, b_p, α) = α · (b_p - b_t, b_t - b_p)`. Example 3.7 gives the dot product
`R[e](b_t, b_p, α) = (α · b_p, α · b_t)`. In the dot product, the first component is the
derivative in the first argument `b_t`. We compute both reverse derivatives from the definition
`R[f](x, w) = (D f(x))ᵀ w` on the line `ℝ` (one coordinate).

* `quadraticError_reverse`: the reverse derivative of the quadratic error is
  `α · (b_t - b_p, b_p - b_t)`.
* `quadraticError_reverse_ne_paper`: this differs from the printed formula whenever
  `b_t ≠ b_p`. With the paper's own convention (Example 3.7) the printed first component has the
  wrong sign. The error is a swap of the two components. It does not affect Example 4.1, which
  uses only the component for `b_p` (see `quadraticError_reverse_snd`).
* `dotProduct_reverse`: Example 3.7 is correct.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped ContDiff InnerProductSpace

namespace LeanInterp.GradientLearning

namespace SmoothCat

/-- The line `ℝ` as a Euclidean space. -/
noncomputable abbrev line : Euclid := Euclid.of ℝ

/-- A scalar smooth function of a pair, as a smooth map `ℝ × ℝ → ℝ`. -/
noncomputable def ofPair (g : ℝ → ℝ → ℝ) (hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    (line ⊗ line : Euclid) ⟶ line :=
  ⟨fun x ↦ g x.ofLp.1 x.ofLp.2,
    hg.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff⟩

/-- **Quadratic error** of Example 3.4 in one coordinate: `e(b_t, b_p) = ½ (b_p - b_t)²`. -/
noncomputable def quadraticError : (line ⊗ line : Euclid) ⟶ line :=
  ofPair (fun bt bp ↦ (bp - bt) ^ 2 / 2) (by fun_prop)

/-- **Dot product** of Example 3.7 in one coordinate: `e(b_t, b_p) = b_t · b_p`. -/
noncomputable def dotProduct : (line ⊗ line : Euclid) ⟶ line :=
  ofPair (fun bt bp ↦ bt * bp) (by fun_prop)

/-- Scalar multiples of a linear functional, on a vector. -/
theorem smul_clm_apply (c : ℝ) (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (k : WithLp 2 (ℝ × ℝ)) :
    (c • L) k = c * L k := rfl

/-- The inner product on the line is multiplication. -/
theorem inner_line (a x : ℝ) : ⟪a, x⟫_ℝ = x * a := by simp

/-- The inner product with a pair. -/
theorem inner_pair (a b : ℝ) (k : WithLp 2 (ℝ × ℝ)) :
    ⟪(WithLp.toLp 2 (a, b) : WithLp 2 (ℝ × ℝ)), k⟫_ℝ = a * k.ofLp.1 + b * k.ofLp.2 := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

/-- The derivative of the quadratic error at `(b_t, b_p)` is `k ↦ (b_p - b_t)(k₂ - k₁)`. -/
theorem fderiv_quadraticError (bt bp : ℝ) (k : WithLp 2 (ℝ × ℝ)) :
    fderiv ℝ quadraticError.toFun (WithLp.toLp 2 (bt, bp)) k =
      (bp - bt) * (k.ofLp.2 - k.ofLp.1) := by
  set ℓ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ - WithLp.fstL 2 ℝ ℝ ℝ with hℓ
  have h := ((hasDerivAt_pow 2 (ℓ (WithLp.toLp 2 (bt, bp)))).div_const 2).comp_hasFDerivAt
    (WithLp.toLp 2 (bt, bp)) ℓ.hasFDerivAt
  have e : quadraticError.toFun = fun y ↦ (ℓ y) ^ 2 / 2 := by
    funext y
    simp [quadraticError, ofPair, hℓ]
    rfl
  rw [e]
  erw [h.fderiv, smul_clm_apply]
  simp [hℓ]
  rfl

/-- The derivative of the dot product at `(b_t, b_p)` is `k ↦ b_p k₁ + b_t k₂`. -/
theorem fderiv_dotProduct (bt bp : ℝ) (k : WithLp 2 (ℝ × ℝ)) :
    fderiv ℝ dotProduct.toFun (WithLp.toLp 2 (bt, bp)) k = bp * k.ofLp.1 + bt * k.ofLp.2 := by
  have h := (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.mul (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
    (x := WithLp.toLp 2 (bt, bp))
  have e : dotProduct.toFun = ⇑(WithLp.fstL 2 ℝ ℝ ℝ) * ⇑(WithLp.sndL 2 ℝ ℝ ℝ) := rfl
  rw [e]
  erw [h.fderiv]
  change (_ + _ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) k = _
  rw [_root_.add_apply, smul_clm_apply, smul_clm_apply]
  simp
  ring

/-- **Reverse derivative of the quadratic error.** `R[e](b_t, b_p, α) = α · (b_t - b_p,
b_p - b_t)`: the first component is the derivative in `b_t`, as in Example 3.7. -/
theorem quadraticError_reverse (bt bp α : ℝ) :
    (reverse quadraticError).toFun (WithLp.toLp 2 (WithLp.toLp 2 (bt, bp), α)) =
      WithLp.toLp 2 (α * (bt - bp), α * (bp - bt)) := by
  refine (reverse_apply quadraticError (WithLp.toLp 2 (bt, bp)) α).trans ?_
  refine adjoint_eq_of_inner _ _ _ fun (k : WithLp 2 (ℝ × ℝ)) ↦ ?_
  rw [fderiv_quadraticError]
  refine (inner_pair _ _ k).trans (Eq.trans ?_ (inner_line _ _).symm)
  ring

/-- **Reverse derivative of the dot product** (Example 3.7): `R[e](b_t, b_p, α) = (α b_p, α b_t)`.
The printed formula is correct. -/
theorem dotProduct_reverse (bt bp α : ℝ) :
    (reverse dotProduct).toFun (WithLp.toLp 2 (WithLp.toLp 2 (bt, bp), α)) =
      WithLp.toLp 2 (α * bp, α * bt) := by
  refine (reverse_apply dotProduct (WithLp.toLp 2 (bt, bp)) α).trans ?_
  refine adjoint_eq_of_inner _ _ _ fun (k : WithLp 2 (ℝ × ℝ)) ↦ ?_
  rw [fderiv_dotProduct]
  refine (inner_pair _ _ k).trans (Eq.trans ?_ (inner_line _ _).symm)
  ring

/-- The formula printed in Example 3.4: `α · (b_p - b_t, b_t - b_p)`. -/
def printedQuadraticReverse (bt bp α : ℝ) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (α * (bp - bt), α * (bt - bp))

/-- **The printed formula of Example 3.4 is not the reverse derivative.** At
`b_t = 0`, `b_p = 1`, `α = 1` the true value is `(-1, 1)` and the printed value is `(1, -1)`.
The derivative of `½ (b_p - b_t)²` in `b_t` is `b_t - b_p = -1`. -/
theorem quadraticError_reverse_ne_printed :
    (reverse quadraticError).toFun (WithLp.toLp 2 (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)), (1 : ℝ))) ≠
      printedQuadraticReverse 0 1 1 := by
  rw [quadraticError_reverse]
  intro h
  have := congrArg (fun x : WithLp 2 (ℝ × ℝ) ↦ x.ofLp.1) h
  norm_num [printedQuadraticReverse] at this

/-- **The printed formula is the true one with its two components swapped.** So the printed
formula is correct if its pair is read in the order `(b_p, b_t)`, but Example 3.7 and the type
`R[e] : B × B × ℝ → B × B` use the order `(b_t, b_p)`. -/
theorem printed_eq_swap (bt bp α : ℝ) :
    printedQuadraticReverse bt bp α =
      WithLp.toLp 2 ((WithLp.toLp 2 (α * (bt - bp), α * (bp - bt)) : WithLp 2 (ℝ × ℝ)).ofLp.2,
        (WithLp.toLp 2 (α * (bt - bp), α * (bp - bt)) : WithLp 2 (ℝ × ℝ)).ofLp.1) := rfl

/-- **The component sent to the model.** The `b_p` component of `R[e](b_t, b_p, α)` is
`α · (b_p - b_t)`. Example 4.1 passes exactly this value, `α · (f(p, a) - b_t)`, to the model, so
Example 4.1 agrees with the true reverse derivative and not with the printed formula. -/
theorem quadraticError_reverse_snd (bt bp α : ℝ) :
    ((reverse quadraticError).toFun (WithLp.toLp 2 (WithLp.toLp 2 (bt, bp), α))).ofLp.2 =
      α * (bp - bt) := by
  rw [quadraticError_reverse]

end SmoothCat

end LeanInterp.GradientLearning
