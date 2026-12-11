import LeanInterp.CategoricalCybernetics.ParaLaws
import LeanInterp.GradientLearning.ParaCategory
import LeanInterp.GradientLearning.Smooth
import LeanInterp.GradientLearning.GradientDescentCounterexample

/-!
# Bridge: the `Para` of Fong, Spivak and Tuyéras maps to `Para(Smooth)`

A parametrised function of Fong et al. is a cell of `Para` for the self-action of `Smooth`
(Capucci et al., Definition 2, with `M = C = Smooth`). Composition agrees up to the swap of
the two parameter spaces, because Fong et al. write the first factor's parameter first. The two
categories identify cells differently: Fong et al. use linear isometries of parameters, the
general `Para` uses any isomorphism of `Smooth`.

* `paraMapToHom`, `paraMapToHom_comp`, `paraMapToHom_id`, `paraMapToHom_equiv`: the comparison.
* `fstToPara`: the functor `EuclidPara ⥤ Para Euclid Euclid`.
* `fstToPara_not_faithful`: it is not faithful, by the rescaling counterexample of
  `GradientDescentCounterexample.lean`.
-/

open CategoryTheory MonoidalCategory

namespace LeanInterp.Bridges

open GradientLearning CategoricalCybernetics

/-- **A parametrised function of Fong, Spivak and Tuyéras as a cell of `Para(Smooth)`.** -/
def paraMapToHom {A B : Euclid} (I : ParaMap A B) : ParaHom Euclid A B := ⟨I.Param, I.map⟩

/-- **The swap of two Euclidean spaces** as an isomorphism of `Smooth`. -/
noncomputable def swapIso (P Q : Euclid) : (P ⊗ Q : Euclid) ≅ (Q ⊗ P : Euclid) where
  hom := ⟨fun x ↦ WithLp.toLp 2 ((WithLp.ofLp x).2, (WithLp.ofLp x).1),
    contDiff_toLp_pair contDiff_snd' contDiff_fst'⟩
  inv := ⟨fun x ↦ WithLp.toLp 2 ((WithLp.ofLp x).2, (WithLp.ofLp x).1),
    contDiff_toLp_pair contDiff_snd' contDiff_fst'⟩
  hom_inv_id := Euclid.Smooth.ext rfl
  inv_hom_id := Euclid.Smooth.ext rfl

/-- **A linear isometry of Euclidean spaces as an isomorphism of `Smooth`.** -/
noncomputable def isoOfIsometry {P Q : Euclid} (φ : P ≃ₗᵢ[ℝ] Q) : P ≅ Q where
  hom := ⟨φ, φ.contDiff⟩
  inv := ⟨φ.symm, φ.symm.contDiff⟩
  hom_inv_id := Euclid.Smooth.ext (funext fun p ↦ φ.symm_apply_apply p)
  inv_hom_id := Euclid.Smooth.ext (funext fun q ↦ φ.apply_symm_apply q)

/-- **Composition agrees up to reparametrisation by the swap.** Fong et al. write the parameters
of `I ∗ J` as `P × Q`, with the first map first. Capucci et al. write `N ⊙ M`, with the second map
first. The two cells differ by the swap of parameters, an isometry. -/
theorem paraMapToHom_comp {A B C : Euclid} (I : ParaMap A B) (J : ParaMap B C) :
    (paraMapToHom (I.comp J)).Equiv ((paraMapToHom I).comp (paraMapToHom J)) :=
  ⟨swapIso I.Param J.Param, Euclid.Smooth.ext (funext fun _ ↦ rfl)⟩

/-- **Identities agree.** -/
theorem paraMapToHom_id (A : Euclid) :
    (paraMapToHom (ParaMap.id A)).Equiv (ParaHom.id A) :=
  ⟨Iso.refl _, Euclid.Smooth.ext (funext fun _ ↦ rfl)⟩

/-- **Equivalence of Fong et al. implies equivalence in `Para(Smooth)`**: a linear isometry of
parameters is an isomorphism of `Smooth`. -/
theorem paraMapToHom_equiv {A B : Euclid} {I J : ParaMap A B} (h : I.Equiv J) :
    (paraMapToHom I).Equiv (paraMapToHom J) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨isoOfIsometry φ, Euclid.Smooth.ext (funext fun x ↦ ?_)⟩
  obtain ⟨p, a⟩ := x
  exact hφ p a

/-- **The comparison functor** from the category `Para` of Fong, Spivak and Tuyéras (quotiented
by isometric reparametrisation) to the category `Para(Smooth)` of Cruttwell et al., which is the
construction of Capucci et al. for the self-action of `Smooth`. It preserves composition and
identities. -/
noncomputable def fstToPara : EuclidPara ⥤ Para Euclid Euclid where
  obj A := ⟨A.space⟩
  map {A B} f := Quotient.lift (fun I : ParaMap A.space B.space ↦
      (Para.ofHom (paraMapToHom I) : (⟨A.space⟩ : Para Euclid Euclid) ⟶ ⟨B.space⟩))
    (fun _ _ h ↦ Para.ofHom_eq (paraMapToHom_equiv h)) f
  map_id A := Para.ofHom_eq (paraMapToHom_id A.space)
  map_comp {A B C} f g := by
    induction f using Quotient.inductionOn with | _ I =>
    induction g using Quotient.inductionOn with | _ J =>
    exact Para.ofHom_eq (paraMapToHom_comp I J)

/-- Doubling is an isomorphism of the line in `Smooth`, but it is not an isometry. -/
noncomputable def doubleIso : line ≅ line where
  hom := ⟨fun p ↦ 2 * p, contDiff_const.mul contDiff_id⟩
  inv := ⟨fun p ↦ p / 2, contDiff_id.div_const 2⟩
  hom_inv_id := Euclid.Smooth.ext (funext fun p ↦ by change 2 * p / 2 = p; ring)
  inv_hom_id := Euclid.Smooth.ext (funext fun p ↦ by change 2 * (p / 2) = p; ring)

/-- **`Para(Smooth)` identifies more than `Para` of Fong et al.** The cells `(p, a) ↦ p` and
`(q, a) ↦ q / 2` of the line are related by the isomorphism `p ↦ 2 p` of parameters, so they
are the same morphism of `Para(Smooth)`. -/
theorem identityParam_equiv_halvedParam :
    (paraMapToHom ParaMap.identityParam).Equiv (paraMapToHom ParaMap.halvedParam) :=
  ⟨doubleIso, Euclid.Smooth.ext (funext fun x ↦ by
    obtain ⟨p, a⟩ := x
    exact ParaMap.halvedParam_eval_double p a)⟩

/-- **The comparison functor is not faithful.** The two cells above are different morphisms of
the category `Para` of Fong et al.: if they were equal, the gradient-descent learners of
Theorem III.2 would be equivalent (`ParaMap.learner_equiv`), and they are not
(`ParaMap.not_learner_equiv_of_rescaling`). This is the discrepancy that Cruttwell et al. point
out in their Section 6. -/
theorem fstToPara_not_faithful :
    ∃ f g : (⟨line⟩ : EuclidPara) ⟶ ⟨line⟩, f ≠ g ∧ fstToPara.map f = fstToPara.map g := by
  refine ⟨EuclidPara.ofParaMap ParaMap.identityParam, EuclidPara.ofParaMap ParaMap.halvedParam,
    fun h ↦ ?_, Para.ofHom_eq identityParam_equiv_halvedParam⟩
  have hEquiv : ParaMap.identityParam.Equiv ParaMap.halvedParam := Quotient.exact h
  exact ParaMap.not_learner_equiv_of_rescaling (ε := 1) one_ne_zero
    (ParaMap.learner_equiv ErrorFn.quadratic 1 hEquiv)

end LeanInterp.Bridges
