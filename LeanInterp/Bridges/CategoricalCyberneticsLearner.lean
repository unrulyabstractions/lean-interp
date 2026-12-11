import LeanInterp.CategoricalCybernetics.ParaLens
import LeanInterp.CategoricalCybernetics.ParaLaws
import LeanInterp.GradientLearning.ParaLens

/-!
# Bridge: parametrised lenses, and gradient descent as reparametrisation

Capucci et al. build open learners in `Para(Lens)` (Section 4.1, Construction 11). Cruttwell et
al. build the same objects by hand: `Para(R)` (equation 8) and the gradient update lens `G`
(Definition 3.11), composed in `GradientLearning.ParaLens`.

* `paraLensToHom`: a parametrised lens of sets is a cell of `Para` for the self-action of
  `Lens (Type u)`, the construction of Capucci et al. applied to Cruttwell's category of lenses.
* `paraLensToHom_comp`, `paraLensToHom_id`, `paraLensToHom_reparam`: composition, identities and
  reparametrisation agree with the general construction (all `rfl`).
* `rdParaLens`: the reverse derivative `R[f]` of a smooth parametrised map, as a parametrised lens
  of sets.
* `learner_eq_reparam_paraR`: Cruttwell's learner `(G ⊗ 1) ; R(f)` is the reparametrisation of
  `rdParaLens f` along gradient descent with rate `-1` (Construction 11 with `α = -1`; their `G`
  adds the change, where `gd_α` subtracts `α` times it).

**Open.** The learner of Fong, Spivak and Tuyéras (`GradientLearning.ParaMap.learner`) equals this
composite followed by a translation of the error function. We do not prove it; see
the statement in `CategoricalCyberneticsFSTLearner.lean` (per cell only).
-/

namespace LeanInterp.Bridges

open CategoryTheory MonoidalCategory CategoricalCybernetics

universe u

/-- **A parametrised lens of sets as a cell of `Para(Lens(Type))`.** -/
def paraLensToHom {P Q X X' Y Y' : Type u} (φ : ParaLens P Q X X' Y Y') :
    ParaHom (GradientLearning.Lens (Type u)) (⟨X, X'⟩ : GradientLearning.Lens (Type u)) ⟨Y, Y'⟩ :=
  ⟨⟨P, Q⟩, ⟨TypeCat.ofHom fun x : P × X ↦ φ.get x.1 x.2,
    TypeCat.ofHom fun z : (P × X) × Y' ↦ φ.put z.1.1 z.1.2 z.2⟩⟩

/-- **Composition agrees**: the explicit composite of parametrised lenses is the 1-composition
of `Para` for the lenses of Cruttwell et al. -/
theorem paraLensToHom_comp {P Q P' Q' X X' Y Y' Z Z' : Type u} (φ : ParaLens P Q X X' Y Y')
    (ψ : ParaLens P' Q' Y Y' Z Z') :
    paraLensToHom (φ.comp ψ) = (paraLensToHom φ).comp (paraLensToHom ψ) := rfl

/-- **Identities agree.** -/
theorem paraLensToHom_id (X X' : Type u) :
    paraLensToHom (ParaLens.id : ParaLens PUnit PUnit X X' X X') =
      ParaHom.id (M := GradientLearning.Lens (Type u)) (⟨X, X'⟩ : GradientLearning.Lens (Type u)) :=
  rfl

/-- **A lens of sets as a lens of `Lens (Type u)`** (the map of parameter ports). -/
def lensToHom {X X' Y Y' : Type u} (ℓ : Lens X X' Y Y') :
    (⟨X, X'⟩ : GradientLearning.Lens (Type u)) ⟶ ⟨Y, Y'⟩ where
  get := TypeCat.ofHom ℓ.get
  put := TypeCat.ofHom fun p : X × Y' ↦ ℓ.put p.1 p.2

/-- **Reparametrisation agrees.** -/
theorem paraLensToHom_reparam {P Q R R' X X' Y Y' : Type u} (φ : ParaLens P Q X X' Y Y')
    (r : Lens R R' P Q) :
    paraLensToHom (φ.reparam r) = (paraLensToHom φ).reparam (lensToHom r) := rfl

/-- **Lens composition agrees.** -/
theorem lensToHom_comp {X X' Y Y' Z Z' : Type u} (ℓ : Lens X X' Y Y') (m : Lens Y Y' Z Z') :
    lensToHom (ℓ.comp m) = lensToHom ℓ ≫ lensToHom m := rfl

/-- **Identities agree.** -/
theorem lensToHom_id (X X' : Type u) :
    lensToHom (Lens.id : Lens X X' X X') = 𝟙 (⟨X, X'⟩ : GradientLearning.Lens (Type u)) := rfl

open GradientLearning SmoothCat

/-- **The reverse derivative of a smooth parametrised map as a parametrised lens of sets.** The
forward map is `f`. The backward map is `R[f]`: from the change `w` of the output it returns the
change of the parameter and the change of the input. -/
noncomputable def rdParaLens {P A B : Euclid} (f : (P ⊗ A : Euclid) ⟶ B) :
    ParaLens P.carrier P.carrier A.carrier A.carrier B.carrier B.carrier :=
  ⟨fun p a ↦ f.toFun (WithLp.toLp 2 (p, a)),
    fun p a w ↦ ((reverse f).toFun (WithLp.toLp 2 (WithLp.toLp 2 (p, a), w))).ofLp⟩

/-- **The learner of Cruttwell et al. is a reparametrised cell of `Para(Lens)`** (Construction 11
and Section 3). The put map of `(G ⊗ 1) ; R(f)`, the reparametrisation of `Para(R)(f)` by the
update lens `G`, is the put map of `rdParaLens f` reparametrised by gradient descent with rate
`-1`. -/
theorem learner_eq_reparam_paraR {P A B : Euclid} (f : (P ⊗ A : Euclid) ⟶ B) (p : P.carrier)
    (a : A.carrier) (w : B.carrier) :
    (((paraR (⟨P, f⟩ : ParaCell Euclid A B)).reparam (updateLens P)).map.put.toFun
        (WithLp.toLp 2 (WithLp.toLp 2 (p, a), w))) =
      WithLp.toLp 2 (((rdParaLens f).learner (-1)).put p a w) := by
  refine (reparam_put f p a w).trans ?_
  simp [ParaLens.learner, ParaLens.reparam, gradientDescent, rdParaLens]

/-- The forward map of the same cell is `f`, as for the learner of the model. -/
theorem learner_get_eq_reparam_paraR {P A B : Euclid} (f : (P ⊗ A : Euclid) ⟶ B) (p : P.carrier)
    (a : A.carrier) :
    ((paraR (⟨P, f⟩ : ParaCell Euclid A B)).reparam (updateLens P)).map.get.toFun
        (WithLp.toLp 2 (p, a)) = ((rdParaLens f).learner (-1)).get p a := rfl

end LeanInterp.Bridges
