import LeanInterp.GradientLearning.Learner

/-!
# The category `Learn` (Fong, Spivak and Tuyéras, Proposition II.4)

The objects of `Learn` are sets. A morphism `A → B` is an equivalence class of learners
(`Learner.Equiv`). Composition is the series composite of learners. We prove the category laws
by exhibiting, for each law, the bijection of parameter spaces that the equivalence asks for.

* `Learn`: the objects, a wrapper around a type.
* `Learn.Hom`: equivalence classes of learners, a quotient of `Learner`.
* `Learn.instCategory`: the category structure.
* `Learn.homOfEquiv`: the morphism of a bijection, with `homOfEquiv_trans` and `homOfEquiv_refl`.
* `Learn.isoOfEquiv`: a bijection of sets is an isomorphism of `Learn`.
-/

universe u

open CategoryTheory

namespace LeanInterp.GradientLearning

/-- **The objects of `Learn`**: sets. We wrap `Type u` so that this category does not clash
with the usual category structure on `Type u`. -/
structure Learn : Type (u + 1) where
  /-- Build an object from a set. -/
  mk ::
  /-- The underlying set. -/
  carrier : Type u

namespace Learn

/-- **Morphisms of `Learn`** (Proposition II.4): learners up to equivalence. -/
abbrev Hom (A B : Learn.{u}) : Type (u + 1) := Quotient (Learner.setoid A.carrier B.carrier)

/-- The morphism of `Learn` represented by a learner. -/
def ofLearner {A B : Learn.{u}} (L : Learner A.carrier B.carrier) : Hom A B :=
  Quotient.mk _ L

/-- Equivalent learners give the same morphism of `Learn`. -/
theorem ofLearner_eq_ofLearner {A B : Learn.{u}} {L M : Learner A.carrier B.carrier}
    (h : L.Equiv M) : ofLearner L = ofLearner M := Quotient.sound h

/-- Two learners that differ by a bijection of parameter spaces give the same morphism. -/
theorem ofLearner_eq_of_equiv {A B : Learn.{u}} {L M : Learner A.carrier B.carrier}
    (f : L.Param ≃ M.Param) (hI : ∀ p a, M.implement (f p) a = L.implement p a)
    (hU : ∀ p a b, M.update (f p) a b = f (L.update p a b))
    (hr : ∀ p a b, M.request (f p) a b = L.request p a b) : ofLearner L = ofLearner M :=
  ofLearner_eq_ofLearner ⟨f, hI, hU, hr⟩

/-- Induction on a morphism of `Learn`: it is the class of a learner. -/
theorem ind {A B : Learn.{u}} {motive : Hom A B → Prop} (h : ∀ L, motive (ofLearner L))
    (f : Hom A B) : motive f := Quotient.ind h f

/-- Series composition of morphisms, well defined by `Learner.comp_congr`. -/
def comp {A B C : Learn.{u}} (f : Hom A B) (g : Hom B C) : Hom A C :=
  Quotient.map₂ Learner.comp (fun _ _ hL _ _ hM ↦ Learner.comp_congr hL hM) f g

/-- Composition of morphisms of `Learn` is the class of the composite learner. -/
theorem comp_ofLearner {A B C : Learn.{u}} (L : Learner A.carrier B.carrier)
    (M : Learner B.carrier C.carrier) :
    comp (ofLearner L) (ofLearner M) = ofLearner (L.comp M) := rfl

/-- **`Learn` is a category** (Proposition II.4). The unit and associativity laws hold up to the
bijections `PUnit × P ≃ P`, `P × PUnit ≃ P` and `(P × Q) × R ≃ P × (Q × R)`. -/
instance instCategory : Category.{u + 1, u + 1} Learn.{u} where
  Hom := Hom
  id A := ofLearner (Learner.id A.carrier)
  comp f g := comp f g
  id_comp f := by
    induction f using Quotient.ind with | _ L =>
    exact ofLearner_eq_of_equiv (_root_.Equiv.punitProd _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  comp_id f := by
    induction f using Quotient.ind with | _ L =>
    exact ofLearner_eq_of_equiv (_root_.Equiv.prodPUnit _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  assoc f g h := by
    induction f using Quotient.ind with | _ L =>
    induction g using Quotient.ind with | _ M =>
    induction h using Quotient.ind with | _ N =>
    exact ofLearner_eq_of_equiv (_root_.Equiv.prodAssoc _ _ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)

/-- The morphism of `Learn` given by a bijection of sets. -/
def homOfEquiv {A B : Learn.{u}} (e : A.carrier ≃ B.carrier) : A ⟶ B :=
  ofLearner (Learner.ofEquiv e)

/-- The morphism of the identity bijection is the identity. -/
theorem homOfEquiv_refl (A : Learn.{u}) :
    homOfEquiv (_root_.Equiv.refl A.carrier) = 𝟙 A := rfl

/-- The morphism of a composite of bijections is the composite of the morphisms. -/
theorem homOfEquiv_trans {A B C : Learn.{u}} (e : A.carrier ≃ B.carrier)
    (e' : B.carrier ≃ C.carrier) : homOfEquiv (e.trans e') = homOfEquiv e ≫ homOfEquiv e' :=
  ofLearner_eq_of_equiv (_root_.Equiv.punitProd PUnit).symm (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)

/-- **A bijection of sets is an isomorphism of `Learn`.** -/
def isoOfEquiv {A B : Learn.{u}} (e : A.carrier ≃ B.carrier) : A ≅ B where
  hom := homOfEquiv e
  inv := homOfEquiv e.symm
  hom_inv_id := by
    rw [← homOfEquiv_trans, Equiv.self_trans_symm, homOfEquiv_refl]
  inv_hom_id := by
    rw [← homOfEquiv_trans, Equiv.symm_trans_self, homOfEquiv_refl]

end Learn

end LeanInterp.GradientLearning
