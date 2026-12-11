import LeanInterp.GradientLearning.LearnCategory
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal structure of `Learn` (Fong, Spivak and Tuyéras, Proposition II.4)

The monoidal product of two sets is their cartesian product, and the monoidal product of two
learners runs them side by side (`Learner.tensor`). The unit is a one-point set. The associator
and the unitors are the learners of the usual bijections of sets (`Learn.isoOfEquiv`).

Every coherence law holds up to a bijection of parameter spaces. For each law we give that
bijection. The instance `Learn.instMonoidalCategory` is Mathlib's `MonoidalCategory`.
-/

universe u

open CategoryTheory MonoidalCategory

namespace LeanInterp.GradientLearning

namespace Learn

/-- A product of one-point sets is a one-point set. -/
instance uniqueProd {α β : Type u} [Unique α] [Unique β] : Unique (α × β) where
  default := (default, default)
  uniq _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The parallel product of morphisms, well defined by `Learner.tensor_congr`. -/
def tensorMap {A B C D : Learn.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    Learn.mk (A.carrier × C.carrier) ⟶ Learn.mk (B.carrier × D.carrier) :=
  Quotient.map₂ Learner.tensor (fun _ _ hL _ _ hM ↦ Learner.tensor_congr hL hM) f g

/-- **`Learn` is a monoidal category** (Proposition II.4). Objects multiply as sets, morphisms
as parallel learners, and the unit is a point. -/
instance instMonoidalCategory : MonoidalCategory Learn.{u} where
  tensorObj A B := Learn.mk (A.carrier × B.carrier)
  tensorUnit := Learn.mk PUnit
  tensorHom f g := tensorMap f g
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator X Y Z := isoOfEquiv (_root_.Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := isoOfEquiv (_root_.Equiv.punitProd X.carrier)
  rightUnitor X := isoOfEquiv (_root_.Equiv.prodPUnit X.carrier)
  tensorHom_def f g := by
    induction f using Quotient.ind with | _ L =>
    induction g using Quotient.ind with | _ M =>
    exact ofLearner_eq_of_equiv
      ((_root_.Equiv.prodPUnit _).symm.prodCongr (_root_.Equiv.punitProd _).symm)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  id_tensorHom_id X Y :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    induction f₁ using Quotient.ind with | _ L₁ =>
    induction f₂ using Quotient.ind with | _ L₂ =>
    induction g₁ using Quotient.ind with | _ M₁ =>
    induction g₂ using Quotient.ind with | _ M₂ =>
    exact ofLearner_eq_of_equiv (_root_.Equiv.prodProdProdComm _ _ _ _).symm
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  whiskerLeft_id X Y :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  id_whiskerRight X Y :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  associator_naturality f₁ f₂ f₃ := by
    induction f₁ using Quotient.ind with | _ L₁ =>
    induction f₂ using Quotient.ind with | _ L₂ =>
    induction f₃ using Quotient.ind with | _ L₃ =>
    exact ofLearner_eq_of_equiv
      ((_root_.Equiv.prodPUnit _).trans
        ((_root_.Equiv.prodAssoc _ _ _).trans (_root_.Equiv.punitProd _).symm))
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  leftUnitor_naturality f := by
    induction f using Quotient.ind with | _ L =>
    exact ofLearner_eq_of_equiv (_root_.Equiv.prodPUnit _)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rightUnitor_naturality f := by
    induction f using Quotient.ind with | _ L =>
    exact ofLearner_eq_of_equiv
      ((_root_.Equiv.prodPUnit _).trans
        ((_root_.Equiv.prodPUnit _).trans (_root_.Equiv.punitProd _).symm))
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  pentagon W X Y Z :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  triangle X Y :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

end Learn

end LeanInterp.GradientLearning
