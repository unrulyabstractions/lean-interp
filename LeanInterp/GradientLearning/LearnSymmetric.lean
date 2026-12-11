import LeanInterp.GradientLearning.LearnMonoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetry of `Learn` (Fong, Spivak and Tuyéras, Proposition II.4 and Section II d)

The braiding `A × B → B × A` is the learner of the swap of a product (`Learner.ofEquiv`), whose
request is the swap again. Each coherence law holds up to a bijection of parameter spaces.
This makes `Learn` a symmetric monoidal category, as Proposition II.4 states.
-/

universe u

open CategoryTheory MonoidalCategory

namespace LeanInterp.GradientLearning

namespace Learn

/-- **The braiding of `Learn`** (Section II d): the learner of the swap `A × B ≃ B × A`. -/
def braidingIso (A B : Learn.{u}) : A ⊗ B ≅ B ⊗ A :=
  isoOfEquiv (_root_.Equiv.prodComm A.carrier B.carrier)

/-- **`Learn` is a braided category.** -/
instance instBraidedCategory : BraidedCategory Learn.{u} where
  braiding := braidingIso
  braiding_naturality_right X Y Z f := by
    induction f using Quotient.ind with | _ L =>
    exact ofLearner_eq_of_equiv
      (((_root_.Equiv.prodPUnit _).trans (_root_.Equiv.punitProd _)).trans
        ((_root_.Equiv.punitProd _).trans (_root_.Equiv.prodPUnit _)).symm)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  braiding_naturality_left f Z := by
    induction f using Quotient.ind with | _ L =>
    exact ofLearner_eq_of_equiv
      (((_root_.Equiv.prodPUnit _).trans (_root_.Equiv.prodPUnit _)).trans
        ((_root_.Equiv.punitProd _).trans (_root_.Equiv.punitProd _)).symm)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  hexagon_forward X Y Z :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  hexagon_reverse X Y Z :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- **`Learn` is a symmetric monoidal category** (Proposition II.4 of Fong, Spivak and
Tuyéras). -/
instance instSymmetricCategory : SymmetricCategory Learn.{u} where
  symmetry _ _ :=
    ofLearner_eq_of_equiv (_root_.Equiv.ofUnique _ _)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

end Learn

end LeanInterp.GradientLearning
