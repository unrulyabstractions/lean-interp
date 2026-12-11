import LeanInterp.GradientLearning.Lens
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal structure of lenses (Cruttwell et al., Section 2.2)

`Lens C` is a monoidal category with `(A, A') ⊗ (B, B') = (A × B, A' × B')`. The product of two
lenses runs them side by side, forward and backward. The paper notes that `Lens C` is not
cartesian in general (the terminal object of `C` is not terminal in `Lens C`).

* `Lens.tensorHom`: the product of two lenses.
* `Lens.instMonoidalCategory`: the monoidal structure. The associator and unitors are lenses
  `isoOfIsos` of the associator and unitors of `C`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.GradientLearning

universe v u

namespace Lens

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- **Product of two lenses** (Section 2.2): forward parts side by side, backward parts side by
side. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : Lens C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.fwd ⊗ X₂.fwd, X₁.bwd ⊗ X₂.bwd⟩ : Lens C) ⟶ ⟨Y₁.fwd ⊗ Y₂.fwd, Y₁.bwd ⊗ Y₂.bwd⟩ where
  get := f.get ⊗ₘ g.get
  put := lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ f.put)
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ g.put)

/-- **`Lens C` is a monoidal category** (Section 2.2). -/
instance instMonoidalCategory : MonoidalCategory (Lens C) where
  tensorObj X Y := ⟨X.fwd ⊗ Y.fwd, X.bwd ⊗ Y.bwd⟩
  tensorUnit := ⟨𝟙_ C, 𝟙_ C⟩
  tensorHom f g := tensorHom f g
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  associator X Y Z := isoOfIsos (α_ _ _ _) (α_ _ _ _)
  leftUnitor X := isoOfIsos (λ_ _) (λ_ _)
  rightUnitor X := isoOfIsos (ρ_ _) (ρ_ _)
  tensorHom_def f g := by
    refine hom_ext ?_ ?_
    · simp [tensorHom, MonoidalCategory.tensorHom_def]
    · ext <;> simp [tensorHom, comp_put, comp_lift]
  id_tensorHom_id X Y := by
    refine hom_ext ?_ ?_
    · simp [tensorHom]
    · ext <;> simp [tensorHom]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    refine hom_ext ?_ ?_
    · simp [tensorHom]
    · ext
      · simp only [tensorHom, comp_put, comp_lift, lift_fst, lift_snd,
          ← Category.assoc]
        refine congrArg (· ≫ f₁.put) ?_
        ext <;> simp
      · simp only [tensorHom, comp_put, comp_lift, lift_fst, lift_snd,
          ← Category.assoc]
        refine congrArg (· ≫ f₂.put) ?_
        ext <;> simp
  whiskerLeft_id X Y := by
    refine hom_ext ?_ ?_
    · simp [tensorHom]
    · ext <;> simp [tensorHom]
  id_whiskerRight X Y := by
    refine hom_ext ?_ ?_
    · simp [tensorHom]
    · ext <;> simp [tensorHom]
  associator_naturality f₁ f₂ f₃ := by
    refine hom_ext ?_ ?_
    · simp [tensorHom, isoOfIsos]
    · ext <;> simp [tensorHom, isoOfIsos, comp_put, comp_lift]
  leftUnitor_naturality f := by
    refine hom_ext ?_ ?_
    · simp [tensorHom, isoOfIsos]
    · ext; simp [tensorHom, isoOfIsos, comp_put, leftUnitor_hom]
  rightUnitor_naturality f := by
    refine hom_ext ?_ ?_
    · simp [tensorHom, isoOfIsos]
    · ext; simp [tensorHom, isoOfIsos, comp_put, rightUnitor_hom]
  pentagon W X Y Z := by
    refine hom_ext ?_ ?_
    · simp [tensorHom, isoOfIsos]
    · ext <;> simp [tensorHom, isoOfIsos, comp_put, comp_lift]
  triangle X Y := by
    refine hom_ext ?_ ?_
    · simp [tensorHom, isoOfIsos]
    · ext <;> simp [tensorHom, isoOfIsos, comp_put, comp_lift]

end Lens

end LeanInterp.GradientLearning
