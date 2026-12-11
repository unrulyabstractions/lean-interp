import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Posetal objects and class K morphisms

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Section 2.2 (Definitions 3, 6, 7 and Lemma 2).

A Lyapunov function compares numbers: "the energy did not go up". To say this in a category we
need a place where comparison makes sense. A **posetal object** `R` is an object such that every
set of morphisms `X ⟶ R` carries a partial order, and precomposition respects that order.
When `R = ℝ≥0` in the category of sets, the order is the pointwise order of functions.

A **class K morphism** `α : R ⟶ R` is the categorical form of a class `K∞` function. It
preserves the order, has an order-preserving inverse, and fixes the distinguished point `0`.
It lets us say "the trajectory stays within `α(initial distance)`".

Convention. Paper I writes a comparison as a 2-cell `g₁ ⇒ g₂` and reads `g₁ ⇒ g₂` as the number
inequality `g₁ ≥ g₂`. We write every comparison as the number inequality in the direction `≤`
of the partial order on `X ⟶ R`, so "positive" means `0 ≤ d`.

Main declarations:

* `PosetalObject`: Definition 3.
* `ClassK`: Definition 7, with `ClassK.symm` (Lemma 2), `ClassK.id` and `ClassK.comp`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- **Posetal object** (Paper I, Definition 3). Every hom-set `X ⟶ R` carries a partial order,
and precomposition with any `f : X ⟶ Y` is order preserving: if `g₁ ≤ g₂` then
`f ≫ g₁ ≤ f ≫ g₂`. In the category of sets with `R = ℝ≥0` this is the pointwise order. -/
class PosetalObject (R : C) where
  /-- The partial order on the morphisms `X ⟶ R`. -/
  homOrder : ∀ X : C, PartialOrder (X ⟶ R)
  /-- Whiskering on the left: precomposition preserves the order. -/
  precomp_mono : ∀ {X Y : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ R}, g₁ ≤ g₂ → f ≫ g₁ ≤ f ≫ g₂

/-- The hom-order of a posetal object, as an instance. -/
instance (R : C) [PosetalObject R] (X : C) : PartialOrder (X ⟶ R) := PosetalObject.homOrder X

/-- **Class K morphism** (Paper I, Definition 7). A morphism `toHom : R ⟶ R` with an inverse
`invHom`. Both preserve the order of `X ⟶ R` by postcomposition, and `toHom` fixes the
distinguished point `zero : 𝟙_ C ⟶ R`. Paper I does not ask for continuity (Remark 5). -/
structure ClassK (R : C) [PosetalObject R] (zero : 𝟙_ C ⟶ R) where
  /-- The morphism `α`. -/
  toHom : R ⟶ R
  /-- Its inverse `α⁻¹`. -/
  invHom : R ⟶ R
  /-- `α` followed by `α⁻¹` is the identity. -/
  toHom_invHom : toHom ≫ invHom = 𝟙 R
  /-- `α⁻¹` followed by `α` is the identity. -/
  invHom_toHom : invHom ≫ toHom = 𝟙 R
  /-- `α` is order preserving: `f ≤ g` implies `α ∘ f ≤ α ∘ g`. -/
  mono : ∀ {X : C} {f g : X ⟶ R}, f ≤ g → f ≫ toHom ≤ g ≫ toHom
  /-- `α⁻¹` is order preserving. -/
  inv_mono : ∀ {X : C} {f g : X ⟶ R}, f ≤ g → f ≫ invHom ≤ g ≫ invHom
  /-- `α` fixes the distinguished point. -/
  zero_toHom : zero ≫ toHom = zero

namespace ClassK

variable {R : C} [PosetalObject R] {zero : 𝟙_ C ⟶ R}

/-- The inverse of a class K morphism fixes `0` (used in Lemma 2). -/
theorem zero_invHom (α : ClassK R zero) : zero ≫ α.invHom = zero := by
  have h := congrArg (· ≫ α.invHom) α.zero_toHom
  simpa [Category.assoc, α.toHom_invHom] using h.symm

/-- **Lemma 2.** The inverse of a class K morphism is class K. -/
def symm (α : ClassK R zero) : ClassK R zero where
  toHom := α.invHom
  invHom := α.toHom
  toHom_invHom := α.invHom_toHom
  invHom_toHom := α.toHom_invHom
  mono := α.inv_mono
  inv_mono := α.mono
  zero_toHom := α.zero_invHom

/-- The identity is class K. -/
def id (R : C) [PosetalObject R] (zero : 𝟙_ C ⟶ R) : ClassK R zero where
  toHom := 𝟙 R
  invHom := 𝟙 R
  toHom_invHom := Category.id_comp _
  invHom_toHom := Category.id_comp _
  mono := by simp
  inv_mono := by simp
  zero_toHom := Category.comp_id _

/-- Class K morphisms compose. `α.comp β` first applies `α`, then `β`. -/
def comp (α β : ClassK R zero) : ClassK R zero where
  toHom := α.toHom ≫ β.toHom
  invHom := β.invHom ≫ α.invHom
  toHom_invHom := by
    rw [Category.assoc, ← Category.assoc β.toHom, β.toHom_invHom, Category.id_comp,
      α.toHom_invHom]
  invHom_toHom := by
    rw [Category.assoc, ← Category.assoc α.invHom, α.invHom_toHom, Category.id_comp,
      β.invHom_toHom]
  mono := fun h => by
    simpa only [← Category.assoc] using β.mono (α.mono h)
  inv_mono := fun h => by
    simpa only [← Category.assoc] using α.inv_mono (β.inv_mono h)
  zero_toHom := by rw [← Category.assoc, α.zero_toHom, β.zero_toHom]

end ClassK

end LeanInterp.CategoricalLyapunov
