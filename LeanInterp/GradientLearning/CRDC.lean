import LeanInterp.GradientLearning.Lens
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Cartesian reverse differential categories
(Cruttwell, Gavranović, Ghani, Wilson and Zanasi, Section 2.4 and Appendix A)

A **reverse derivative** assigns to each map `f : A → B` a map `R[f] : A × B → A`. Given a point
`a` and a change `b` of the output, `R[f]` returns the change of the input that produces it. In
smooth maps, `R[f](a, b)` is the transpose of the Jacobian at `a`, applied to `b`: the
backpropagated gradient.

We write composition in the usual order `f ≫ g` (first `f`). The paper writes it as `f g`.

* `CartesianLeftAdditive C`: hom-sets are commutative monoids, composition on the left
  distributes, and the projections are additive (Definitions A.2 to A.4).
* `ReverseDerivativeCore`: the two axioms the functor `R` needs: `R[1] = π₁` (part of RD.3) and
  the reverse chain rule RD.5.
* `ReverseDerivative`: the axioms RD.1 to RD.5 (Definition A.5).
* `ReverseDerivativeCore.functor`: **Proposition 2.7**, the functor `R : C ⥤ Lens C` sending
  `A` to `(A, A)` and `f` to `(f, R[f])`.

The axioms RD.6 (linearity of `R[f]` in the vector variable, stated through `R[R[R[f]]]`) and
RD.7 (symmetry of mixed partial derivatives) are not formalized. The paper says it never uses
them (Section 7), and neither does any statement here.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.GradientLearning

universe v u

/-- **Cartesian left additive category** (Definitions A.2 to A.4). Every hom-set is a commutative
monoid. Precomposition preserves sums. The projections are additive: `(x + y) ; π = x ; π + y ; π`.
-/
class CartesianLeftAdditive (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  /-- The commutative monoid structure on each hom-set. -/
  homAddCommMonoid : ∀ X Y : C, AddCommMonoid (X ⟶ Y)
  /-- `f ; (g + h) = f ; g + f ; h`. -/
  comp_add : ∀ {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z), f ≫ (g + h) = f ≫ g + f ≫ h
  /-- `f ; 0 = 0`. -/
  comp_zero : ∀ {X Y Z : C} (f : X ⟶ Y), f ≫ (0 : Y ⟶ Z) = 0
  /-- The first projection is additive. -/
  add_comp_fst : ∀ {T X Y : C} (x y : T ⟶ X ⊗ Y), (x + y) ≫ fst X Y = x ≫ fst X Y + y ≫ fst X Y
  /-- The second projection is additive. -/
  add_comp_snd : ∀ {T X Y : C} (x y : T ⟶ X ⊗ Y), (x + y) ≫ snd X Y = x ≫ snd X Y + y ≫ snd X Y

attribute [instance_reducible, instance] CartesianLeftAdditive.homAddCommMonoid

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- **The data of a reverse derivative with the two axioms the functor uses** (Proposition 2.7).
`reverse f = R[f] : A × B → A`. The identity axiom is the first part of RD.3. The chain rule is
RD.5. -/
structure ReverseDerivativeCore where
  /-- The reverse derivative `R[f] : A × B → A` of `f : A → B`. -/
  reverse : ∀ {A B : C}, (A ⟶ B) → (A ⊗ B ⟶ A)
  /-- RD.3, first part: `R[1] = π₁`. -/
  reverse_id : ∀ A : C, reverse (𝟙 A) = snd A A
  /-- **RD.5, the reverse chain rule**:
  `R[f ; g] = ⟨π₀, ⟨π₀ ; f, π₁⟩ ; R[g]⟩ ; R[f]`. -/
  reverse_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    reverse (f ≫ g) = lift (fst A D) (lift (fst A D ≫ f) (snd A D) ≫ reverse g) ≫ reverse f

namespace ReverseDerivativeCore

variable {C}

/-- **Proposition 2.7**: a reverse derivative gives a functor `R : C → Lens C`. It sends `A` to
`(A, A)` and `f` to the lens `(f, R[f])`. It preserves identities by RD.3 and composition by
RD.5. -/
def functor (D : ReverseDerivativeCore C) : C ⥤ Lens C where
  obj A := ⟨A, A⟩
  map f := ⟨f, D.reverse f⟩
  map_id A := by
    refine Lens.hom_ext rfl ?_
    exact D.reverse_id A
  map_comp f g := by
    refine Lens.hom_ext rfl ?_
    exact D.reverse_comp f g

/-- The forward part of the lens `R(f)` is `f`. -/
@[simp] theorem functor_map_get (D : ReverseDerivativeCore C) {A B : C} (f : A ⟶ B) :
    (D.functor.map f).get = f := rfl

/-- The backward part of the lens `R(f)` is `R[f]`. -/
@[simp] theorem functor_map_put (D : ReverseDerivativeCore C) {A B : C} (f : A ⟶ B) :
    (D.functor.map f).put = D.reverse f := rfl

end ReverseDerivativeCore

/-- **Cartesian reverse differential category** (Definition A.5), the axioms RD.1 to RD.5.
The injections `ι₀ = ⟨1, 0⟩` and `ι₁ = ⟨0, 1⟩` of a product are written out in RD.3. -/
structure ReverseDerivative [CartesianLeftAdditive C] extends ReverseDerivativeCore C where
  /-- RD.1, part one: `R[f + g] = R[f] + R[g]`. -/
  reverse_add : ∀ {A B : C} (f g : A ⟶ B), reverse (f + g) = reverse f + reverse g
  /-- RD.1, part two: `R[0] = 0`. -/
  reverse_zero : ∀ {A B : C}, reverse (0 : A ⟶ B) = 0
  /-- RD.2, part one: `R[f]` is additive in its vector variable. -/
  reverse_add_vector : ∀ {A B T : C} (f : A ⟶ B) (a : T ⟶ A) (b c : T ⟶ B),
    lift a (b + c) ≫ reverse f = lift a b ≫ reverse f + lift a c ≫ reverse f
  /-- RD.2, part two: `⟨a, 0⟩ ; R[f] = 0`. -/
  reverse_zero_vector : ∀ {A B T : C} (f : A ⟶ B) (a : T ⟶ A),
    lift a 0 ≫ reverse f = 0
  /-- RD.3, second part: `R[π₀] = π₁ ; ι₀`. -/
  reverse_fst : ∀ A B : C, reverse (fst A B) = snd (A ⊗ B) A ≫ lift (𝟙 A) 0
  /-- RD.3, third part: `R[π₁] = π₁ ; ι₁`. -/
  reverse_snd : ∀ A B : C, reverse (snd A B) = snd (A ⊗ B) B ≫ lift 0 (𝟙 B)
  /-- RD.4, part one, for a pairing `⟨f, g⟩`:
  `R[⟨f, g⟩] = (1 × π₀) ; R[f] + (1 × π₁) ; R[g]`. -/
  reverse_lift : ∀ {A B E : C} (f : A ⟶ B) (g : A ⟶ E),
    reverse (lift f g) = (𝟙 A ⊗ₘ fst B E) ≫ reverse f + (𝟙 A ⊗ₘ snd B E) ≫ reverse g
  /-- RD.4, part two: `R[!_A] = 0`. -/
  reverse_toUnit : ∀ A : C, reverse (toUnit A) = 0

end LeanInterp.GradientLearning
