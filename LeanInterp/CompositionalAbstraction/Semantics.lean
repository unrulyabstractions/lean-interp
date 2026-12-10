import Mathlib

/-!
# Semantics categories (Lorenz and Tull, Section 2)

A model gives meaning to abstract boxes and wires by sending them into a **semantics category**
`C`. This file sets up the categories that the rest of the formalization uses.

**Plain intuition.** A category has objects (think: sets of values) and morphisms between them
(think: processes from one set of values to another), which compose in sequence. A **monoidal**
category also puts processes side by side: `f ⊗ g` runs `f` and `g` in parallel on a pair of
inputs. It is **symmetric** when we may also swap two wires.

A **copy-discard category** (cd-category, Section 6.2 of the paper) has, on every object, a
process that copies a value (`Δ[X] : X ⟶ X ⊗ X`) and one that throws it away
(`ε[X] : X ⟶ 𝟙_`). A **Markov category** (Definition 2) is a cd-category in which throwing away
the output of any process is the same as throwing away its input: processes never fail and never
lose probability. A morphism is **deterministic** (Equation (2)) when copying its output is the
same as running it twice on a copied input. Deterministic processes are functions; the others are
random.

## What we reuse from Mathlib

Mathlib already defines all of these notions, and we use them unchanged.

* `CategoryTheory.SymmetricCategory`: symmetric monoidal categories (Section 2).
* `CategoryTheory.CopyDiscardCategory`: cd-categories (Section 6.2, footnote 36).
* `CategoryTheory.MarkovCategory`: Markov categories (Definition 2).
* `CategoryTheory.Deterministic`: deterministic morphisms (Equation (2)).
* `Stoch`: measurable spaces and Markov kernels, a Markov category. Its full subcategory on
  finite sets is the paper's `FStoch` (Example 3).

## What this file adds

* `CopyDiscardCategory (Type u)` and `MarkovCategory (Type u)`: functions between types form a
  Markov category, with copying `x ↦ (x, x)` and discarding `x ↦ ()`. Every function is
  deterministic. This is the semantics of the deterministic causal models of Section 5.
* `SharpState`: a deterministic state `𝟙_ ⟶ X` (Equation (3)). In `Type` these are the elements of
  `X` (`sharpStateEquiv`).
* `types_epi_iff`: in `Type`, an epimorphism is a surjective function.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory ComonObj

universe v u

/-! ## Functions form a Markov category -/

/-- Functions between types form a **copy-discard category**: copying is `x ↦ (x, x)` and
discarding is `x ↦ ()`. We take the structure that Mathlib builds for every cartesian monoidal
category. -/
instance typesCopyDiscard : CopyDiscardCategory (Type u) :=
  CartesianCopyDiscard.ofCartesianMonoidalCategory

/-- Functions between types form a **Markov category** (Definition 2): discarding the output of a
function is the same as discarding its input, since both give the unique map to the one-point
type. -/
instance typesMarkov : MarkovCategory (Type u) where
  discard_natural _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- Copying in `Type` sends `x` to the pair `(x, x)`. -/
@[simp] theorem types_copy_apply {X : Type u} (x : X) : (Δ[X] : X ⟶ X ⊗ X) x = (x, x) := rfl

/-- Every function is **deterministic** (Equation (2)): copying its output is the same as copying
its input and applying it twice. -/
instance types_deterministic {X Y : Type u} (f : X ⟶ Y) : Deterministic f :=
  CartesianCopyDiscard.instDeterministic f

/-- In `Type`, a morphism is an **epimorphism** exactly when it is a surjective function. The
paper uses epimorphisms as the categorical version of surjective maps (Section 4). -/
theorem types_epi_iff {X Y : Type u} (f : X ⟶ Y) : Epi f ↔ Function.Surjective f :=
  epi_iff_surjective f

/-! ## Sharp states -/

section Sharp

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- A **sharp state** of `X` (Equation (3)): a deterministic morphism `𝟙_ C ⟶ X`. In `FStoch` it is
a point distribution, and in `Type` it is an element of `X`. Concrete interventions such as
`Do(X = x)` use sharp states. -/
structure SharpState (X : C) where
  /-- The underlying state. -/
  state : 𝟙_ C ⟶ X
  /-- The state is deterministic: copying it gives two copies of the same value. -/
  deterministic : Deterministic state

/-- Applying a deterministic morphism to a sharp state gives a sharp state: `f ∘ s`. -/
def SharpState.push {X Y : C} (s : SharpState X) (f : X ⟶ Y) [Deterministic f] : SharpState Y :=
  ⟨s.state ≫ f, by have := s.deterministic; infer_instance⟩

/-- The state of a pushed sharp state is the composite. -/
@[simp] theorem SharpState.push_state {X Y : C} (s : SharpState X) (f : X ⟶ Y)
    [Deterministic f] : (s.push f).state = s.state ≫ f := rfl

end Sharp

/-- In `Type`, sharp states of `X` are exactly the elements of `X`: a state is a function from the
one-point type, and every function is deterministic. -/
def sharpStateEquiv (X : Type u) : SharpState X ≃ X where
  toFun s := s.state PUnit.unit
  invFun x := ⟨TypeCat.ofHom fun _ ↦ x, inferInstance⟩
  left_inv s := by
    cases s with
    | mk state det =>
      congr
  right_inv _ := rfl

end CompositionalAbstraction
