import LeanInterp.AppliedCategoryTheory.Pregroup

/-!
# A pregroup is a compact closed category (Definition 2.1 and Section 3.2)

Bradley, *What is applied category theory?*, Definition 2.1 defines a **compact closed
category**: a monoidal category in which every object `c` has a left dual `cˡ` and a right dual
`cʳ`, with units `η` and counits `e` that satisfy the four yanking equations (2). Mathlib calls
this a `RigidCategory`. An `ExactPairing X Y` in Mathlib is a unit `𝟙 ⟶ X ⊗ Y` and a counit
`Y ⊗ X ⟶ 𝟙` that satisfy the two yanking equations.

The names of the two sides are swapped between the paper and Mathlib:

* the paper's `cˡ` (with `ηˡ : 1 → c cˡ` and `eˡ : cˡ c → 1`) is an `ExactPairing c cˡ`, which
  Mathlib calls a *right* dual of `c`;
* the paper's `cʳ` (with `ηʳ : 1 → cʳ c` and `eʳ : c cʳ → 1`) is an `ExactPairing cʳ c`, which
  Mathlib calls a *left* dual of `c`.

Section 3.2 says that a pregroup is a compact closed category. We build this. A partial order
is a thin category: an arrow `p ⟶ q` is a proof of `p ≤ q`. The product of the monoid is the
tensor product, `1` is the unit object, and the four pregroup inequalities are the units and
counits. Every equation between arrows holds because there is at most one arrow between two
objects. In particular the yanking equations hold for free.

Main declarations:

* `Pregroup.monoidalCategory`: the thin monoidal category of a pregroup.
* `Pregroup.exactPairingLeftDual`, `Pregroup.exactPairingRightDual`: the paper's `pˡ` and `pʳ`
  as Mathlib exact pairings.
* `Pregroup.rigidCategory`: a pregroup is a compact closed (rigid) category.
* `Pregroup.yanking_left`, `Pregroup.yanking_right`: two of the yanking equations (2), read off
  Mathlib's `ExactPairing`.
* `Pregroup.symmetricCategoryOfComm`, `Pregroup.intSymmetric`: a commutative pregroup, such as
  the integers, is a symmetric compact closed category. So "a pregroup is not symmetric"
  (Section 3.2) holds only for some pregroups, such as Example 3.4
  (`MonoUnbounded.no_symmetricCategory`).
-/

open CategoryTheory MonoidalCategory

namespace Pregroup

variable {P : Type*} [Pregroup P]

/-- **The thin monoidal category of a pregroup.** Objects are elements, an arrow `p ⟶ q` is a
proof of `p ≤ q`, the tensor product is multiplication and the unit object is `1`. The
associator and unitors are the equalities `(a b) c = a (b c)`, `1 a = a` and `a 1 = a`. The
coherence axioms hold because all parallel arrows are equal. -/
instance monoidalCategory : MonoidalCategory P where
  tensorObj a b := a * b
  whiskerLeft a _ _ f := homOfLE (mul_le_mul_left (leOfHom f) a)
  whiskerRight f c := homOfLE (mul_le_mul_right (leOfHom f) c)
  tensorUnit := 1
  associator a b c := eqToIso (mul_assoc a b c)
  leftUnitor a := eqToIso (one_mul a)
  rightUnitor a := eqToIso (mul_one a)

/-- The tensor product of two objects is their product in the monoid. -/
@[simp] theorem tensorObj_eq (a b : P) : a ⊗ b = a * b := rfl

/-- The unit object is the unit of the monoid. -/
@[simp] theorem tensorUnit_eq : (𝟙_ P) = 1 := rfl

/-- **The paper's left dual as an exact pairing**: the unit `ηˡ : 1 ≤ p pˡ` and the counit
`eˡ : pˡ p ≤ 1`. The yanking equations hold because the category is thin. -/
instance exactPairingLeftDual (p : P) : ExactPairing p (pˡ) where
  coevaluation' := homOfLE (le_mul_leftDual p)
  evaluation' := homOfLE (leftDual_mul_le p)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- **The paper's right dual as an exact pairing**: the unit `ηʳ : 1 ≤ pʳ p` and the counit
`eʳ : p pʳ ≤ 1`. -/
instance exactPairingRightDual (p : P) : ExactPairing (pʳ) p where
  coevaluation' := homOfLE (le_rightDual_mul p)
  evaluation' := homOfLE (mul_rightDual_le p)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- **A pregroup is a compact closed category** (Section 3.2). Every object has duals on both
sides. Mathlib's right dual of `p` is the paper's `pˡ`, and Mathlib's left dual is the paper's
`pʳ`. -/
instance rigidCategory : RigidCategory P where
  rightDual p := ⟨pˡ⟩
  leftDual p := ⟨pʳ⟩

/-- **Yanking equation for `pˡ`** (first equation of (2) with associators and unitors):
`(ηˡ ⊗ id) ; α ; (id ⊗ eˡ)` is the identity of `p`, up to the unitors. -/
theorem yanking_left (p : P) :
    η_ p (pˡ) ▷ p ≫ (α_ _ _ _).hom ≫ p ◁ ε_ p (pˡ) = (λ_ p).hom ≫ (ρ_ p).inv :=
  ExactPairing.evaluation_coevaluation p (pˡ)

/-- **Yanking equation for `pʳ`** (the equation of (2) on `pʳ`):
`(ηʳ ⊗ id) ; α ; (id ⊗ eʳ)` is the identity of `pʳ`, up to the unitors. -/
theorem yanking_right (p : P) :
    η_ (pʳ) p ▷ pʳ ≫ (α_ _ _ _).hom ≫ pʳ ◁ ε_ (pʳ) p = (λ_ (pʳ)).hom ≫ (ρ_ (pʳ)).inv :=
  ExactPairing.evaluation_coevaluation (pʳ) p

/-- **A commutative pregroup is a symmetric monoidal category.** The braiding `a b ≅ b a` is the
equality `a b = b a`; every coherence axiom holds because the category is thin. -/
@[instance_reducible]
def symmetricCategoryOfComm (hcomm : ∀ a b : P, a * b = b * a) : SymmetricCategory P where
  braiding a b := eqToIso (hcomm a b)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

/-- **A symmetric pregroup**: the integers under addition, written multiplicatively, with
`pˡ = pʳ = -p`. Its compact closed category is symmetric. -/
@[instance_reducible]
def intSymmetric :
    letI := Pregroup.ofCommGroup (Multiplicative ℤ)
    SymmetricCategory (Multiplicative ℤ) :=
  letI := Pregroup.ofCommGroup (Multiplicative ℤ)
  symmetricCategoryOfComm mul_comm

end Pregroup
