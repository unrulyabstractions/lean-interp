import Mathlib

/-!
# Pregroups (Bradley, *What is applied category theory?*, Section 3.2)

A **pregroup** is a partially ordered monoid in which every element `p` has a left dual `pˡ`
and a right dual `pʳ`. The duals satisfy four inequalities:
`pˡ p ≤ 1 ≤ p pˡ` and `p pʳ ≤ 1 ≤ pʳ p`. The paper's recipe is
"poset + monoid + duals = pregroup". Lambek introduced pregroups to model grammar: a word of
type `nʳ s nˡ` (a transitive verb) cancels a noun on each side and leaves a sentence `s`.

The paper also asks the duals to satisfy the yanking equations. In a poset these hold
automatically, because there is at most one arrow between two elements. We therefore state only
the four inequalities.

The order behaves like a residuated lattice: multiplying by `b` on the right has the right
adjoint "multiply by `bˡ` on the right" (`gc_mul_right`). This is the same shape as the closure
property `a b ≤ c ↔ a ≤ [b, c]` of a closed monoidal preorder.

Main declarations:

* `Pregroup`: the definition of Section 3.2.
* `Pregroup.mul_le_iff_le_mul_leftDual`, `Pregroup.gc_mul_right`, `Pregroup.gc_mul_left`:
  residuation.
* `Pregroup.mul_leftDual_mul`, `Pregroup.mul_rightDual_mul`: `p pˡ p = p` and `p pʳ p = p`.
* `Pregroup.leftDual_unique`, `Pregroup.leftDual_rightDual`, `Pregroup.rightDual_leftDual`:
  duals are unique, and left and right duals undo each other.
* `Pregroup.leftDual_mul`, `Pregroup.rightDual_mul`, `Pregroup.leftDual_antitone`: duals
  reverse products and order.
* `Pregroup.ofCommGroup`: every partially ordered commutative group is a pregroup.
-/

/-- **A pregroup** (Section 3.2). A partially ordered monoid where multiplication is monotone
on both sides, and every element `p` has a left dual `pˡ` and a right dual `pʳ` with
`pˡ p ≤ 1 ≤ p pˡ` and `p pʳ ≤ 1 ≤ pʳ p`. The paper writes the four inequalities as the counits
`eˡ, eʳ` and units `ηˡ, ηʳ` of a compact closed category. -/
class Pregroup (P : Type*) extends Monoid P, PartialOrder P where
  /-- Multiplying on the left preserves the order: `p ≤ q` gives `a p ≤ a q`. -/
  mul_le_mul_left : ∀ {p q : P}, p ≤ q → ∀ a : P, a * p ≤ a * q
  /-- Multiplying on the right preserves the order: `p ≤ q` gives `p a ≤ q a`. -/
  mul_le_mul_right : ∀ {p q : P}, p ≤ q → ∀ a : P, p * a ≤ q * a
  /-- The left dual `pˡ`. -/
  leftDual : P → P
  /-- The right dual `pʳ`. -/
  rightDual : P → P
  /-- The left counit `eˡ : pˡ p ≤ 1`. -/
  leftDual_mul_le : ∀ p : P, leftDual p * p ≤ 1
  /-- The left unit `ηˡ : 1 ≤ p pˡ`. -/
  le_mul_leftDual : ∀ p : P, 1 ≤ p * leftDual p
  /-- The right counit `eʳ : p pʳ ≤ 1`. -/
  mul_rightDual_le : ∀ p : P, p * rightDual p ≤ 1
  /-- The right unit `ηʳ : 1 ≤ pʳ p`. -/
  le_rightDual_mul : ∀ p : P, 1 ≤ rightDual p * p

namespace Pregroup

/-- The left dual `pˡ` of an element of a pregroup. -/
postfix:max "ˡ" => Pregroup.leftDual

/-- The right dual `pʳ` of an element of a pregroup. -/
postfix:max "ʳ" => Pregroup.rightDual

variable {P : Type*} [Pregroup P]

/-- Multiplication on both sides at once is monotone: `a ≤ b` and `c ≤ d` give `a c ≤ b d`. -/
theorem mul_le_mul {a b c d : P} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_right hab c).trans (mul_le_mul_left hcd b)

/-- Inserting something above `1` between two factors makes the product larger:
`1 ≤ x` gives `a b ≤ a x b`. -/
theorem mul_le_mul_insert {x : P} (hx : 1 ≤ x) (a b : P) : a * b ≤ a * x * b := by
  have h : a * 1 * b ≤ a * x * b := mul_le_mul_right (mul_le_mul_left hx a) b
  rwa [mul_one] at h

/-- Deleting something below `1` between two factors makes the product smaller:
`x ≤ 1` gives `a x b ≤ a b`. -/
theorem mul_le_mul_delete {x : P} (hx : x ≤ 1) (a b : P) : a * x * b ≤ a * b := by
  have h : a * x * b ≤ a * 1 * b := mul_le_mul_right (mul_le_mul_left hx a) b
  rwa [mul_one] at h

/-! ### Residuation -/

/-- **Right residuation.** `a b ≤ c` exactly when `a ≤ c bˡ`. The element `c bˡ` plays the
role of an internal hom. -/
theorem mul_le_iff_le_mul_leftDual {a b c : P} : a * b ≤ c ↔ a ≤ c * bˡ := by
  constructor
  · intro h
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (b * bˡ) := mul_le_mul_left (le_mul_leftDual b) a
      _ = a * b * bˡ := (mul_assoc a b _).symm
      _ ≤ c * bˡ := mul_le_mul_right h _
  · intro h
    calc a * b ≤ c * bˡ * b := mul_le_mul_right h b
      _ = c * (bˡ * b) := mul_assoc c _ b
      _ ≤ c * 1 := mul_le_mul_left (leftDual_mul_le b) c
      _ = c := mul_one c

/-- **Left residuation.** `a b ≤ c` exactly when `b ≤ aʳ c`. -/
theorem mul_le_iff_le_rightDual_mul {a b c : P} : a * b ≤ c ↔ b ≤ aʳ * c := by
  constructor
  · intro h
    calc b = 1 * b := (one_mul b).symm
      _ ≤ aʳ * a * b := mul_le_mul_right (le_rightDual_mul a) b
      _ = aʳ * (a * b) := mul_assoc _ a b
      _ ≤ aʳ * c := mul_le_mul_left h _
  · intro h
    calc a * b ≤ a * (aʳ * c) := mul_le_mul_left h a
      _ = a * aʳ * c := (mul_assoc a _ c).symm
      _ ≤ 1 * c := mul_le_mul_right (mul_rightDual_le a) c
      _ = c := one_mul c

/-- Right residuation as a Galois connection: `(· * b)` is left adjoint to `(· * bˡ)`. -/
theorem gc_mul_right (b : P) : GaloisConnection (fun a : P => a * b) (fun c => c * bˡ) :=
  fun _ _ => mul_le_iff_le_mul_leftDual

/-- Left residuation as a Galois connection: `(a * ·)` is left adjoint to `(aʳ * ·)`. -/
theorem gc_mul_left (a : P) : GaloisConnection (fun b : P => a * b) (fun c => aʳ * c) :=
  fun _ _ => mul_le_iff_le_rightDual_mul

/-! ### Yanking and uniqueness of duals -/

/-- **Yanking for the left dual.** `p pˡ p = p`. The paper draws this as a snake that can be
pulled straight. -/
theorem mul_leftDual_mul (p : P) : p * pˡ * p = p := by
  apply le_antisymm
  · have h := mul_le_mul_delete (leftDual_mul_le p) p 1
    rwa [mul_one, mul_one, ← mul_assoc] at h
  · have h := mul_le_mul_insert (le_mul_leftDual p) 1 p
    rwa [one_mul, one_mul] at h

/-- **Yanking for the right dual.** `p pʳ p = p`. -/
theorem mul_rightDual_mul (p : P) : p * pʳ * p = p := by
  apply le_antisymm
  · have h := mul_le_mul_delete (mul_rightDual_le p) 1 p
    rwa [one_mul, one_mul] at h
  · have h := mul_le_mul_insert (le_rightDual_mul p) p 1
    rwa [mul_one, mul_one, ← mul_assoc] at h

/-- **Left duals are unique.** If `x b ≤ 1 ≤ b x` and `y b ≤ 1 ≤ b y`, then `x = y`. -/
theorem leftDual_unique {b x y : P} (hx : x * b ≤ 1) (hx' : 1 ≤ b * x) (hy : y * b ≤ 1)
    (hy' : 1 ≤ b * y) : x = y := by
  have key : ∀ {u v : P}, u * b ≤ 1 → 1 ≤ b * v → u ≤ v := fun {u v} hu hv => by
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * (b * v) := mul_le_mul_left hv u
      _ = u * b * v := (mul_assoc u b v).symm
      _ ≤ 1 * v := mul_le_mul_right hu v
      _ = v := one_mul v
  exact le_antisymm (key hx hy') (key hy hx')

/-- Any `x` with `x b ≤ 1 ≤ b x` is the left dual of `b`. -/
theorem eq_leftDual {b x : P} (hx : x * b ≤ 1) (hx' : 1 ≤ b * x) : x = bˡ :=
  leftDual_unique hx hx' (leftDual_mul_le b) (le_mul_leftDual b)

/-- **Right duals are unique.** If `b x ≤ 1 ≤ x b` and `b y ≤ 1 ≤ y b`, then `x = y`. -/
theorem rightDual_unique {b x y : P} (hx : b * x ≤ 1) (hx' : 1 ≤ x * b) (hy : b * y ≤ 1)
    (hy' : 1 ≤ y * b) : x = y := by
  have key : ∀ {u v : P}, 1 ≤ u * b → b * v ≤ 1 → v ≤ u := fun {u v} hu hv => by
    calc v = 1 * v := (one_mul v).symm
      _ ≤ u * b * v := mul_le_mul_right hu v
      _ = u * (b * v) := mul_assoc u b v
      _ ≤ u * 1 := mul_le_mul_left hv u
      _ = u := mul_one u
  exact le_antisymm (key hy' hx) (key hx' hy)

/-- Any `x` with `b x ≤ 1 ≤ x b` is the right dual of `b`. -/
theorem eq_rightDual {b x : P} (hx : b * x ≤ 1) (hx' : 1 ≤ x * b) : x = bʳ :=
  rightDual_unique hx hx' (mul_rightDual_le b) (le_rightDual_mul b)

/-- The left dual of the right dual is the element itself: `(pʳ)ˡ = p`. -/
@[simp] theorem leftDual_rightDual (p : P) : (pʳ)ˡ = p :=
  (eq_leftDual (mul_rightDual_le p) (le_rightDual_mul p)).symm

/-- The right dual of the left dual is the element itself: `(pˡ)ʳ = p`. -/
@[simp] theorem rightDual_leftDual (p : P) : (pˡ)ʳ = p :=
  (eq_rightDual (leftDual_mul_le p) (le_mul_leftDual p)).symm

/-- The unit is its own left dual: `1ˡ = 1`. -/
@[simp] theorem leftDual_one : (1 : P)ˡ = 1 :=
  (eq_leftDual (by rw [one_mul]) (by rw [one_mul])).symm

/-- The unit is its own right dual: `1ʳ = 1`. -/
@[simp] theorem rightDual_one : (1 : P)ʳ = 1 :=
  (eq_rightDual (by rw [one_mul]) (by rw [one_mul])).symm

/-- **Left duals reverse products:** `(a b)ˡ = bˡ aˡ`. -/
theorem leftDual_mul (a b : P) : (a * b)ˡ = bˡ * aˡ := by
  refine (eq_leftDual ?_ ?_).symm
  · calc bˡ * aˡ * (a * b) = bˡ * (aˡ * a) * b := by simp only [mul_assoc]
      _ ≤ bˡ * b := mul_le_mul_delete (leftDual_mul_le a) _ _
      _ ≤ 1 := leftDual_mul_le b
  · calc (1 : P) ≤ a * aˡ := le_mul_leftDual a
      _ ≤ a * (b * bˡ) * aˡ := mul_le_mul_insert (le_mul_leftDual b) _ _
      _ = a * b * (bˡ * aˡ) := by simp only [mul_assoc]

/-- **Right duals reverse products:** `(a b)ʳ = bʳ aʳ`. -/
theorem rightDual_mul (a b : P) : (a * b)ʳ = bʳ * aʳ := by
  refine (eq_rightDual ?_ ?_).symm
  · calc a * b * (bʳ * aʳ) = a * (b * bʳ) * aʳ := by simp only [mul_assoc]
      _ ≤ a * aʳ := mul_le_mul_delete (mul_rightDual_le b) _ _
      _ ≤ 1 := mul_rightDual_le a
  · calc (1 : P) ≤ bʳ * b := le_rightDual_mul b
      _ ≤ bʳ * (aʳ * a) * b := mul_le_mul_insert (le_rightDual_mul a) _ _
      _ = bʳ * aʳ * (a * b) := by simp only [mul_assoc]

/-- **Left duals reverse the order:** `a ≤ b` gives `bˡ ≤ aˡ`. -/
theorem leftDual_antitone : Antitone (leftDual : P → P) := fun a b hab =>
  calc bˡ = bˡ * 1 := (mul_one _).symm
    _ ≤ bˡ * (a * aˡ) := mul_le_mul_left (le_mul_leftDual a) _
    _ ≤ bˡ * (b * aˡ) := mul_le_mul_left (mul_le_mul_right hab _) _
    _ = bˡ * b * aˡ := (mul_assoc _ _ _).symm
    _ ≤ 1 * aˡ := mul_le_mul_right (leftDual_mul_le b) _
    _ = aˡ := one_mul _

/-- **Right duals reverse the order:** `a ≤ b` gives `bʳ ≤ aʳ`. -/
theorem rightDual_antitone : Antitone (rightDual : P → P) := fun a b hab =>
  calc bʳ = 1 * bʳ := (one_mul _).symm
    _ ≤ aʳ * a * bʳ := mul_le_mul_right (le_rightDual_mul a) _
    _ ≤ aʳ * b * bʳ := mul_le_mul_right (mul_le_mul_left hab _) _
    _ = aʳ * (b * bʳ) := mul_assoc _ _ _
    _ ≤ aʳ * 1 := mul_le_mul_left (mul_rightDual_le b) _
    _ = aʳ := mul_one _

end Pregroup

/-! ### Partially ordered commutative groups -/

/-- **Every partially ordered commutative group is a pregroup**, with `pˡ = pʳ = p⁻¹`. For
example the integers under addition, written multiplicatively. These pregroups are commutative,
so their monoidal category is symmetric. This is why "a pregroup is not symmetric"
(Section 3.2) holds only for some pregroups. Not an instance, so that it never competes with
other structures on a group. -/
abbrev Pregroup.ofCommGroup (G : Type*) [CommGroup G] [PartialOrder G] [IsOrderedMonoid G] :
    Pregroup G where
  mul_le_mul_left h a := _root_.mul_le_mul_right h a
  mul_le_mul_right h a := _root_.mul_le_mul_left h a
  leftDual p := p⁻¹
  rightDual p := p⁻¹
  leftDual_mul_le p := (inv_mul_cancel p).le
  le_mul_leftDual p := (mul_inv_cancel p).ge
  mul_rightDual_le p := (mul_inv_cancel p).le
  le_rightDual_mul p := (inv_mul_cancel p).ge
