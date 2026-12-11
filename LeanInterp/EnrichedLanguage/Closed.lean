import LeanInterp.TextMagnitude.Enrichment

/-!
# The unit interval is monoidal closed (Bradley, Terilla and Vlassopoulos, Section 2.1)

A value set `V` with a product `⊗` and an order is **closed** when every pair `y, z` has an
**internal hom** `[y, z]` with `x ⊗ y ≤ z ↔ x ≤ [y, z]` (Definition 3). Then `V` is a category
enriched over itself, with `V(x, y) = [x, y]`.

On `[0, 1]` the internal hom is truncated division: `[a, b] = b / a` if `b < a` and `1`
otherwise (Lemma 1). We call the equivalence `a b ≤ c ↔ a ≤ [b, c]` the **closure property**
(Equation 7). Every later proof of the paper uses it, so we prove the unit interval is a
Galois connection and reuse Mathlib's lattice lemmas.

Main declarations:

* `ClosedMonoidalPreorder`: Definition 3.
* `ClosedMonoidalPreorder.selfEnriched`: a closed `V` is a category enriched over itself.
* `ihom`, `mul_le_iff_le_ihom`: Lemma 1 and Equation 7. Here `ihom a b = [a, b]`.
* `coe_ihom`: the real-number formula `min {b / a, 1}` of the paper.
* `thinCategory`: the remark closing Section 2.1, a thin category as a `[0, 1]`-category.
* `ihom_mem_two`: the sub-preorder `{0, 1}` is closed.
-/

noncomputable section

open scoped unitInterval

namespace EnrichedLanguage

open TextMagnitude (VCategory)

/-- **A closed commutative monoidal preorder** (Definition 3). It has an internal hom `[y, z]`
that is right adjoint to the product: `x ⊗ y ≤ z` exactly when `x ≤ [y, z]`. -/
class ClosedMonoidalPreorder (V : Type*) [CommMonoid V] [Preorder V] [IsOrderedMonoid V] where
  /-- The internal hom `[y, z]`. -/
  ihom : V → V → V
  /-- The closure property, Equation 5 of the paper. -/
  closure : ∀ x y z : V, x * y ≤ z ↔ x ≤ ihom y z

namespace ClosedMonoidalPreorder

variable {V : Type*} [CommMonoid V] [Preorder V] [IsOrderedMonoid V] [ClosedMonoidalPreorder V]

/-- A closed `V` is a category enriched over itself, with `V(x, y) = [x, y]` (Section 2.1).
Identities follow from `1 ⊗ x ≤ x`. Composition follows by applying the closure property twice,
exactly as the paper argues. -/
def selfEnriched : VCategory V V where
  hom := ihom
  one_le_hom_self x := (closure 1 x x).1 (by rw [one_mul])
  hom_mul_hom_le x y z := by
    rw [← closure]
    calc ihom y z * ihom x y * x = ihom y z * (ihom x y * x) := by rw [mul_assoc]
      _ ≤ ihom y z * y := mul_le_mul_right ((closure _ _ _).2 le_rfl) _
      _ ≤ z := (closure _ _ _).2 le_rfl

end ClosedMonoidalPreorder

/-! ### Lemma 1: truncated division -/

/-- `[a, b] = b / a` if `b < a` and `1` otherwise, as an element of `[0, 1]`. -/
def ihom (a b : I) : I :=
  ⟨LeanInterp.internalHom a b, by
    unfold LeanInterp.internalHom
    split_ifs with h
    · have ha : 0 < (a : ℝ) := lt_of_le_of_lt (unitInterval.nonneg b) h
      exact ⟨div_nonneg (unitInterval.nonneg b) ha.le, (div_le_one ha).2 h.le⟩
    · exact ⟨zero_le_one, le_rfl⟩⟩

/-- The real value of `[a, b]` when `a > 0` is `min {b / a, 1}`, as the paper writes it. -/
theorem coe_ihom {a : I} (b : I) (ha : 0 < (a : ℝ)) :
    (ihom a b : ℝ) = min ((b : ℝ) / (a : ℝ)) 1 := by
  change LeanInterp.internalHom a b = _
  unfold LeanInterp.internalHom
  split_ifs with h
  · exact (min_eq_left ((div_le_one ha).2 h.le)).symm
  · exact (min_eq_right ((one_le_div ha).2 (not_lt.1 h))).symm

/-- When `a = 0`, the internal hom is `1`: the paper reads `b / 0` as at least `1`. -/
@[simp] theorem ihom_zero_left (b : I) : ihom 0 b = 1 := by
  apply Subtype.ext
  change LeanInterp.internalHom 0 b = 1
  unfold LeanInterp.internalHom
  simp [not_lt.2 (unitInterval.nonneg b)]

/-- **Lemma 1, the closure property** (Equation 7): `a b ≤ c` exactly when `a ≤ [b, c]`. -/
theorem mul_le_iff_le_ihom {a b c : I} : a * b ≤ c ↔ a ≤ ihom b c := by
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe]
  change (a : ℝ) * b ≤ c ↔ (a : ℝ) ≤ LeanInterp.internalHom b c
  unfold LeanInterp.internalHom
  split_ifs with h
  · have hb : 0 < (b : ℝ) := lt_of_le_of_lt (unitInterval.nonneg c) h
    exact (le_div_iff₀ hb).symm
  · have hbc : (b : ℝ) ≤ c := not_lt.1 h
    exact ⟨fun _ => unitInterval.le_one a, fun _ =>
      (mul_le_of_le_one_left (unitInterval.nonneg b) (unitInterval.le_one a)).trans hbc⟩

/-- **Lemma 1.** The unit interval is a closed commutative monoidal preorder. -/
instance : ClosedMonoidalPreorder I where
  ihom := ihom
  closure _ _ _ := mul_le_iff_le_ihom

/-- Multiplication by `b` and `[b, -]` form a Galois connection. -/
theorem gc_ihom (b : I) : GaloisConnection (fun a : I => a * b) (ihom b) :=
  fun _ _ => mul_le_iff_le_ihom

/-- `[a, a] = 1`: a value implies itself with certainty. -/
@[simp] theorem ihom_self (a : I) : ihom a a = 1 :=
  le_antisymm (unitInterval.le_one _) (mul_le_iff_le_ihom.1 (by rw [one_mul]))

/-- `[1, b] = b`. -/
@[simp] theorem ihom_one_left (b : I) : ihom 1 b = b :=
  le_antisymm (by simpa using mul_le_iff_le_ihom.2 (le_refl (ihom 1 b)))
    (mul_le_iff_le_ihom.1 (by rw [mul_one]))

/-- `[a, 1] = 1`. -/
@[simp] theorem ihom_one_right (a : I) : ihom a 1 = 1 :=
  le_antisymm (unitInterval.le_one _) (mul_le_iff_le_ihom.1 (unitInterval.le_one _))

/-- **Modus ponens in `[0, 1]`**: `[b, c] b ≤ c`. -/
theorem ihom_mul_le (b c : I) : ihom b c * b ≤ c :=
  mul_le_iff_le_ihom.2 le_rfl

/-- The internal hom grows with its second argument. -/
theorem ihom_mono_right (a : I) {b c : I} (h : b ≤ c) : ihom a b ≤ ihom a c :=
  (gc_ihom a).monotone_u h

/-- The internal hom shrinks as its first argument grows. -/
theorem ihom_anti_left {a a' : I} (b : I) (h : a ≤ a') : ihom a' b ≤ ihom a b :=
  mul_le_iff_le_ihom.1 ((mul_le_mul_right h _).trans (ihom_mul_le _ _))

/-- **Composition of internal homs**: `[b, c] [a, b] ≤ [a, c]`. This is the check that `[0, 1]`
is enriched over itself. -/
theorem ihom_mul_ihom_le (a b c : I) : ihom b c * ihom a b ≤ ihom a c :=
  ClosedMonoidalPreorder.selfEnriched.hom_mul_hom_le a b c

/-- A product with a value `w` becomes an implication from `w`:
`[a b, c] = [a, [b, c]]`. This is currying. -/
theorem ihom_mul (a b c : I) : ihom (a * b) c = ihom a (ihom b c) :=
  eq_of_forall_le_iff fun x => by
    rw [← mul_le_iff_le_ihom, ← mul_le_iff_le_ihom, ← mul_le_iff_le_ihom, mul_assoc]

/-- **The internal hom preserves infima in its second argument.** A right adjoint preserves
every limit. This is the fact behind Lemma 2 and Theorem 2. -/
theorem ihom_iInf {ι : Type*} (a : I) (f : ι → I) : ihom a (⨅ i, f i) = ⨅ i, ihom a (f i) :=
  (gc_ihom a).u_iInf

/-- `ihom a b = 1` exactly when `a ≤ b`. -/
theorem ihom_eq_one_iff {a b : I} : ihom a b = 1 ↔ a ≤ b := by
  constructor
  · intro h
    have := mul_le_iff_le_ihom.2 (h ▸ le_rfl : (1 : I) ≤ ihom a b)
    rwa [one_mul] at this
  · intro h
    exact le_antisymm (unitInterval.le_one _) (mul_le_iff_le_ihom.1 (by rwa [one_mul]))

/-! ### Thin categories and the sub-preorder `{0, 1}` -/

/-- **A thin category is a `[0, 1]`-category** (end of Section 2.1). Set `C(x, y) = 1` if there
is a morphism `x → y` and `0` otherwise. -/
def thinCategory (α : Type*) [Preorder α] : VCategory I α where
  hom x y := by classical exact if x ≤ y then 1 else 0
  one_le_hom_self x := by simp
  hom_mul_hom_le x y z := by
    classical
    by_cases hyz : y ≤ z <;> by_cases hxy : x ≤ y
    · simp [hyz, hxy, hxy.trans hyz]
    all_goals simp [hyz, hxy]

/-- **The set `2 = {0, 1}` is closed** (end of Section 2.1): `[a, b]` is `0` or `1` whenever `a`
and `b` are. -/
theorem ihom_mem_two {a b : I} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ihom a b = 0 ∨ ihom a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Sanity check: `[1/2, 1/4] = 1/2`, a value strictly inside `(0, 1)`. -/
example : (ihom ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩ : ℝ) =
    1 / 2 := by
  rw [coe_ihom _ (by norm_num)]
  norm_num

end EnrichedLanguage
