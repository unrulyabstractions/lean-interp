import LeanInterp.TextMagnitude.LanguageModel
import LeanInterp.Common.LawvereMetric
import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Monoid.OrderDual

/-!
# Enriched categories of texts (Sections 2.10 to 2.17)

Here `V` is a set of values with an order, a product `⊗` and a unit `1`, where the product
respects the order. The paper calls this a commutative monoidal preorder (Definition 2.11).
A category enriched over `V` gives each pair of objects `x, y` a value `C(x, y)` in `V`, its
**hom**, in place of a set of arrows. Identities become `1 ≤ C(x, x)`. Composition becomes
`C(y, z) ⊗ C(x, y) ≤ C(x, z)` (Definition 2.14).

The paper builds two such categories from a language model.

* Over the unit interval `([0, 1], ≤, ·, 1)`, the category `L` has `L(x, y) = π(y | x)`
  (Proposition 2.16).
* Over `([0, ∞], ≥, +, 0)`, the category `M` has `M(x, y) = d(x, y) = -ln π(y | x)`
  (Section 2.17). This is a generalized metric space in the sense of Lawvere. The distance
  from a point to itself is zero and the triangle inequality holds, but the distance need
  not be symmetric and may be `∞`. A text likely to follow `x` is close to `x`, and a text
  that does not extend `x` is infinitely far.

Notation. `I` is Mathlib's `unitInterval`, the subtype `[0, 1]` of `ℝ`.

Main declarations:

* `tensor_le_tensor`: Definition 2.11. We use Mathlib's `CommMonoid`, `Preorder` and
  `IsOrderedMonoid` for a commutative monoidal preorder, and check the paper's form here.
* `VCategory`: Definition 2.14.
* `VCategory.map`: transport of an enriched category along a monotone monoid map.
* `LawvereBase`: Example 2.13, the preorder `([0, ∞], ≥, +, 0)`.
* `negLog`, `expNeg`, `negLogHom`, `negLogEquiv`: the map `-ln : [0, 1] → [0, ∞]` of
  Section 2.17, a monoid map that is a bijection, reverses the order, and has an inverse
  that reverses the order. `negLog`, `expNeg` and `negLogEquiv` are shared, from
  `LeanInterp/Common/LawvereMetric.lean`.
* `lawvereMetricEquiv`: a `[0, ∞]`-category in the sense of Definition 2.14 is the same thing
  as a shared `LeanInterp.LawvereMetric`.
* `LanguageModel.unitIntervalCategory`: Proposition 2.16.
* `LanguageModel.dist`, `LanguageModel.lawvereCategory`: Section 2.17.
* `LanguageModel.dist_triangle`, `LanguageModel.toLawvereMetric`: `d` is a Lawvere metric, and
  `lawvereMetricEquiv` sends it to `M`.
* `LanguageModel.dist_eq_zero_iff`, `LanguageModel.toLawvereMetric_isSkeletal`: `d(x, y) = 0`
  exactly when `π(y | x) = 1`, and texts at distance zero both ways are equal.
-/

namespace TextMagnitude

open scoped ENNReal unitInterval

/-! ### Commutative monoidal preorders and enriched categories -/

/-- **Definition 2.11.** A commutative monoidal preorder is a preorder with a commutative
monoid structure, where `x ⊗ y ≤ x' ⊗ y'` whenever `x ≤ x'` and `y ≤ y'`. Mathlib's
`IsOrderedMonoid` asks for monotonicity in one argument. This theorem gives the paper's
two-argument form. The converse is immediate (take `y = y'`), so the two definitions
agree. -/
theorem tensor_le_tensor {V : Type*} [CommMonoid V] [Preorder V] [IsOrderedMonoid V]
    {x x' y y' : V} (hx : x ≤ x') (hy : y ≤ y') : x * y ≤ x' * y' :=
  mul_le_mul' hx hy

/-- **Example 2.12.** The unit interval `([0, 1], ≤, ·, 1)` is a commutative monoidal
preorder. Mathlib already provides it as `unitInterval`. -/
example : IsOrderedMonoid unitInterval := inferInstance

/-- **A category enriched over a commutative monoidal preorder** (Definition 2.14). It gives
each pair of objects a hom-value `hom x y` in `V`, so that identities and composition exist
in the enriched sense. The monoid operation of `V` plays the role of `⊗`. -/
structure VCategory (V : Type*) [CommMonoid V] [Preorder V] [IsOrderedMonoid V]
    (Obj : Type*) where
  /-- The hom-object `C(x, y)` in `V`. -/
  hom : Obj → Obj → V
  /-- Identities: `1 ≤ C(x, x)`. -/
  one_le_hom_self : ∀ x, 1 ≤ hom x x
  /-- Composition: `C(y, z) ⊗ C(x, y) ≤ C(x, z)`. -/
  hom_mul_hom_le : ∀ x y z, hom y z * hom x y ≤ hom x z

/-- **Change of base.** A monotone monoid map `f : V → W` turns a `V`-category into a
`W`-category with the same objects and hom-objects `f (C(x, y))`. Section 2.17 uses this
with `f = -ln`. -/
def VCategory.map {V W : Type*} [CommMonoid V] [Preorder V] [IsOrderedMonoid V]
    [CommMonoid W] [Preorder W] [IsOrderedMonoid W] {Obj : Type*}
    (C : VCategory V Obj) (f : V →* W) (hf : Monotone f) : VCategory W Obj where
  hom x y := f (C.hom x y)
  one_le_hom_self x := by
    rw [← f.map_one]
    exact hf (C.one_le_hom_self x)
  hom_mul_hom_le x y z := by
    rw [← f.map_mul]
    exact hf (C.hom_mul_hom_le x y z)

/-! ### The extended half-line `[0, ∞]` -/

/-- **Example 2.13.** The commutative monoidal preorder `([0, ∞], ≥, +, 0)`. Its order is the
reverse of the usual order, and its monoidal product is addition. In Mathlib this is
`[0, ∞]` with the order reversed (`ᵒᵈ`) and addition written as multiplication
(`Multiplicative`). Use `LawvereBase.ofDist` and `LawvereBase.toDist` to move between a
distance and its value here. -/
abbrev LawvereBase := Multiplicative ℝ≥0∞ᵒᵈ

namespace LawvereBase

/-- A distance in `[0, ∞]`, seen as an element of `LawvereBase`. -/
def ofDist (d : ℝ≥0∞) : LawvereBase := Multiplicative.ofAdd (OrderDual.toDual d)

/-- The distance in `[0, ∞]` that an element of `LawvereBase` stands for. -/
def toDist (v : LawvereBase) : ℝ≥0∞ := OrderDual.ofDual (Multiplicative.toAdd v)

/-- Reading back a distance gives the distance. -/
@[simp] theorem toDist_ofDist (d : ℝ≥0∞) : toDist (ofDist d) = d := rfl

/-- Every element of `LawvereBase` is a distance. -/
@[simp] theorem ofDist_toDist (v : LawvereBase) : ofDist (toDist v) = v := rfl

/-- The monoidal unit of `LawvereBase` is the distance `0`. -/
@[simp] theorem toDist_one : toDist 1 = 0 := rfl

/-- The monoidal product of `LawvereBase` adds distances. -/
@[simp] theorem toDist_mul (v w : LawvereBase) : toDist (v * w) = toDist v + toDist w := rfl

/-- The order of `LawvereBase` reverses the order of distances: `v ≤ w` means
`toDist v ≥ toDist w`. -/
theorem le_iff_toDist {v w : LawvereBase} : v ≤ w ↔ toDist w ≤ toDist v := Iff.rfl

end LawvereBase

/-- **Example 2.13 is a commutative monoidal preorder.** -/
example : IsOrderedMonoid LawvereBase := inferInstance

/-! ### The isomorphism `-ln : [0, 1] → [0, ∞]` -/

/-! `-ln p` with values in `[0, ∞]` (Section 2.17), its inverse `e^{-d}`, and their basic
properties are shared, from `LeanInterp/Common/LawvereMetric.lean`. `-ln` sends `0` to `∞`,
turns products into sums, reverses the order, and is a bijection
`negLogEquiv : [0, 1] ≃ [0, ∞]`. The names below are aliases of the shared ones. -/
export LeanInterp (negLog expNeg negLog_zero negLog_one negLog_of_pos negLog_mul negLog_le_negLog
  expNeg_negLog negLog_expNeg expNeg_mem_unitInterval expNeg_antitone negLogEquiv)

/-- **`-ln` is a map of commutative monoidal preorders** `[0, 1] → [0, ∞]` (Section 2.17). It
preserves the unit and the product, and it is monotone for the reversed order on `[0, ∞]`.
`negLogEquiv` and `expNeg_antitone` show it has an inverse that also respects the orders, so
it is the isomorphism of the paper. -/
noncomputable def negLogHom : I →* LawvereBase where
  toFun p := LawvereBase.ofDist (negLog p)
  map_one' := by simp [LawvereBase.ofDist]
  map_mul' p q := by
    change LawvereBase.ofDist (negLog ((p : ℝ) * q)) = _
    rw [negLog_mul (unitInterval.nonneg p) (unitInterval.le_one p) (unitInterval.nonneg q)
      (unitInterval.le_one q)]
    rfl

/-- `-ln` respects the orders: `p ≤ q` in `[0, 1]` gives `-ln q ≤ -ln p`. -/
theorem negLogHom_monotone : Monotone negLogHom := fun p _ hpq =>
  LawvereBase.le_iff_toDist.2 (negLog_le_negLog (unitInterval.nonneg p) hpq)

/-! ### Lawvere metrics are `[0, ∞]`-categories -/

/-- **A `[0, ∞]`-category is a Lawvere metric** (Section 2.17, after Lawvere). A Lawvere
metric `d` gives the `LawvereBase`-category with hom-objects `d(x, y)`. Identities are
`d(x, x) = 0` and composition is the triangle inequality. Every `LawvereBase`-category arises
this way from exactly one Lawvere metric. -/
def lawvereMetricEquiv (Obj : Type*) :
    LeanInterp.LawvereMetric Obj ≃ VCategory LawvereBase Obj where
  toFun d :=
    { hom := fun x y => LawvereBase.ofDist (d.dist x y)
      one_le_hom_self := fun x => by
        rw [LawvereBase.le_iff_toDist, LawvereBase.toDist_ofDist, d.dist_self]
        rfl
      hom_mul_hom_le := fun x y z => by
        rw [LawvereBase.le_iff_toDist, LawvereBase.toDist_mul, LawvereBase.toDist_ofDist,
          LawvereBase.toDist_ofDist, LawvereBase.toDist_ofDist, add_comm]
        exact d.triangle x y z }
  invFun C :=
    { dist := fun x y => LawvereBase.toDist (C.hom x y)
      dist_self := fun x => le_antisymm (LawvereBase.le_iff_toDist.1 (C.one_le_hom_self x))
        bot_le
      triangle := fun x y z => by
        have h := LawvereBase.le_iff_toDist.1 (C.hom_mul_hom_le x y z)
        rwa [LawvereBase.toDist_mul, add_comm] at h }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The hom-objects of the category of a Lawvere metric are its distances. -/
@[simp] theorem lawvereMetricEquiv_hom {Obj : Type*} (d : LeanInterp.LawvereMetric Obj)
    (x y : Obj) :
    LawvereBase.toDist ((lawvereMetricEquiv Obj d).hom x y) = d.dist x y := rfl

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-- `π(y | x)` as an element of the unit interval. -/
noncomputable def probUnit (y x : Text A N) : I :=
  ⟨p.prob y x, p.prob_nonneg y x, p.prob_le_one y x⟩

/-- **Proposition 2.16. Every language model defines a `[0, 1]`-category.** Its objects are
the texts of `L≤N` and its hom-objects are `L(x, y) = π(y | x)`. Identities hold because
`π(x | x) = 1`. Composition holds because `π(y | x) π(z | y) ≤ π(z | x)`. -/
noncomputable def unitIntervalCategory : VCategory I (Text A N) where
  -- `L(x, y) = π(y | x)`: the chance of reaching `y` from the prompt `x`.
  hom x y := p.probUnit y x
  one_le_hom_self x := by
    change (1 : ℝ) ≤ p.prob x x
    rw [p.prob_self]
  hom_mul_hom_le x y z := by
    change p.prob z y * p.prob y x ≤ p.prob z x
    rw [mul_comm]
    exact p.prob_mul_le x y z

/-- **The distance `d(x, y) = -ln π(y | x)`** of Section 2.17, in `[0, ∞]`. -/
noncomputable def dist (x y : Text A N) : ℝ≥0∞ := negLog (p.prob y x)

/-- **Section 2.17. Every language model defines a `[0, ∞]`-category** `M`, a generalized
metric space in Lawvere's sense. It is the `[0, 1]`-category `L` of Proposition 2.16 with
its hom-objects sent through `-ln`. -/
noncomputable def lawvereCategory : VCategory LawvereBase (Text A N) :=
  p.unitIntervalCategory.map negLogHom negLogHom_monotone

/-- The hom-objects of `M` are the distances `d(x, y)`. -/
theorem lawvereCategory_hom (x y : Text A N) :
    LawvereBase.toDist (p.lawvereCategory.hom x y) = p.dist x y := rfl

/-- `d(x, x) = 0`. -/
@[simp] theorem dist_self (x : Text A N) : p.dist x x = 0 := by simp [dist]

/-- **The triangle inequality** `d(x, z) ≤ d(x, y) + d(y, z)` (Section 2.17). -/
theorem dist_triangle (x y z : Text A N) : p.dist x z ≤ p.dist x y + p.dist y z := by
  have h := p.lawvereCategory.hom_mul_hom_le x y z
  rw [LawvereBase.le_iff_toDist, LawvereBase.toDist_mul, lawvereCategory_hom,
    lawvereCategory_hom, lawvereCategory_hom, add_comm] at h
  exact h

/-- A text that does not extend `x` is infinitely far from `x`. -/
theorem dist_eq_top_of_not_le {x y : Text A N} (h : ¬ x ≤ y) : p.dist x y = ⊤ := by
  simp [dist, p.prob_of_not_le h]

/-- `e^{-d(x, y)} = π(y | x)`: the distance determines the probability back. -/
theorem expNeg_dist (x y : Text A N) : expNeg (p.dist x y) = p.prob y x :=
  expNeg_negLog (p.prob_nonneg y x) (p.prob_le_one y x)

/-- **`M` is a Lawvere metric space**, in the shared sense of `LeanInterp.LawvereMetric` (which
is also `Wanderings.LawvereMetric`): zero self-distance and the triangle inequality, with no
symmetry. -/
noncomputable def toLawvereMetric : LeanInterp.LawvereMetric (Text A N) where
  dist := p.dist
  dist_self := p.dist_self
  triangle := p.dist_triangle

/-- **The `[0, ∞]`-category `M` is the Lawvere metric `d`.** Under `lawvereMetricEquiv`, the
Lawvere metric of the model is exactly the category `M` of Section 2.17. -/
theorem lawvereMetricEquiv_toLawvereMetric :
    lawvereMetricEquiv (Text A N) p.toLawvereMetric = p.lawvereCategory := rfl

/-- **Distance zero means certainty**: `d(x, y) = 0` exactly when `π(y | x) = 1`, that is,
when the model surely turns `x` into `y`. -/
theorem dist_eq_zero_iff (x y : Text A N) : p.dist x y = 0 ↔ p.prob y x = 1 :=
  LeanInterp.negLog_eq_zero_iff (p.prob_nonneg y x) (p.prob_le_one y x)

/-- **The text metric is skeletal.** Two texts at distance zero from each other in both
directions are equal: each is a prefix of the other. The metric is not separated in general,
because a model can be certain to extend `x` to a longer `y`. -/
theorem toLawvereMetric_isSkeletal : (p.toLawvereMetric (N := N)).IsSkeletal := by
  intro x y hxy hyx
  have prefix_xy : x ≤ y := p.le_of_prob_ne_zero (by
    rw [(p.dist_eq_zero_iff x y).1 hxy]
    exact one_ne_zero)
  have prefix_yx : y ≤ x := p.le_of_prob_ne_zero (by
    rw [(p.dist_eq_zero_iff y x).1 hyx]
    exact one_ne_zero)
  exact le_antisymm prefix_xy prefix_yx

end LanguageModel

end TextMagnitude
