import Mathlib

/-!
# Functors and weighted composition (Prentner, Section 2.2, Eqs. 2.3 and 2.4, Fig. 2)

Section 2.2 uses Mathlib's notion of a category (Def. 2.1) and of a functor (Eq. 2.3). Eq. 2.4
says that a functor carries every morphism `A → B` to a morphism `F A → F B`
(`functor_preserves_hom`). The converse fails: a functor can create morphisms that its source
lacks (`functor_not_reflects_hom`).

Fig. 2 composes two weighted arrows `A → B` (weight `1`) and `B → C` (weight `2`) in two ways.
The composite `A → C` has weight `1 + 2 = 3` when weights add, and `max 1 2 = 2` when the larger
weight wins. We follow the drawn figure. Its caption reads "from `A` to `B` via `C`", which swaps
`B` and `C`, and the figure labels the loop at `B` `Id₀` where its state is `2`. Identities have
weight `0` in both rules. We make this precise. A **composition rule** is a monoid `M` of
weights. Arrow weights in `M` extend to a functor from the free category of
paths to the one-object category of `M` (`weightFunctor`). Sum and maximum are two such monoids.

## Main declarations

* `functor_preserves_hom`, `functor_not_reflects_hom`: Eq. 2.4 and its failed converse.
* `MaxWeight`: natural numbers composed by `max`, with unit `0`.
* `weightFunctor`, `weightFunctor_comp`: the weight of a composite path.
* `fig2_sum`, `fig2_max`: the two composites of Fig. 2 weigh `3` and `2`.
-/

namespace LeanInterp.CategoricalPhenomenology

open CategoryTheory

/-- **Eq. 2.4.** If a category has a morphism `A → B`, then every functor `F` gives a morphism
`F A → F B`. -/
theorem functor_preserves_hom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B : C}
    (h : Nonempty (A ⟶ B)) : Nonempty (F.obj A ⟶ F.obj B) :=
  h.map F.map

/-- The converse of Eq. 2.4 fails. The discrete category on `true` and `false` has no morphism
from `true` to `false`. The functor to the one-object category sends both to one object, which
has an identity morphism. -/
theorem functor_not_reflects_hom :
    ¬ Nonempty ((⟨true⟩ : Discrete Bool) ⟶ ⟨false⟩) ∧
      Nonempty (((Functor.const (Discrete Bool)).obj (⟨()⟩ : Discrete Unit)).obj ⟨true⟩ ⟶
        ((Functor.const (Discrete Bool)).obj (⟨()⟩ : Discrete Unit)).obj ⟨false⟩) := by
  refine ⟨fun ⟨f⟩ => ?_, ⟨𝟙 _⟩⟩
  exact Bool.noConfusion (Discrete.eq_of_hom f)

/-- Natural numbers as weights composed by `max`. The unit is `0`, the weight of an identity in
Fig. 2. -/
def MaxWeight : Type := ℕ

/-- `max` is associative with unit `0`, so `MaxWeight` is a monoid. -/
instance : Monoid MaxWeight where
  mul a b := (max a b : ℕ)
  one := (0 : ℕ)
  mul_assoc a b c := max_assoc (α := ℕ) a b c
  one_mul a := Nat.zero_max a
  mul_one a := Nat.max_zero a

/-- The weight `n` under the `max` rule. -/
def MaxWeight.of (n : ℕ) : MaxWeight := n

/-- The `max` rule composes two weights by their maximum. -/
theorem MaxWeight.of_mul_of (a b : ℕ) : MaxWeight.of a * MaxWeight.of b = MaxWeight.of (max a b) :=
  rfl

variable {V : Type*} [Quiver V] {M : Type*} [Monoid M]

/-- The **weight functor** of a composition rule `M`. Each arrow `e` carries a weight `w e`. A path
is sent to the product of its weights in `M`, and the empty path to the unit. This is a functor
from the free category of paths to the one-object category of `M`. -/
def weightFunctor (w : ∀ {a b : V}, (a ⟶ b) → M) : Paths V ⥤ SingleObj M :=
  Paths.lift
    { obj := fun _ => SingleObj.star M
      map := fun e => w e }

/-- The weight of a composite is the product of the weights, the later step on the left. This is
functoriality, read in the monoid `M`. -/
theorem weightFunctor_comp (w : ∀ {a b : V}, (a ⟶ b) → M) {a b c : Paths V} (p : a ⟶ b)
    (q : b ⟶ c) :
    (weightFunctor w).map (p ≫ q) = (weightFunctor w).map q * (weightFunctor w).map p := by
  rw [Functor.map_comp, SingleObj.comp_as_mul]

/-- The three objects `A`, `B`, `C` of Fig. 2. -/
inductive Fig2
  /-- The start `A`, state `0` in the figure's labels. -/
  | A
  /-- The middle `B`, state `2`. -/
  | B
  /-- The end `C`, state `1`. -/
  | C

/-- The two drawn arrows of Fig. 2: `A → B`, labeled `0 → 2`, and `B → C`, labeled `2 → 1`. -/
inductive Fig2Arrow : Fig2 → Fig2 → Type
  /-- The arrow `A → B`, of weight `1`. -/
  | ab : Fig2Arrow .A .B
  /-- The arrow `B → C`, of weight `2`. -/
  | bc : Fig2Arrow .B .C

/-- Fig. 2 as a quiver: its arrows are the two drawn arrows `A → B` and `B → C`. The identity
loops and the composite `A → C` come from the free category of paths. -/
instance : Quiver Fig2 where
  Hom a b := Fig2Arrow a b

/-- The printed weights of Fig. 2: `1` on `A → B` and `2` on `B → C`. -/
def fig2Weight : ∀ {a b : Fig2}, (a ⟶ b) → ℕ
  | _, _, Fig2Arrow.ab => 1
  | _, _, Fig2Arrow.bc => 2

/-- The path from `A` to `C` through `B`, the composite drawn as the two lower arrows. -/
def fig2Path : Quiver.Path Fig2.A Fig2.C :=
  (Quiver.Path.nil.cons Fig2Arrow.ab).cons Fig2Arrow.bc

/-- **Fig. 2, additive rule (cyan).** With weights in `Multiplicative ℕ`, products are sums, and
the composite `A → B → C` weighs `1 + 2 = 3`. -/
theorem fig2_sum :
    (weightFunctor (M := Multiplicative ℕ) fun e => Multiplicative.ofAdd (fig2Weight e)).map
      (X := (Paths.of Fig2).obj .A) (Y := (Paths.of Fig2).obj .C) fig2Path =
      Multiplicative.ofAdd 3 := by
  rfl

/-- **Fig. 2, maximum rule (orange).** With weights in `MaxWeight`, the composite `A → B → C`
weighs `max 1 2 = 2`. -/
theorem fig2_max :
    (weightFunctor (M := MaxWeight) fun e => MaxWeight.of (fig2Weight e)).map
      (X := (Paths.of Fig2).obj .A) (Y := (Paths.of Fig2).obj .C) fig2Path = MaxWeight.of 2 := by
  rfl

end LeanInterp.CategoricalPhenomenology
