import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm

/-!
# The side quest into mechanistic sameness (Appendix, used by Section 6)

Section 6 sends the reader to the appendix to ask: when are two mechanisms "the same"? The
side quest models mechanisms as categories and climbs a ladder of sameness. We formalize
each rung with a small example.

* **Base case.** With only objects, sameness is a bijection. A bijection gives an
  isomorphism. Between two two-object discrete categories there are exactly two.
* **One level up.** Arrows `s : a → b` and `r : b → a` with `r ∘ s = id` and `s ∘ r = id`
  make `a ≅ b`. Fullness and faithfulness are local conditions, shown on the paper's four
  small functors. Functors preserve isomorphisms; fully faithful ones reflect them
  (footnote 53).
* **Objectwise versus natural isomorphism.** The paper says it was "lucky" that an
  objectwise isomorphism could be made natural. We show the luck is needed: two functors
  can be objectwise isomorphic without being naturally isomorphic.
* **Rethinking.** The ladder `=` ⟹ `≅` ⟹ `≃` is strict: an equivalence need not be an
  isomorphism of categories. (The triangle identities giving an adjunction, and iso
  unit/counit giving an equivalence, are proved in `Explanation`.)

Main declarations:

* `card_discrete_isomorphisms`, `discreteIsoEquiv`, `card_discrete_category_isomorphisms`,
  `discreteEquivalenceOfBijection`.
* `isoOfInverseArrows`.
* `parallelArrowsCollapse`, `parallelArrowsCollapse_full`,
  `parallelArrowsCollapse_not_faithful`: example 2) of the side quest.
* `separatedArrowsOntoPair`, `not_full_of_endpoints`, `separatedArrowsOntoPair_not_full`:
  example i) of the side quest.
* `separatedArrows`, `separatedArrows_not_full`: example ii) of the side quest.
* `preservesIso`, `reflectsIso`: footnote 53.
* `ObjectwiseIsomorphic`, `objectwiseIsomorphic_of_iso`,
  `objectwiseIsomorphic_not_naturallyIsomorphic`.
* `equivalenceOfStrictInverses`, `equivalent_not_isomorphic`.
-/

namespace Wanderings

namespace SideQuest

open CategoryTheory Limits

universe u

/-! ### Base case: only objects -/

/-- **Base case, as an equivalence.** A bijection between two sets gives an equivalence of
the discrete categories on them. `discreteBijection_strictInverses` shows the stronger
statement that the paper makes. -/
def discreteEquivalenceOfBijection {α β : Type*} (e : α ≃ β) : Discrete α ≌ Discrete β :=
  Discrete.equivalence e

/-- **Base case** ("if `𝔽` is bijective on objects, then `𝒞` and `𝒟` are isomorphic"). A
bijection `e` between two sets gives functors between the discrete categories that are
inverse on the nose: an isomorphism of categories. -/
theorem discreteBijection_strictInverses {α β : Type*} (e : α ≃ β) :
    Discrete.functor (Discrete.mk ∘ e) ⋙ Discrete.functor (Discrete.mk ∘ e.symm) = 𝟭 _ ∧
      Discrete.functor (Discrete.mk ∘ e.symm) ⋙ Discrete.functor (Discrete.mk ∘ e) = 𝟭 _ := by
  constructor <;>
    exact CategoryTheory.Functor.ext (fun x => by simp) (fun x y f => Subsingleton.elim _ _)

/-- **"In our case, we have two possible isomorphisms."** There are exactly two bijections
between two sets of two objects: the identity and the swap. Each gives an isomorphism of
discrete categories by `discreteBijection_strictInverses`. We count the bijections only. We do
not prove that every isomorphism of discrete categories arises this way. -/
theorem card_discrete_isomorphisms : Fintype.card (Fin 2 ≃ Fin 2) = 2 := by
  rw [Fintype.card_equiv (Equiv.refl _)]
  rfl

/-- Two functors between discrete categories are equal when they agree on objects. The only
arrows of a discrete category are identities, so there is nothing else to compare. -/
theorem discreteFunctor_ext {α β : Type*} {F G : Discrete α ⥤ Discrete β}
    (sameObjects : ∀ a, F.obj ⟨a⟩ = G.obj ⟨a⟩) : F = G :=
  CategoryTheory.Functor.ext (fun X => sameObjects X.as) (fun _ _ _ => Subsingleton.elim _ _)

/-- An isomorphism of discrete categories (functors inverse on the nose, as an isomorphism
in `Cat`), read on objects, is a bijection of the underlying sets. -/
def discreteIsoToEquiv {α β : Type u} (e : Cat.of (Discrete α) ≅ Cat.of (Discrete β)) :
    α ≃ β where
  toFun a := (e.hom.toFunctor.obj ⟨a⟩).as
  invFun b := (e.inv.toFunctor.obj ⟨b⟩).as
  left_inv a :=
    congrArg (fun F : Cat.of (Discrete α) ⟶ Cat.of (Discrete α) => (F.toFunctor.obj ⟨a⟩).as)
      e.hom_inv_id
  right_inv b :=
    congrArg (fun F : Cat.of (Discrete β) ⟶ Cat.of (Discrete β) => (F.toFunctor.obj ⟨b⟩).as)
      e.inv_hom_id

/-- A bijection gives an isomorphism of discrete categories in `Cat`. This is the base case
`discreteBijection_strictInverses`, packaged as an isomorphism. -/
def equivToDiscreteIso {α β : Type u} (e : α ≃ β) :
    Cat.of (Discrete α) ≅ Cat.of (Discrete β) where
  hom := (Discrete.functor (Discrete.mk ∘ e)).toCatHom
  inv := (Discrete.functor (Discrete.mk ∘ e.symm)).toCatHom
  hom_inv_id := Cat.ext (discreteFunctor_ext fun a => by simp)
  inv_hom_id := Cat.ext (discreteFunctor_ext fun b => by simp)

/-- **Every isomorphism of discrete categories comes from a bijection.** Isomorphisms
`Discrete α ≅ Discrete β` in `Cat` correspond one to one with bijections `α ≃ β`. -/
def discreteIsoEquiv {α β : Type u} :
    (Cat.of (Discrete α) ≅ Cat.of (Discrete β)) ≃ (α ≃ β) where
  toFun := discreteIsoToEquiv
  invFun := equivToDiscreteIso
  left_inv e := by
    ext1
    exact Cat.ext (discreteFunctor_ext fun a => by simp [discreteIsoToEquiv, equivToDiscreteIso])
  right_inv _ := rfl

/-- **"In our case, we have two possible isomorphisms"**, for isomorphisms of categories.
There are exactly two isomorphisms in `Cat` from the discrete category on two objects to
itself: the identity and the swap. -/
theorem card_discrete_category_isomorphisms :
    Nat.card (Cat.of (Discrete (Fin 2)) ≅ Cat.of (Discrete (Fin 2))) = 2 := by
  rw [Nat.card_congr discreteIsoEquiv, Nat.card_eq_fintype_card, card_discrete_isomorphisms]

/-! ### One level up: arrows -/

/-- **Arrows that witness sameness** (One Level Up). If `s : a → b` and `r : b → a` satisfy
`r ∘ s = id_a` and `s ∘ r = id_b`, then `a ≅ b`. -/
def isoOfInverseArrows {C : Type*} [Category C] {a b : C} (s : a ⟶ b) (r : b ⟶ a)
    (hab : s ≫ r = 𝟙 a) (hba : r ≫ s = 𝟙 b) : a ≅ b :=
  ⟨s, r, hab, hba⟩

/-- The walking arrow `0 → 1`, as the preorder category on `Fin 2`. -/
abbrev WalkingArrow := Fin 2

/-- The unique arrow `0 → 1` of the walking arrow. -/
def arrowZeroOne : (0 : WalkingArrow) ⟶ 1 := homOfLE (by decide)

/-- **Example 2) of the side quest.** The category with two parallel arrows `a ⇉ b`
(Mathlib's `WalkingParallelPair`) mapped onto the walking arrow `x → y`. Both arrows go to
the single arrow. -/
def parallelArrowsCollapse : WalkingParallelPair ⥤ WalkingArrow :=
  parallelPair arrowZeroOne arrowZeroOne

/-- In example 2) the functor is **full**: every arrow `𝔽a → 𝔽b` comes from an arrow `a → b`. -/
theorem parallelArrowsCollapse_full : parallelArrowsCollapse.Full where
  map_surjective {X Y} g := by
    cases X <;> cases Y
    · exact ⟨𝟙 _, Subsingleton.elim _ _⟩
    · exact ⟨WalkingParallelPairHom.left, Subsingleton.elim _ _⟩
    · exact absurd (leOfHom g) (by decide)
    · exact ⟨𝟙 _, Subsingleton.elim _ _⟩

/-- In example 2) the functor is **not faithful**: "two morphisms in `𝒞` map to the same
morphism in `𝒟`". Example 1), the identity of the parallel pair, is fully faithful. -/
theorem parallelArrowsCollapse_not_faithful : ¬ parallelArrowsCollapse.Faithful := by
  intro h
  have := h.map_injective (X := WalkingParallelPair.zero) (Y := WalkingParallelPair.one)
    (a₁ := WalkingParallelPairHom.left) (a₂ := WalkingParallelPairHom.right)
    (Subsingleton.elim _ _)
  cases this

/-- Example 1) of the side quest is fully faithful: it is the identity functor. -/
example : (𝟭 WalkingParallelPair).Full ∧ (𝟭 WalkingParallelPair).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- **Example ii) of the side quest.** Two separate arrows `a → b` and `d → e` (two copies of
the walking arrow) sent onto one arrow `x → y`, with `a, d ↦ x` and `b, e ↦ y`. -/
def separatedArrows : WalkingArrow ⊕ WalkingArrow ⥤ WalkingArrow :=
  Monotone.functor (f := Sum.elim id id) fun a b h => by
    cases h <;> assumption

/-- In example ii) the functor is **not full**. Fullness is local: there is no arrow `a → e`
in `𝒞` (they lie in different copies), but there is an arrow `𝔽a = x → y = 𝔽e` in `𝒟`.
"`Size([a, e]) = 0 ≠ Size([x = 𝔽a, y = 𝔽e]) = 1`." -/
theorem separatedArrows_not_full : ¬ separatedArrows.Full := by
  intro h
  obtain ⟨f, -⟩ := h.map_surjective (X := Sum.inl 0) (Y := Sum.inr 1)
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  have noArrow : ¬ (Sum.inl (0 : WalkingArrow) ≤ Sum.inr (1 : WalkingArrow)) := fun h => by
    cases h
  exact noArrow (leOfHom f)

/-- The walking arrow sent onto one of the two parallel arrows `g : x → y`. -/
def arrowOnto (g : WalkingParallelPairHom .zero .one) : WalkingArrow ⥤ WalkingParallelPair :=
  ComposableArrows.mk₁ (C := WalkingParallelPair) g

/-- **Example i) of the side quest.** Two separate arrows `a → b` and `d → e` sent onto the
two parallel arrows `x ⇉ y`, with `a, d ↦ x` and `b, e ↦ y`. The paper's picture is lost in
the text; we send the first arrow to the left parallel arrow and the second to the right
one. `not_full_of_endpoints` shows that the claim does not depend on this choice. -/
def separatedArrowsOntoPair : WalkingArrow ⊕ WalkingArrow ⥤ WalkingParallelPair where
  obj := Sum.elim (arrowOnto .left).obj (arrowOnto .right).obj
  map {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => (arrowOnto .left).map (homOfLE (Sum.inl_le_inl_iff.mp (leOfHom f)))
    | .inr _, .inr _, f => (arrowOnto .right).map (homOfLE (Sum.inr_le_inr_iff.mp (leOfHom f)))
    | .inl _, .inr _, f => absurd (leOfHom f) Sum.not_inl_le_inr
    | .inr _, .inl _, f => absurd (leOfHom f) Sum.not_inr_le_inl
  map_id X := by
    cases X <;> exact CategoryTheory.Functor.map_id _ _
  map_comp {X Y Z} f g := by
    rcases X with x | x <;> rcases Y with y | y <;> rcases Z with z | z
    case inl.inl.inl | inr.inr.inr => exact CategoryTheory.Functor.map_comp _ _ _
    all_goals first
      | exact absurd (leOfHom f) Sum.not_inl_le_inr
      | exact absurd (leOfHom f) Sum.not_inr_le_inl
      | exact absurd (leOfHom g) Sum.not_inl_le_inr
      | exact absurd (leOfHom g) Sum.not_inr_le_inl

/-- **Example i), for every functor with the paper's objects.** Any functor that sends `a`
to `x` and `b` to `y` is not full. "`Size([a, b]) = 1 ≠ Size([x = 𝔽a, y = 𝔽b]) = 2`": a
single arrow `a → b` cannot cover the two arrows `x ⇉ y`. -/
theorem not_full_of_endpoints (F : WalkingArrow ⊕ WalkingArrow ⥤ WalkingParallelPair)
    (sendsAtoX : F.obj (.inl 0) = .zero) (sendsBtoY : F.obj (.inl 1) = .one) : ¬ F.Full := by
  intro full
  have hit := full.map_surjective (X := .inl 0) (Y := .inl 1)
  have atMostOneImage : Subsingleton (F.obj (.inl 0) ⟶ F.obj (.inl 1)) := by
    refine ⟨fun g h => ?_⟩
    obtain ⟨f, rfl⟩ := hit g
    obtain ⟨f', rfl⟩ := hit h
    rw [Subsingleton.elim f f']
  rw [sendsAtoX, sendsBtoY] at atMostOneImage
  have collapse : (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ .one) = .right :=
    Subsingleton.elim _ _
  cases collapse

/-- In example i) the functor is **not full**. -/
theorem separatedArrowsOntoPair_not_full : ¬ separatedArrowsOntoPair.Full :=
  not_full_of_endpoints _ rfl rfl

/-- In example i) the functor is **faithful**: the source has at most one arrow between any
two objects, so no two arrows can collide. -/
theorem separatedArrowsOntoPair_faithful : separatedArrowsOntoPair.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-! ### Functors and isomorphisms (footnote 53) -/

/-- **"Functors preserve isomorphisms"** (One Level Up). -/
theorem preservesIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b : C}
    (e : a ≅ b) : Nonempty (F.obj a ≅ F.obj b) :=
  ⟨F.mapIso e⟩

/-- **Footnote 53.** "If `𝔽` is full and faithful, it also reflects them": if `𝔽 f` is an
isomorphism, so is `f`. -/
theorem reflectsIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.Full] [F.Faithful]
    {a b : C} (f : a ⟶ b) [IsIso (F.map f)] : IsIso f :=
  isIso_of_fully_faithful F f

/-! ### Objectwise versus natural isomorphism -/

/-- **Objectwise isomorphic functors** (One Level Up): for every object `c` there is some
isomorphism `𝔽_i(c) ≅ 𝔽_j(c)`, with no compatibility between the choices. -/
def ObjectwiseIsomorphic {C D : Type*} [Category C] [Category D] (F G : C ⥤ D) : Prop :=
  ∀ c, Nonempty (F.obj c ≅ G.obj c)

/-- A natural isomorphism is in particular an objectwise isomorphism. -/
theorem objectwiseIsomorphic_of_iso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (e : F ≅ G) : ObjectwiseIsomorphic F G :=
  fun c => ⟨e.app c⟩

/-- The one-object category whose arrows are `ZMod 2` under multiplication: the identity
`1` and an idempotent `0` that is not invertible. -/
abbrev IdempotentMonoid := SingleObj (ZMod 2)

/-- The walking arrow sent to the identity arrow `1`. -/
def arrowToOne : ComposableArrows IdempotentMonoid 1 :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (1 : ZMod 2)

/-- The walking arrow sent to the idempotent arrow `0`. -/
def arrowToZero : ComposableArrows IdempotentMonoid 1 :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (0 : ZMod 2)

/-- **Objectwise sameness is not natural sameness, in general.** The functors `arrowToOne`
and `arrowToZero` agree on objects, so they are objectwise isomorphic. But they are not
naturally isomorphic: a natural isomorphism would force the invertible component at `1` to
equal the non-invertible arrow `0`. This example leaves the paper's setting, where every
arrow is invertible. `groupoid_objectwiseIsomorphic_not_naturallyIsomorphic` stays inside it. -/
theorem objectwiseIsomorphic_not_naturallyIsomorphic :
    ObjectwiseIsomorphic arrowToOne arrowToZero ∧ ¬ Nonempty (arrowToOne ≅ arrowToZero) := by
  refine ⟨fun c => ⟨Iso.refl _⟩, ?_⟩
  rintro ⟨e⟩
  have nat := e.hom.naturality arrowZeroOne
  have inv := e.inv_hom_id_app 1
  simp only [arrowToOne, arrowToZero, ComposableArrows.mk₁_map, SingleObj.comp_as_mul]
    at nat inv
  have key : ∀ a b c : ZMod 2, a * 1 = 0 * b → a * c = 1 → False := by decide
  exact key (e.hom.app 1) (e.hom.app 0) (e.inv.app 1) nat inv

/-- The group `ℤ/2` as a one-object category. Every arrow is invertible. -/
abbrev TwoElementGroup := SingleObj (Multiplicative (ZMod 2))

/-- The trivial functor on `TwoElementGroup`: it sends every arrow to the identity. -/
def trivialOnGroup : TwoElementGroup ⥤ TwoElementGroup := SingleObj.mapHom _ _ 1

/-- **The side quest's "luck" is needed, even when every arrow is invertible.** The appendix
works in "a nice scenario where morphisms inside both `𝒞` and `𝒟` are isomorphisms" and then
calls it lucky that objectwise isomorphisms assemble into a natural one. In the group `ℤ/2`,
seen as a one-object category, every arrow is invertible. The identity functor and the
trivial functor agree on the single object. But they are not naturally isomorphic:
naturality at the generator `g` would give `a * g = a` for some `a`, so `g = 1`. -/
theorem groupoid_objectwiseIsomorphic_not_naturallyIsomorphic :
    (∀ {a b : TwoElementGroup} (f : a ⟶ b), IsIso f) ∧
      ObjectwiseIsomorphic (𝟭 TwoElementGroup) trivialOnGroup ∧
      ¬ Nonempty (𝟭 TwoElementGroup ≅ trivialOnGroup) := by
  refine ⟨fun f => inferInstance, fun c => ⟨Iso.refl _⟩, ?_⟩
  rintro ⟨e⟩
  have nat := e.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _)
    (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [trivialOnGroup, Functor.id_map, SingleObj.comp_as_mul,
    SingleObj.mapHom_apply_map, MonoidHom.one_apply] at nat
  obtain ⟨x, hx⟩ : ∃ x : Multiplicative (ZMod 2), x * Multiplicative.ofAdd 1 = 1 * x :=
    ⟨_, nat⟩
  have generator_trivial : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    mul_left_cancel (hx.trans (by rw [one_mul, mul_one]))
  have one_eq_zero : (1 : ZMod 2) = 0 := by
    simpa using congrArg Multiplicative.toAdd generator_trivial
  exact absurd one_eq_zero (by decide)

/-! ### Rethinking: equality, isomorphism, equivalence -/

/-- **Isomorphism of categories gives equivalence** (Rethinking). If `𝔾 ∘ 𝔽 = id` and
`𝔽 ∘ 𝔾 = id` on the nose, the identities give the unit and counit of an equivalence. -/
def equivalenceOfStrictInverses {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    (G : D ⥤ C) (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) : C ≌ D :=
  CategoryTheory.Equivalence.mk F G (eqToIso hFG.symm) (eqToIso hGF)

/-- **"Equivalence is weaker than isomorphism"** (Rethinking). The codiscrete category on two
objects is equivalent to the one-object category, because its two objects are uniquely
isomorphic. But it is not isomorphic to it: no pair of functors is inverse on the nose,
because there are two objects on one side and one on the other. -/
theorem equivalent_not_isomorphic :
    Nonempty (Codiscrete (Fin 2) ≌ Codiscrete PUnit.{1}) ∧
      ¬ ∃ (F : Codiscrete (Fin 2) ⥤ Codiscrete PUnit.{1})
          (G : Codiscrete PUnit.{1} ⥤ Codiscrete (Fin 2)), F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ := by
  refine ⟨⟨CategoryTheory.Equivalence.mk (Codiscrete.functor fun _ => PUnit.unit)
    (Codiscrete.functor fun _ => 0) Codiscrete.natIso Codiscrete.natIso⟩, ?_⟩
  rintro ⟨F, G, hFG, -⟩
  have h0 := congrArg (fun H => (H.obj ⟨0⟩).as) hFG
  have h1 := congrArg (fun H => (H.obj ⟨1⟩).as) hFG
  simp only [Functor.comp_obj, Functor.id_obj] at h0 h1
  have same : F.obj ⟨0⟩ = F.obj ⟨1⟩ := Codiscrete.ext (Subsingleton.elim _ _)
  rw [same] at h0
  exact absurd (h0.symm.trans h1) (by decide)

end SideQuest

end Wanderings
