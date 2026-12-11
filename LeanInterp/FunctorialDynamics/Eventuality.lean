import LeanInterp.FunctorialDynamics.Basic
import LeanInterp.FunctorialDynamics.Examples

/-!
# Eventuality: cosieves and eventuality filters

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), Section 3.3, up to Definition 3.11 and Examples 3.13.

Convergence needs two notions. We need to say what it means to go far along the allowed
evolutions, and what it means to be close to a limit. This file handles the first one. It is a
property of the shape category `S`, with no reference to the system.

An **evolution** from a stage `s` is a morphism `α : s ⟶ t`. A **cosieve** on `s` is a set of
evolutions from `s` that is closed under further evolution: if `α` is in the set, so is `α ≫ β`.
An **eventuality filter** picks, at every stage, a family of cosieves. We read a cosieve in this
family as "all sufficiently late evolutions". The filter axioms say that such a family is
nonempty, closed under larger cosieves and under intersections, and never contains the empty
cosieve. A property of evolutions holds **eventually** if it holds on a cosieve of the family.

## Main declarations

* `Cosieve`, `Cosieve.top`, `Cosieve.bot`, `Cosieve.inf`: cosieves and their lattice operations.
* `EventualityFilter` (Definition 3.9), `Eventually` (Definition 3.10).
* `Eventually.and`, `Eventually.mono`, `Eventually.exists`: eventual properties behave like
  properties along a filter.
* `EventuallyAbsorbed` (Definition 3.11): a generalised state eventually factors through an
  invariant subsystem.
* `tailFilterBN` and `tailFilterNat` (Examples 3.13 and 3.18): the tail filters on the shapes
  `B ℕ` and `(ℕ, ≤)`.
* `cosieve_mem_of_le_BN`: on `B ℕ` every nonempty cosieve is a tail `{n | n ≥ N}`.
* `eventuallyAbsorbed_BN_iff` (Example 3.13): in `Type`, absorption on `B ℕ` is the classical
  statement that the orbit lies in `I` from some time on.
-/

namespace LeanInterp.FunctorialDynamics

open CategoryTheory

universe v u v' u'

variable {S : Type u} [Category.{v} S]

/-- **A cosieve on `s`** (Section 3.3 of Wang): a set of evolutions out of `s` that is closed
under further evolution. In Wang's words, it is an open set for the Alexandrov topology of the
preorder `α ⪯ α'` on `Out(s)`. -/
structure Cosieve (s : S) where
  /-- The set of evolutions in the cosieve. -/
  mem : ∀ {t : S}, (s ⟶ t) → Prop
  /-- Closed under further evolution (Equation 3.86). -/
  closed : ∀ {t u : S} {α : s ⟶ t} (β : t ⟶ u), mem α → mem (α ≫ β)

namespace Cosieve

variable {s : S}

/-- The cosieve of all evolutions out of `s`. -/
def top : Cosieve s where
  mem _ := True
  closed _ _ := trivial

/-- The empty cosieve. -/
def bot : Cosieve s where
  mem _ := False
  closed _ h := h

/-- **Intersection of two cosieves** (the paragraph after Equation 3.88): again a cosieve. -/
def inf (R R' : Cosieve s) : Cosieve s where
  mem α := R.mem α ∧ R'.mem α
  closed β h := ⟨R.closed β h.1, R'.closed β h.2⟩

/-- Inclusion of cosieves (Equation 3.88). -/
protected def Le (R R' : Cosieve s) : Prop := ∀ {t : S} (α : s ⟶ t), R.mem α → R'.mem α

instance : LE (Cosieve s) := ⟨Cosieve.Le⟩

end Cosieve

/-- **An eventuality filter** on `S` (Definition 3.9 of Wang). At every stage `s` it chooses a
family `eventual s` of cosieves on `s`, the **eventual cosieves**. -/
structure EventualityFilter (S : Type u) [Category.{v} S] where
  /-- The eventual cosieves at each stage. -/
  eventual : ∀ s : S, Set (Cosieve s)
  /-- (i) There is an eventual cosieve at every stage. -/
  nonempty : ∀ s, (eventual s).Nonempty
  /-- (ii) A cosieve that contains an eventual cosieve is eventual. -/
  superset : ∀ {s} {R R' : Cosieve s}, R ∈ eventual s → R ≤ R' → R' ∈ eventual s
  /-- (iii) The intersection of two eventual cosieves is eventual. -/
  inf_mem : ∀ {s} {R R' : Cosieve s}, R ∈ eventual s → R' ∈ eventual s → R.inf R' ∈ eventual s
  /-- (iv) The empty cosieve is not eventual. -/
  bot_not_mem : ∀ s, (Cosieve.bot : Cosieve s) ∉ eventual s

variable (E : EventualityFilter S)

/-- **A property holds eventually from `s`** (Definition 3.10 of Wang): some eventual cosieve
consists of evolutions with the property. The property `P` may depend on the target stage. -/
def Eventually {s : S} (P : ∀ {t : S}, (s ⟶ t) → Prop) : Prop :=
  ∃ R ∈ E.eventual s, ∀ {t : S} (α : s ⟶ t), R.mem α → P α

variable {E}

namespace Eventually

variable {s : S} {P Q : ∀ {t : S}, (s ⟶ t) → Prop}

/-- A property of all evolutions holds eventually. -/
theorem of_forall (h : ∀ {t} (α : s ⟶ t), P α) : Eventually E P := by
  obtain ⟨R, hR⟩ := E.nonempty s
  exact ⟨R, hR, fun α _ => h α⟩

/-- Eventual properties are closed under implication. -/
theorem mono (h : Eventually E P) (hPQ : ∀ {t} (α : s ⟶ t), P α → Q α) : Eventually E Q := by
  obtain ⟨R, hR, hP⟩ := h
  exact ⟨R, hR, fun α hα => hPQ α (hP α hα)⟩

/-- **Two eventual properties hold together eventually**, by intersecting their cosieves. -/
theorem and (hP : Eventually E P) (hQ : Eventually E Q) :
    Eventually E fun α => P α ∧ Q α := by
  obtain ⟨R, hR, hP⟩ := hP
  obtain ⟨R', hR', hQ⟩ := hQ
  exact ⟨R.inf R', E.inf_mem hR hR', fun α hα => ⟨hP α hα.1, hQ α hα.2⟩⟩

/-- **An eventual property holds somewhere.** Because the empty cosieve is not eventual, an
eventually true property is true of at least one evolution. -/
theorem exists_evolution (h : Eventually E P) : ∃ (t : S) (α : s ⟶ t), P α := by
  obtain ⟨R, hR, hP⟩ := h
  by_contra hne
  refine E.bot_not_mem s (E.superset hR fun {t} α hα => ?_)
  exact hne ⟨t, α, hP α hα⟩

end Eventually

/-! ## Eventual absorption -/

section Absorption

variable {C : Type u'} [Category.{v'} C] {X : S ⥤ C}

/-- **Eventual absorption** (Definition 3.11 of Wang). A generalised state `a : A ⟶ X s` is
eventually absorbed by an invariant subsystem `J` if, for all late enough evolutions `α : s ⟶ t`,
the evolved state `a ≫ X α` factors through the inclusion `J.incl t`. -/
def EventuallyAbsorbed (E : EventualityFilter S) (J : InvariantSubsystem X) {A : C} {s : S}
    (a : A ⟶ X.obj s) : Prop :=
  Eventually E fun {t} α => ∃ e : A ⟶ J.obj, e ≫ J.incl.app t = a ≫ X.map α

end Absorption

/-! ## Tail filters -/

/-- On the shape `B ℕ`, a cosieve that contains `n` also contains every `m ≥ n`. -/
theorem cosieve_mem_of_le_BN {R : Cosieve (SingleObj.star (Multiplicative ℕ))} {n m : ℕ}
    (hn : R.mem (evN n)) (hnm : n ≤ m) : R.mem (evN m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hnm
  exact R.closed (evN k) hn

/-- **The tail filter on `B ℕ`** (Example 3.13 of Wang). A cosieve is eventual when it contains
all evolutions `n ≥ N` for some `N`. By `cosieve_mem_of_le_BN` these are exactly the nonempty
cosieves, so this is Wang's filter `{R_N | N ∈ ℕ}` closed upward. -/
def tailFilterBN : EventualityFilter (SingleObj (Multiplicative ℕ)) where
  eventual _ := {R | ∃ N : ℕ, ∀ n ≥ N, R.mem (evN n)}
  nonempty _ := ⟨Cosieve.top, 0, fun _ _ => trivial⟩
  superset := fun ⟨N, hN⟩ hle => ⟨N, fun n hn => hle _ (hN n hn)⟩
  inf_mem := fun ⟨N, hN⟩ ⟨N', hN'⟩ =>
    ⟨max N N', fun n hn => ⟨hN n (le_trans (le_max_left _ _) hn),
      hN' n (le_trans (le_max_right _ _) hn)⟩⟩
  bot_not_mem _ := fun ⟨N, hN⟩ => hN N le_rfl

/-- **Every nonempty cosieve on `B ℕ` is eventual** (Example 3.13 of Wang). The eventual
cosieves are exactly the cosieves that contain some evolution. -/
theorem mem_tailFilterBN_iff (R : Cosieve (SingleObj.star (Multiplicative ℕ))) :
    R ∈ tailFilterBN.eventual _ ↔ ∃ n : ℕ, R.mem (evN n) := by
  refine ⟨fun ⟨N, hN⟩ => ⟨N, hN N le_rfl⟩, fun ⟨n, hn⟩ => ⟨n, fun m hm => ?_⟩⟩
  exact cosieve_mem_of_le_BN hn hm

/-- **Eventual properties on `B ℕ`.** A property of the evolutions out of `∗` holds eventually
for the tail filter exactly when it holds for all `n ≥ N`, for some `N`. -/
theorem eventually_tailFilterBN_iff
    {P : ∀ {t : SingleObj (Multiplicative ℕ)}, (SingleObj.star _ ⟶ t) → Prop} :
    Eventually tailFilterBN P ↔ ∃ N : ℕ, ∀ n ≥ N, P (evN n) := by
  constructor
  · rintro ⟨R, ⟨N, hN⟩, h⟩
    exact ⟨N, fun n hn => h (evN n) (hN n hn)⟩
  · rintro ⟨N, h⟩
    refine ⟨{ mem := fun {t} α => N ≤ Multiplicative.toAdd (α : Multiplicative ℕ)
              closed := fun {t u} {α} β hα => le_trans hα (Nat.le_add_left _ _) },
      ⟨N, fun n hn => hn⟩, fun {t} α hα => ?_⟩
    exact h (Multiplicative.toAdd (α : Multiplicative ℕ)) hα

/-- **The tail filter on `(ℕ, ≤)`** (Example 3.18 of Wang). From time `i`, a cosieve is eventual
when it contains the evolutions `i → j` for all `j ≥ N`, for some `N`. -/
def tailFilterNat : EventualityFilter ℕ where
  eventual i := {R | ∃ N : ℕ, ∀ j (h : i ≤ j), N ≤ j → R.mem (homOfLE h)}
  nonempty _ := ⟨Cosieve.top, 0, fun _ _ _ => trivial⟩
  superset := fun ⟨N, hN⟩ hle => ⟨N, fun j h hj => hle _ (hN j h hj)⟩
  inf_mem := fun ⟨N, hN⟩ ⟨N', hN'⟩ =>
    ⟨max N N', fun j h hj => ⟨hN j h (le_trans (le_max_left _ _) hj),
      hN' j h (le_trans (le_max_right _ _) hj)⟩⟩
  bot_not_mem i := fun ⟨N, hN⟩ => hN (max N i) (le_max_right _ _) (le_max_left _ _)

/-- **Example 3.13 of Wang.** In `Type`, a generalised state `a : A → X ∗` of an autonomous
system on `B ℕ` is eventually absorbed by an invariant subsystem `J` exactly when, from some time
`N` on, every point of its orbit lies in the subset `I`. -/
theorem eventuallyAbsorbed_BN_iff {X : SingleObj (Multiplicative ℕ) ⥤ Type u'}
    (J : InvariantSubsystem X) {A : Type u'} (a : A ⟶ X.obj (SingleObj.star _)) :
    EventuallyAbsorbed tailFilterBN J a ↔
      ∃ N : ℕ, ∀ n ≥ N, ∀ y : A,
        X.map (evN n) (a y) ∈ Set.range (J.incl.app (SingleObj.star _)) := by
  constructor
  · rintro ⟨R, ⟨N, hN⟩, h⟩
    refine ⟨N, fun n hn y => ?_⟩
    obtain ⟨e, he⟩ := h (evN n) (hN n hn)
    exact ⟨e y, by simpa using ConcreteCategory.congr_hom he y⟩
  · rintro ⟨N, h⟩
    refine ⟨{ mem := fun {t} α => N ≤ Multiplicative.toAdd (α : Multiplicative ℕ)
              closed := fun {t u} {α} β hα => ?_ }, ⟨N, fun n hn => hn⟩, fun {t} α hα => ?_⟩
    · exact le_trans hα (Nat.le_add_left _ _)
    · choose e he using h (Multiplicative.toAdd (α : Multiplicative ℕ)) hα
      exact ⟨TypeCat.ofHom e, by ext y; exact he y⟩

end LeanInterp.FunctorialDynamics
