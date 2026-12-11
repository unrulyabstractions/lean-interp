import Mathlib

/-!
# Dynamical systems as functors

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), Sections 2.1 and 3.1 to 3.2.

A **closed dynamical system** of shape `S` in a coefficient category `C` is a functor
`X : S ⥤ C` (Definition 2.1). The small category `S` is the abstract pattern of admissible
evolutions: its objects are stages and its morphisms are evolutions between stages. The functor
sends each stage to a state space and each evolution to a transition map. Functoriality says that
doing two evolutions in a row is the same as doing their composite.

This file defines the basic vocabulary on top of Mathlib's `CategoryTheory.Functor`.

* `Subsystem` (Definition 2.2): a family of subobjects `V s ↪ X s` closed under the evolutions.
* `InvariantSubsystem` (Definition 3.1): a subsystem whose underlying object does not depend on
  the stage. Each evolution carries the copy of `I` at one stage onto the copy at the next.
* `InvariantState` (Definition 3.2): an invariant subsystem on the terminal object.
* `StateIdent`, `EquilibriumSubsystem`, `IsEquilibrium` (Definition 3.3): equilibria, relative to
  an identification of all state spaces with one model space `M`.
* `InvariantSubsystem.fixed_singleObj`, `InvariantSubsystem.ofFixed` (Section 3.1): for a one-object
  shape `BM`, invariant subsystems are exactly the subobjects fixed by every evolution.
* `exists_unique_lift_to_limit`, `InvariantSubsystem.ofMonoToLimit` (Equations 3.25 to 3.33):
  invariant subsystems are the admissible monomorphisms into `lim X`.
* `mono_limit_cone_singleObj` (Equation 3.41): for `S = BM`, the limit `Eq(X)` is an equilibrium
  subsystem.
* `orbitClass`, `orbit_eq_iff` (Definitions 3.5 and 3.6): the object of orbits is the colimit, and
  in `Type` two states share an orbit exactly when they are linked by a zigzag of evolutions.
-/

namespace LeanInterp.FunctorialDynamics

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u v' u' w

variable {S : Type u} [Category.{v} S] {C : Type u'} [Category.{v'} C]

/-- **A closed dynamical system** of shape `S` in `C` (Definition 2.1 of Wang). It is just a
functor `S ⥤ C`. Morphisms of dynamical systems are natural transformations (Equation 2.10). -/
abbrev DynSys (S : Type u) [Category.{v} S] (C : Type u') [Category.{v'} C] := S ⥤ C

/-! ## Subsystems and invariant subsystems -/

/-- **A subsystem** of `X` (Definition 2.2 of Wang): a functor `sys` with a natural
transformation `incl : sys ⟶ X` whose components are monomorphisms. Each evolution of `X` maps
the part `sys s` into the part `sys t`. -/
structure Subsystem (X : S ⥤ C) where
  /-- The subsystem as a functor. -/
  sys : S ⥤ C
  /-- The inclusion into `X`, a natural transformation. -/
  incl : sys ⟶ X
  /-- Each component of the inclusion is a monomorphism. -/
  mono : ∀ s, Mono (incl.app s)

/-- **An invariant subsystem** of `X` (Definition 3.1 of Wang): one object `I` and monomorphisms
`ι s : I ↪ X s` that form a natural transformation out of the constant functor at `I`. Every
evolution of `X` carries the copy of `I` in `X s` onto the copy of `I` in `X t`. -/
structure InvariantSubsystem (X : S ⥤ C) where
  /-- The underlying object `I`. -/
  obj : C
  /-- The inclusions `ι s : I ⟶ X s`, as a natural transformation from the constant functor. -/
  incl : (Functor.const S).obj obj ⟶ X
  /-- Each inclusion is a monomorphism. -/
  mono : ∀ s, Mono (incl.app s)

namespace InvariantSubsystem

variable {X : S ⥤ C}

/-- **Equation (3.7).** The inclusions are compatible with every evolution:
`ι s ≫ X α = ι t`. -/
@[reassoc (attr := simp)]
theorem incl_app_map (ι : InvariantSubsystem X) {s t : S} (α : s ⟶ t) :
    ι.incl.app s ≫ X.map α = ι.incl.app t := by
  simpa using (ι.incl.naturality α).symm

/-- Build an invariant subsystem from a family of monomorphisms `ι s : I ⟶ X s` obeying
Equation (3.7). -/
def ofFamily (I : C) (ι : ∀ s, I ⟶ X.obj s) [∀ s, Mono (ι s)]
    (h : ∀ {s t : S} (α : s ⟶ t), ι s ≫ X.map α = ι t) : InvariantSubsystem X where
  obj := I
  incl := { app := ι, naturality := fun _ _ α => by simp [h α] }
  mono := inferInstance

/-- Every invariant subsystem is a subsystem: the constant functor at `I` includes into `X`. -/
def toSubsystem (ι : InvariantSubsystem X) : Subsystem X where
  sys := (Functor.const S).obj ι.obj
  incl := ι.incl
  mono := ι.mono

end InvariantSubsystem

/-- **An invariant state** (Definition 3.2 of Wang): an invariant subsystem whose underlying
object is the terminal object. It is a natural transformation `Δ 1 ⟹ X`. -/
abbrev InvariantState [HasTerminal C] (X : S ⥤ C) := (Functor.const S).obj (⊤_ C) ⟶ X

/-- Every morphism out of a terminal object is a monomorphism, so each invariant state is an
invariant subsystem. -/
def InvariantState.toInvariantSubsystem [HasTerminal C] {X : S ⥤ C} (x : InvariantState X) :
    InvariantSubsystem X where
  obj := ⊤_ C
  incl := x
  mono s := ⟨fun g h _ => by
    exact IsTerminal.hom_ext terminalIsTerminal g h⟩

/-! ## Equilibria -/

/-- **A state-space identification** (Equation 3.9 of Wang): isomorphisms `M ≅ X s` for every
stage `s`. It lets us compare states that live at different stages. -/
abbrev StateIdent (X : S ⥤ C) (M : C) := ∀ s, M ≅ X.obj s

/-- **An equilibrium subsystem** (Definition 3.3 of Wang): a monomorphism `incl : E ↪ M` such
that the transported family `θ s ∘ incl` is an invariant subsystem. In words, `E` is fixed by
every evolution once all stages are read through the identification `θ`. -/
structure EquilibriumSubsystem {X : S ⥤ C} {M : C} (θ : StateIdent X M) where
  /-- The object `E`. -/
  obj : C
  /-- The embedding `E ↪ M`. -/
  incl : obj ⟶ M
  /-- The embedding is a monomorphism. -/
  mono : Mono incl
  /-- Fixed by every evolution: `X α` takes the copy of `E` at `s` to the copy at `t`. -/
  fixed : ∀ {s t : S} (α : s ⟶ t), incl ≫ (θ s).hom ≫ X.map α = incl ≫ (θ t).hom

/-- An equilibrium subsystem gives an invariant subsystem, by transport along `θ`. -/
def EquilibriumSubsystem.toInvariantSubsystem {X : S ⥤ C} {M : C} {θ : StateIdent X M}
    (E : EquilibriumSubsystem θ) : InvariantSubsystem X :=
  have := E.mono
  InvariantSubsystem.ofFamily E.obj (fun s => E.incl ≫ (θ s).hom) (fun α => by
    simpa using E.fixed α)

/-- **An equilibrium** (Definition 3.3 of Wang): a state `x : 1 ⟶ M` such that the transported
states `θ s ∘ x` form an invariant state. -/
def IsEquilibrium [HasTerminal C] {X : S ⥤ C} {M : C} (θ : StateIdent X M) (x : ⊤_ C ⟶ M) :
    Prop :=
  ∀ {s t : S} (α : s ⟶ t), x ≫ (θ s).hom ≫ X.map α = x ≫ (θ t).hom

/-- An equilibrium determines an invariant state. -/
def IsEquilibrium.toInvariantState [HasTerminal C] {X : S ⥤ C} {M : C} {θ : StateIdent X M}
    {x : ⊤_ C ⟶ M} (h : IsEquilibrium θ x) : InvariantState X where
  app s := x ≫ (θ s).hom
  naturality _ _ α := by simpa using (h α).symm

/-! ## Systems with a single object -/

section SingleObject

variable {M : Type w} [Monoid M] {X : SingleObj M ⥤ C}

/-- **Invariant subsystems are equilibrium subsystems** (Section 3.1 of Wang, shape `BM`),
first half. Every monoid element acts trivially on an invariant subsystem of `X : BM ⥤ C`. -/
theorem InvariantSubsystem.fixed_singleObj (J : InvariantSubsystem X) (m : M) :
    J.incl.app (SingleObj.star M) ≫ X.map (show SingleObj.star M ⟶ SingleObj.star M from m) =
      J.incl.app (SingleObj.star M) :=
  J.incl_app_map _

/-- **Invariant subsystems are equilibrium subsystems**, second half. A monomorphism
`ι : I ↪ X ∗` fixed by every monoid element is an invariant subsystem of `X : BM ⥤ C`. -/
def InvariantSubsystem.ofFixed {I : C} (ι : I ⟶ X.obj (SingleObj.star M)) [Mono ι]
    (h : ∀ m : M, ι ≫ X.map (show SingleObj.star M ⟶ SingleObj.star M from m) = ι) :
    InvariantSubsystem X :=
  ofFamily I (fun _ => ι) (fun {_ _} α => h α)

/-- The invariant subsystem built from a fixed monomorphism has that monomorphism as its
component. -/
@[simp] theorem InvariantSubsystem.ofFixed_app {I : C} (ι : I ⟶ X.obj (SingleObj.star M))
    [Mono ι] (h : ∀ m : M, ι ≫ X.map (show SingleObj.star M ⟶ SingleObj.star M from m) = ι) :
    (InvariantSubsystem.ofFixed ι h).incl.app (SingleObj.star M) = ι := rfl

end SingleObject

/-! ## Limits: invariant subsystems as monomorphisms into `lim X` -/

section Limits

variable {X : S ⥤ C} [HasLimit X]

/-- **Equations (3.25) to (3.30).** An invariant subsystem factors through the limit cone, by a
unique morphism `u : I ⟶ lim X` with `u ≫ λ s = ι s`. -/
theorem exists_unique_lift_to_limit (J : InvariantSubsystem X) :
    ∃! u : J.obj ⟶ limit X, ∀ s, u ≫ limit.π X s = J.incl.app s := by
  refine ⟨limit.lift X ⟨J.obj, J.incl⟩, fun s => limit.lift_π _ _, fun u hu => ?_⟩
  exact limit.hom_ext fun s => by simp [hu s]

/-- **Equation (3.31).** If `S` has an object, the induced map `I ⟶ lim X` is a monomorphism,
because its composite with a cone leg is the monomorphism `ι s`. -/
theorem mono_lift_to_limit [Nonempty S] (J : InvariantSubsystem X) :
    Mono (limit.lift X ⟨J.obj, J.incl⟩) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have := J.mono s
  exact mono_of_mono_fac (h := J.incl.app s) (limit.lift_π ⟨J.obj, J.incl⟩ s)

/-- **Admissible monomorphisms** (Equation 3.32). A morphism `u : I ⟶ lim X` all of whose
composites `u ≫ λ s` are monomorphisms gives an invariant subsystem. -/
def InvariantSubsystem.ofMonoToLimit {I : C} (u : I ⟶ limit X) [∀ s, Mono (u ≫ limit.π X s)] :
    InvariantSubsystem X :=
  InvariantSubsystem.ofFamily I (fun s => u ≫ limit.π X s) (fun α => by simp)

/-- The invariant subsystem of an admissible monomorphism lifts back to that monomorphism, so
the two descriptions of an invariant subsystem agree (Equation 3.31 and the sentence after
Equation 3.32). -/
theorem ofMonoToLimit_lift {I : C} (u : I ⟶ limit X) [∀ s, Mono (u ≫ limit.π X s)] :
    limit.lift X ⟨I, (InvariantSubsystem.ofMonoToLimit u).incl⟩ = u :=
  limit.hom_ext fun s => by simp [InvariantSubsystem.ofMonoToLimit, InvariantSubsystem.ofFamily]

/-- **Equation (3.41).** For a monoid `M`, the cone leg `λ : lim X ⟶ X ∗` of `X : BM ⥤ C` is a
monomorphism. Hence `Eq(X) := lim X` is an equilibrium subsystem whenever it exists. -/
theorem mono_limit_cone_singleObj {M : Type w} [Monoid M] {X : SingleObj M ⥤ C}
    [HasLimit X] : Mono (limit.π X (SingleObj.star M)) :=
  ⟨fun r r' h => limit.hom_ext fun s => by
    have : s = SingleObj.star M := rfl
    subst this
    exact h⟩

end Limits

/-! ## Orbits -/

section Orbits

/-- **The object of orbits** `Orb(X) := colim X` (Definition 3.5 of Wang). -/
abbrev Orb (X : S ⥤ C) [HasColimit X] : C := colimit X

variable {X : S ⥤ C} [HasColimit X]

/-- **The orbit class** of a generalised state `a : A ⟶ X s` (Definition 3.6): the composite
with the universal cocone. -/
def orbitClass {A : C} {s : S} (a : A ⟶ X.obj s) : A ⟶ Orb X :=
  a ≫ colimit.ι X s

/-- **Equation (3.63).** A state and its evolved state have the same orbit class. -/
theorem orbitClass_map {A : C} {s t : S} (a : A ⟶ X.obj s) (α : s ⟶ t) :
    orbitClass (a ≫ X.map α) = orbitClass a := by
  simp [orbitClass]

end Orbits

/-- **Orbits in `Type` (Equation 3.76 of Wang).** Two states have the same orbit exactly when
they are linked by a finite zigzag of evolutions `(s, x) ∼ (t, X α x)`. For the shape `BM` this
is the equivalence relation generated by `x ∼ φ m x` (Equation 3.71), and for `(ℕ, ≤)` it is the
relation of Equation (3.76). -/
theorem orbit_eq_iff {X : S ⥤ Type u'} [HasColimit X] {s t : S} (x : X.obj s) (y : X.obj t) :
    colimit.ι X s x = colimit.ι X t y ↔ Relation.EqvGen X.ColimitTypeRel ⟨s, x⟩ ⟨t, y⟩ := by
  refine ⟨Types.colimit_eq, fun h => ?_⟩
  suffices H : ∀ p q : Σ s, X.obj s, Relation.EqvGen X.ColimitTypeRel p q →
      colimit.ι X p.1 p.2 = colimit.ι X q.1 q.2 from H _ _ h
  intro p q hpq
  induction hpq with
  | rel p q hr => obtain ⟨α, hα⟩ := hr; exact Types.colimit_sound α hα.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end

end LeanInterp.FunctorialDynamics
