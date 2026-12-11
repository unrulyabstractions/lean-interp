import LeanInterp.FunctorialDynamics.Convergence

/-!
# A categorical Lyapunov principle

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), Section 4.

Classical Lyapunov theory proves that an equilibrium is stable without solving the dynamics. It
finds a function `L ≥ 0` that vanishes at the equilibrium and does not increase along motion.
The sublevel sets `{L < ε}` are then preserved by the motion. Wang observes that stability only
uses these sublevel neighbourhoods, and separates two steps.

1. **Stability from a basis** (Section 4.1). An invariant subsystem is **Lyapunov stable**
   (Definition 4.1) if every neighbourhood `U` contains a tighter neighbourhood `V` whose
   evolutions stay inside `U`. A **Lyapunov basis** (Definition 4.3) is a basis of the
   neighbourhood filter made of **forward invariant** neighbourhoods (Definition 4.2). Lemma 4.4
   says that a Lyapunov basis gives stability.
2. **A basis from a function** (Section 4.2). A **measurement datum** (Definition 4.5) is the
   categorical version of the target `ℝ≥0`: an object `R`, a zero, sublevel subobjects of `R`,
   and an order on maps into `R`. A **categorical Lyapunov function** (Definition 4.7) is a
   family `L s : X s ⟶ R` that vanishes on the invariant subsystem, does not increase along
   evolutions, and has sublevel neighbourhoods that form a basis. Theorem 4.9 says the sublevel
   neighbourhoods form a Lyapunov basis.

Section 4.3 adds **Lyapunov decay** (Definition 4.10): the measurement of the evolved state
eventually lies in every sublevel. Theorem 4.11 says that decay implies convergence.

## Main declarations

* `LyapunovStable`, `StagewiseNbhd.ForwardInvariant`, `LyapunovBasis`, `lyapunovStable_of_basis`
  (Lemma 4.4).
* `StagewiseNbhd.ForwardInvariant.toSubsystem` (Equation 4.12): a forward invariant neighbourhood
  is a subsystem.
* `MeasurementDatum` (Definition 4.5), `LyapunovData`, `LyapunovFunction` (Definition 4.7).
* `LyapunovData.sublevel` (Remark 4.8): the sublevel neighbourhoods.
* `LyapunovFunction.lyapunovBasis`, `LyapunovFunction.stable` (Theorem 4.9).
* `HasLyapunovDecay` (Definition 4.10), `converges_of_lyapunovDecay` (Theorem 4.11).
-/

namespace LeanInterp.FunctorialDynamics

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u v' u' w

variable {S : Type u} [Category.{v} S] {C : Type u'} [Category.{v'} C] {X : S ⥤ C}
  {J : InvariantSubsystem X}

/-! ## Stability and Lyapunov bases -/

/-- **Lyapunov stability** (Definition 4.1 of Wang). For every neighbourhood `U` in the filter
there is a tighter neighbourhood `V` in the filter such that every evolution `α : s ⟶ t` carries
`V s` into `U t`. -/
def LyapunovStable (N : NbhdFilter J) : Prop :=
  ∀ U ∈ N.sets, ∃ V ∈ N.sets, V ≤ U ∧
    ∀ {s t : S} (α : s ⟶ t), (U.sub t).Factors ((V.sub s).arrow ≫ X.map α)

/-- **A forward invariant neighbourhood** (Definition 4.2 of Wang): every evolution carries the
neighbourhood at its source stage into the neighbourhood at its target stage. -/
def StagewiseNbhd.ForwardInvariant (U : StagewiseNbhd J) : Prop :=
  ∀ {s t : S} (α : s ⟶ t), (U.sub t).Factors ((U.sub s).arrow ≫ X.map α)

/-- **A Lyapunov basis** for a neighbourhood filter (Definition 4.3 of Wang): a set of forward
invariant neighbourhoods in the filter such that every neighbourhood of the filter contains one
of them. -/
structure LyapunovBasis (N : NbhdFilter J) where
  /-- The neighbourhoods of the basis. -/
  basis : Set (StagewiseNbhd J)
  /-- The basis lies in the filter. -/
  subset : basis ⊆ N.sets
  /-- (i) Every member of the basis is forward invariant. -/
  forward : ∀ V ∈ basis, V.ForwardInvariant
  /-- (ii) The basis is cofinal: every neighbourhood contains a member of the basis. -/
  cofinal : ∀ U ∈ N.sets, ∃ V ∈ basis, V ≤ U

/-- **Lemma 4.4 of Wang.** If an invariant subsystem has a Lyapunov basis, it is Lyapunov
stable. -/
theorem lyapunovStable_of_basis {N : NbhdFilter J} (B : LyapunovBasis N) : LyapunovStable N := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := B.cofinal U hU
  refine ⟨V, B.subset hV, hVU, fun {s t} α => ?_⟩
  exact Subobject.factors_of_le _ (hVU t) (B.forward V hV α)

namespace StagewiseNbhd.ForwardInvariant

variable {U : StagewiseNbhd J}

/-- **Equation (4.12) of Wang.** A forward invariant neighbourhood is a subsystem of `X`. The
functor sends a stage `s` to the object `U s` and an evolution to the unique map that commutes
with the inclusions. -/
def toSubsystem (h : U.ForwardInvariant) : Subsystem X where
  sys :=
    { obj := fun s => ((U.sub s : Subobject (X.obj s)) : C)
      map := fun {s t} α => (U.sub t).factorThru ((U.sub s).arrow ≫ X.map α) (h α)
      map_id := fun s => by
        rw [← cancel_mono (U.sub s).arrow]
        simp
      map_comp := fun {r s t} α β => by
        rw [← cancel_mono (U.sub t).arrow]
        simp }
  incl := { app := fun s => (U.sub s).arrow, naturality := fun {s t} α => by simp }
  mono := fun s => inferInstance

end StagewiseNbhd.ForwardInvariant

/-! ## Lyapunov functions -/

/-- **A Lyapunov measurement datum** (Definition 4.5 of Wang), the categorical replacement for
the target `ℝ≥0` of a classical Lyapunov function. It has a measurement object `R`, a zero
`1 ⟶ R`, a family of sublevel subobjects `level l ↪ R` of zero, and for every `Y` an order on
maps `Y ⟶ R` that precomposition preserves. -/
structure MeasurementDatum (C : Type u') [Category.{v'} C] [HasTerminal C] where
  /-- The measurement object `R`. -/
  R : C
  /-- The zero value `0 : 1 ⟶ R`. -/
  zero : ⊤_ C ⟶ R
  /-- The index type `Λ` of the sublevel neighbourhoods of zero. -/
  Index : Type w
  /-- The sublevel subobjects `R_λ ↪ R`. -/
  level : Index → Subobject R
  /-- The order on measurements `Y ⟶ R`. -/
  le : ∀ {Y : C}, (Y ⟶ R) → (Y ⟶ R) → Prop
  /-- The order is reflexive. -/
  le_refl : ∀ {Y : C} (h : Y ⟶ R), le h h
  /-- The order is transitive. -/
  le_trans : ∀ {Y : C} {h k m : Y ⟶ R}, le h k → le k m → le h m
  /-- Precomposition preserves the order (Equation 4.32). -/
  le_comp : ∀ {Y Z : C} (f : Z ⟶ Y) {h k : Y ⟶ R}, le h k → le (f ≫ h) (f ≫ k)
  /-- Zero lies in every sublevel. -/
  zero_mem : ∀ l, (level l).Factors zero
  /-- Every sublevel is downward closed for the order. -/
  downward : ∀ (l : Index) {Y : C} {h k : Y ⟶ R}, le h k → (level l).Factors k →
    (level l).Factors h

/-- **The data of a Lyapunov function without the basis condition**: a measurement
`L s : X s ⟶ R` for every stage that vanishes on the invariant subsystem (Equation 4.35) and does
not increase along evolutions (Equation 4.36). -/
structure LyapunovData [HasTerminal C] (D : MeasurementDatum C)
    (J : InvariantSubsystem X) where
  /-- The measurement at each stage. -/
  L : ∀ s, X.obj s ⟶ D.R
  /-- (i) `L` vanishes on the invariant subsystem. -/
  vanishes : ∀ s, J.incl.app s ≫ L s = terminal.from J.obj ≫ D.zero
  /-- (ii) `L` does not increase along evolutions. -/
  nonincreasing : ∀ {s t : S} (α : s ⟶ t), D.le (X.map α ≫ L t) (L s)

section Sublevel

variable [HasTerminal C] [HasPullbacks C] {D : MeasurementDatum C}
  (F : LyapunovData D J)

/-- **The sublevel subobject** `U^λ_s = X s ×_R R_λ` (Equation 4.37 of Wang): the pullback of the
sublevel `R_λ ↪ R` along `L s`. -/
def LyapunovData.sublevelSub (l : D.Index) (s : S) : Subobject (X.obj s) :=
  Subobject.mk (pullback.fst (F.L s) (D.level l).arrow)

/-- **A morphism factors through a sublevel exactly when its measurement lies in the level.** This
is the universal property of the pullback. -/
theorem LyapunovData.factors_sublevelSub_iff (l : D.Index) (s : S) {A : C} (g : A ⟶ X.obj s) :
    (F.sublevelSub l s).Factors g ↔ (D.level l).Factors (g ≫ F.L s) := by
  rw [LyapunovData.sublevelSub, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨u, hu⟩
    let u' : A ⟶ pullback (F.L s) (D.level l).arrow := u
    have hu' : u' ≫ pullback.fst _ _ = g := hu
    have h := Subobject.factors_comp_arrow (P := D.level l) (u' ≫ pullback.snd _ _)
    rw [← hu', Category.assoc, pullback.condition, ← Category.assoc]
    exact h
  · intro h
    refine ⟨pullback.lift g ((D.level l).factorThru _ h) ?_, pullback.lift_fst _ _ _⟩
    simp

/-- **Remark 4.8 of Wang: the sublevels are neighbourhoods.** Because `L` vanishes on `J` and
zero lies in every sublevel, the inclusion of `J` factors through each sublevel. -/
def LyapunovData.sublevel (l : D.Index) : StagewiseNbhd J where
  sub := F.sublevelSub l
  contains s := by
    rw [F.factors_sublevelSub_iff, F.vanishes s]
    exact Subobject.factors_of_factors_right _ (D.zero_mem l)

/-- **Sublevels are monotone in the level.** If `R_l ≤ R_l'` as subobjects of `R`, the sublevel
neighbourhood of `l` is tighter than that of `l'`. -/
theorem LyapunovData.sublevel_mono {l l' : D.Index} (h : D.level l ≤ D.level l') :
    F.sublevel l ≤ F.sublevel l' := by
  intro s
  refine Subobject.le_of_factors ?_
  refine (F.factors_sublevelSub_iff l' s _).2 ?_
  have h1 := (F.factors_sublevelSub_iff l s _).1 (Subobject.factors_self (F.sublevelSub l s))
  exact Subobject.factors_of_le _ h h1

/-- **A categorical Lyapunov function** (Definition 4.7 of Wang). It is Lyapunov data whose
sublevel neighbourhoods lie in the neighbourhood filter `N` and form a basis for it. -/
structure LyapunovFunction (D : MeasurementDatum C) (J : InvariantSubsystem X)
    (N : NbhdFilter J) extends LyapunovData D J where
  /-- (iii) The sublevel neighbourhoods belong to the filter. -/
  sublevel_mem : ∀ l, toLyapunovData.sublevel l ∈ N.sets
  /-- (iii) The sublevel neighbourhoods are a basis of the filter. -/
  basis : ∀ U ∈ N.sets, ∃ l, toLyapunovData.sublevel l ≤ U

/-- **The neighbourhood filter generated by the sublevels** (as in Examples 4.12 and 4.13 of
Wang): all neighbourhoods that contain some sublevel neighbourhood. It is a filter when the levels
are directed: any two levels contain a common smaller level. -/
def LyapunovData.generatedFilter [Nonempty D.Index]
    (hdir : ∀ l l' : D.Index, ∃ l'', D.level l'' ≤ D.level l ∧ D.level l'' ≤ D.level l') :
    NbhdFilter J where
  sets := {U | ∃ l, F.sublevel l ≤ U}
  nonempty := by
    obtain ⟨l⟩ := ‹Nonempty D.Index›
    exact ⟨F.sublevel l, l, show F.sublevel l ≤ F.sublevel l from le_rfl⟩
  upward := fun ⟨l, hl⟩ hUV => ⟨l, le_trans hl hUV⟩
  directed := by
    rintro U V ⟨l, hl⟩ ⟨l', hl'⟩
    obtain ⟨l'', h1, h2⟩ := hdir l l'
    exact ⟨F.sublevel l'', ⟨l'', show F.sublevel l'' ≤ F.sublevel l'' from le_rfl⟩,
      le_trans (F.sublevel_mono h1) hl, le_trans (F.sublevel_mono h2) hl'⟩

/-- **A categorical Lyapunov function from Lyapunov data and directed levels.** Over the filter
generated by the sublevels, the data satisfies the basis condition of Definition 4.7 by
construction. -/
def LyapunovData.toFunction [Nonempty D.Index]
    (hdir : ∀ l l' : D.Index, ∃ l'', D.level l'' ≤ D.level l ∧ D.level l'' ≤ D.level l') :
    LyapunovFunction D J (F.generatedFilter hdir) where
  toLyapunovData := F
  sublevel_mem l := ⟨l, show F.sublevel l ≤ F.sublevel l from le_rfl⟩
  basis _ hU := hU

end Sublevel

section Theorems

variable [HasTerminal C] [HasPullbacks C] {D : MeasurementDatum C}
  {N : NbhdFilter J} (F : LyapunovFunction D J N)

/-- **The sublevel neighbourhoods are forward invariant** (the main step of Theorem 4.9). If
`x` has measurement in `R_λ` at stage `s`, an evolution does not increase that measurement, so
the evolved state still has measurement in `R_λ`. -/
theorem LyapunovData.sublevel_forwardInvariant (G : LyapunovData D J) (l : D.Index) :
    (G.sublevel l).ForwardInvariant := by
  intro s t α
  refine (G.factors_sublevelSub_iff l t _).2 ?_
  have hs : (D.level l).Factors ((G.sublevelSub l s).arrow ≫ G.L s) :=
    (G.factors_sublevelSub_iff l s _).1 (Subobject.factors_self _)
  have hle : D.le (((G.sublevelSub l s).arrow ≫ X.map α) ≫ G.L t)
      ((G.sublevelSub l s).arrow ≫ G.L s) := by
    rw [Category.assoc]
    exact D.le_comp _ (G.nonincreasing α)
  exact D.downward l hle hs

/-- **Theorem 4.9 of Wang.** The sublevel neighbourhoods of a categorical Lyapunov function form a
Lyapunov basis of the neighbourhood filter. -/
def LyapunovFunction.lyapunovBasis : LyapunovBasis N where
  basis := Set.range F.toLyapunovData.sublevel
  subset := by
    rintro _ ⟨l, rfl⟩
    exact F.sublevel_mem l
  forward := by
    rintro _ ⟨l, rfl⟩
    exact F.toLyapunovData.sublevel_forwardInvariant l
  cofinal := fun U hU => by
    obtain ⟨l, hl⟩ := F.basis U hU
    exact ⟨_, ⟨l, rfl⟩, hl⟩

/-- **Theorem 4.9 of Wang, stability.** A categorical Lyapunov function makes the invariant
subsystem Lyapunov stable (by Lemma 4.4). -/
theorem LyapunovFunction.stable (F : LyapunovFunction D J N) : LyapunovStable N :=
  lyapunovStable_of_basis F.lyapunovBasis

/-! ## Lyapunov decay and convergence -/

/-- **Lyapunov decay** (Definition 4.10 of Wang). A generalised state `a : A ⟶ X s` has decay
toward `J` if, for every level `l`, its measurement `a ≫ X α ≫ L t` eventually factors through
`R_l ↪ R`. -/
def HasLyapunovDecay (E : EventualityFilter S) {A : C} {s : S} (a : A ⟶ X.obj s) : Prop :=
  ∀ l : D.Index, Eventually E fun {t} α => (D.level l).Factors (a ≫ X.map α ≫ F.L t)

variable {E : EventualityFilter S}

/-- **Theorem 4.11 of Wang (Lyapunov convergence criterion).** A generalised state with Lyapunov
decay toward `J` converges to `J`. -/
theorem converges_of_lyapunovDecay {A : C} {s : S} {a : A ⟶ X.obj s}
    (h : HasLyapunovDecay F E a) : Converges E N a := by
  intro U hU
  obtain ⟨l, hl⟩ := F.basis U hU
  refine Eventually.mono (h l) fun {t} α hα => ?_
  have hsub : (F.toLyapunovData.sublevel l).sub t ≤ U.sub t := hl t
  refine Subobject.factors_of_le _ hsub ?_
  exact (F.toLyapunovData.factors_sublevelSub_iff l t _).2 (by simpa using hα)

end Theorems

end

end LeanInterp.FunctorialDynamics
