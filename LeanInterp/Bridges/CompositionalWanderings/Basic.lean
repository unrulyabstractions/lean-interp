import LeanInterp.Wanderings.Interpretation
import LeanInterp.Wanderings.Metric
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Thin

/-!
# Shared tools for the bridge between Lorenz and Tull and the Wanderings paper

The bridge compares two papers.

* Lorenz and Tull, *Causal and Compositional Abstraction* (arXiv:2602.16612), formalized in
  `LeanInterp/CompositionalAbstraction`. We call it L-T.
* Rios-Sialer, *Category-Theoretic Wanderings into Interpretability*, Sections 5 to 7,
  formalized in `LeanInterp/Wanderings`.

L-T works in one category `C` of processes. Two processes are either equal or not.
Wanderings works in `Cat`, where two functors can be related by a natural transformation, a
**gap**, and Section 6 measures a gap by a **Lawvere metric**. To compare the two we turn sets
into categories in two ways.

* A **discrete** category on a set has only identity arrows. A gap between two functors into
  it exists only when the functors agree. This is L-T's world of equations.
* A **codiscrete** category on a set has exactly one arrow between any two objects. A gap
  always exists and is unique, so all the information sits in its size. Wanderings uses
  codiscrete observation categories for this reason (`LeanInterp/Wanderings/Production.lean`).

Both kinds of category are **thin**: between two objects there is at most one arrow. This file
collects what the bridge needs about thin and codiscrete categories, and two facts about
Lawvere metrics.

## Main declarations

* `codiscrete_functor_ext`: functors into a codiscrete category are equal when they agree on
  objects.
* `Interpretation.isStrict_iff_perfectTransport`: when the proxy's categories are thin, an
  interpretation is strict exactly when its transports make every square commute (Eq. 5.17).
* `LawvereMetric.Separates`: distance zero means equality.
* `LawvereMetric.discrete`: the metric that puts distinct points infinitely far apart.
* `LawvereMetric.sigma`: one metric on a disjoint union, from a metric on each part.
-/

noncomputable section

namespace CompositionalWanderings

open CategoryTheory Wanderings
open scoped ENNReal

/-! ### Functors and gaps into thin categories -/

/-- Two functors into a codiscrete category are equal when they agree on objects. There is
only one arrow between any two objects, so the action on arrows is forced. -/
theorem codiscrete_functor_ext {C : Type*} [Category C] {A : Type*} {F G : C ⥤ Codiscrete A}
    (h : ∀ c, F.obj c = G.obj c) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- Two functors into a codiscrete category are equal exactly when they agree on objects. -/
theorem codiscrete_functor_eq_iff {C : Type*} [Category C] {A : Type*} {F G : C ⥤ Codiscrete A} :
    F = G ↔ ∀ c, F.obj c = G.obj c :=
  ⟨fun h _ ↦ h ▸ rfl, codiscrete_functor_ext⟩

/-- Two functors from a discrete category into a thin category are equal when they agree on
objects. A discrete category has only identity arrows, and a thin target has at most one arrow
between two objects, so the action on arrows is forced. -/
theorem discrete_functor_ext {I : Type*} {D : Type*} [Category D] [Quiver.IsThin D]
    {F G : Discrete I ⥤ D} (h : ∀ i, F.obj i = G.obj i) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

namespace Interpretation

variable {Index : Type*} [Category Index]
  {Xt : Type*} [Category Xt] {Yt : Type*} [Category Yt] {Zt : Type*} [Category Zt]
  {Xp : Type*} [Category Xp] {Yp : Type*} [Category Yp] {Zp : Type*} [Category Zp]
  [Quiver.IsThin Xp] [Quiver.IsThin Yp] [Quiver.IsThin Zp]
  {Et : Explanation Index Xt Yt Zt} {Ep : Explanation Index Xp Yp Zp}

/-- **Strict means commuting, for thin proxies** (Equation 5.17). When the proxy's input,
observation and prediction categories have at most one arrow between two objects, every gap
is determined by its source and target. An interpretation is then strict exactly when its
transports make every square of Figure 7 commute. The gaps carry no further information. -/
theorem isStrict_iff_perfectTransport (I : Wanderings.Interpretation Et Ep) :
    I.IsStrict ↔ Wanderings.Interpretation.PerfectTransport Et Ep I.inputTransport
      I.observationTransport I.predictionTransport := by
  refine ⟨fun h ↦ h.perfectTransport, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨iX, iY, iZ, gX, gY, gM, gA, gS⟩ := I
  simp only [Wanderings.Interpretation.ofPerfectTransport, Wanderings.Interpretation.mk.injEq,
    true_and]
  exact ⟨heq_of_eq (Subsingleton.elim _ _), heq_of_eq (Subsingleton.elim _ _),
    heq_of_eq (Subsingleton.elim _ _), heq_of_eq (Subsingleton.elim _ _),
    heq_of_eq (Subsingleton.elim _ _)⟩

end Interpretation

/-! ### Lawvere metrics that separate points -/

namespace LawvereMetric

/-- A Lawvere metric **separates points** when distance zero means equality. Lawvere metrics
need not do this: footnote 41's peak distance puts distinct distributions at distance zero. -/
def Separates {α : Type*} (d : Wanderings.LawvereMetric α) : Prop :=
  ∀ a b, d.dist a b = 0 → a = b

/-- **The discrete metric**: distance `0` from a point to itself and `∞` between distinct
points. It sees only whether two points are equal. -/
def discrete (α : Type*) : Wanderings.LawvereMetric α where
  dist a b := by classical exact if a = b then 0 else ⊤
  dist_self a := by simp
  triangle a b c := by
    classical
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

/-- The discrete metric separates points. -/
theorem discrete_separates (α : Type*) : Separates (discrete α) := by
  classical
  intro a b h
  by_contra hab
  simp [discrete, hab] at h

/-- The metric of an extended metric space (for example `ℝ`) separates points. -/
theorem ofEMetric_separates (α : Type*) [EMetricSpace α] :
    Separates (Wanderings.LawvereMetric.ofEMetric α) :=
  fun _ _ h ↦ edist_eq_zero.1 h

/-- **One metric on a disjoint union.** Given a Lawvere metric on each part `B p`, measure two
points of the same part by that part's metric, and put points of different parts infinitely far
apart. -/
def sigma {P : Type*} {B : P → Type*} (d : ∀ p, Wanderings.LawvereMetric (B p)) :
    Wanderings.LawvereMetric (Σ p, B p) where
  dist x y := by classical exact if h : x.1 = y.1 then (d y.1).dist (h ▸ x.2) y.2 else ⊤
  dist_self x := by simpa using (d x.1).dist_self x.2
  triangle := by
    classical
    rintro ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩
    by_cases hpq : p = q
    · subst hpq
      by_cases hpr : p = r
      · subst hpr; simpa using (d p).triangle a b c
      · simp [hpr]
    · simp [hpq]

/-- Inside one part, the glued metric is that part's metric. -/
@[simp] theorem sigma_dist_mk {P : Type*} {B : P → Type*}
    (d : ∀ p, Wanderings.LawvereMetric (B p)) (p : P) (a b : B p) :
    (sigma d).dist ⟨p, a⟩ ⟨p, b⟩ = (d p).dist a b := by
  simp [sigma]

end LawvereMetric

end CompositionalWanderings
