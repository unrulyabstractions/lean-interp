import LeanInterp.Common.LawvereMetric
import LeanInterp.Common.Information
import Mathlib.CategoryTheory.Functor.Category

/-!
# Sizes of gaps: Lawvere metric spaces (Section 6, "Observational Faithfulness")

A bare category gives a 2-cell no size. To say how far an interpretation is from perfect,
the paper asks the proxy's observation category to carry a **Lawvere metric**: a distance
`d(y, y')` with `d(y, y) = 0` and the triangle inequality, where symmetry is optional.

The size of a gap `φ : 𝔽 ⇒ 𝔾` between two functors into such a category is then
`‖φ‖ = sup_i d(𝔽 i, 𝔾 i)`.

We take distances in `ℝ≥0∞` (the extended non-negative reals). Suprema then always exist,
and an infinite distance is allowed, as in Lawvere's original definition.

The Lawvere metric itself, and the information measures this section discusses, are shared
with the formalization of Bradley and Vigneaux. They live in `LeanInterp/Common/`.
`Wanderings.LawvereMetric` is an abbreviation of `LeanInterp.LawvereMetric`, and the old names
below are aliases of the shared ones.

Main declarations:

* `LawvereMetric`, `LawvereMetric.ofEMetric`: Lawvere metrics, and every extended
  pseudometric as one (shared, from `LeanInterp.LawvereMetric`).
* `LawvereMetric.supDist`, `LawvereMetric.gapSize`: the size `‖φ‖` of a gap.
* `LawvereMetric.gapSize_self`, `LawvereMetric.gapSize_triangle`,
  `LawvereMetric.gapSize_comp_le`: the size is zero on equal functors, obeys the triangle
  inequality, and grows at most by the Lipschitz constant under a functor.
* `LawvereMetric.comap`, `LawvereMetric.comap_supDist`: footnote 41. A distance computed
  through a map `g` is the same as transporting observations through `g` first.
* `logRatioDistance`, `negLog_internalHom`: the distance on semantic copresheaves that the
  paper reads off Equation 4.2 through `-log` (shared).
* `klDiv`, `klDiv_not_triangle`: KL divergence has no triangle inequality (shared).
* `totalVariation`: total variation is a Lawvere metric.
-/

noncomputable section

namespace Wanderings

open CategoryTheory
open scoped ENNReal

/-- **A Lawvere metric** on a type `α` (Section 6, citing Lawvere). A distance with values in
`[0, ∞]`, zero from a point to itself, and satisfying the triangle inequality. It need not
be symmetric, and distinct points may be at distance zero. This is the shared
`LeanInterp.LawvereMetric`. -/
abbrev LawvereMetric (α : Type*) := LeanInterp.LawvereMetric α

namespace LawvereMetric

/-! ### The shared API, under its old names

Each name below is the shared `LeanInterp.LawvereMetric` one. We restate the ones that are used
with dot notation (`d.supDist`), because Lean's dot notation needs the argument `d` to have
the type `Wanderings.LawvereMetric` literally. Each restated lemma is proved by the shared one. -/

export LeanInterp.LawvereMetric (ofEMetric IsLipschitz)

variable {α β : Type*}

/-- **Pulling a distance back along a map** (footnote 41). Measure the distance between `a`
and `b` by the distance between `g a` and `g b`. Anything `g` merges is at distance zero.
It is the shared `LeanInterp.LawvereMetric.comap` (`comap_eq_shared`); we spell out its body so
that unfolding it gives the distance directly, as before the move. -/
def comap (d : LawvereMetric β) (g : α → β) : LawvereMetric α where
  dist a b := d.dist (g a) (g b)
  dist_self a := d.dist_self (g a)
  triangle a b c := d.triangle (g a) (g b) (g c)

/-- `comap` is the shared `LeanInterp.LawvereMetric.comap`. -/
theorem comap_eq_shared (d : LawvereMetric β) (g : α → β) :
    d.comap g = LeanInterp.LawvereMetric.comap d g := rfl

variable (d : LawvereMetric α) {ι : Type*}

/-- The largest distance between two families of points indexed by the same cases:
`sup_i d(f i, g i)`. It is the shared `LeanInterp.LawvereMetric.supDist` (`supDist_eq_shared`);
we spell out its body so that unfolding it gives the supremum directly, as before the move. -/
def supDist (f g : ι → α) : ℝ≥0∞ := ⨆ i, d.dist (f i) (g i)

/-- `supDist` is the shared `LeanInterp.LawvereMetric.supDist`. -/
theorem supDist_eq_shared (f g : ι → α) :
    d.supDist f g = LeanInterp.LawvereMetric.supDist d f g := rfl

/-- Each pointwise distance is at most the supremum distance. -/
lemma dist_le_supDist (f g : ι → α) (i : ι) : d.dist (f i) (g i) ≤ d.supDist f g :=
  LeanInterp.LawvereMetric.dist_le_supDist d f g i

/-- The supremum distance is at most `ε` exactly when every pointwise distance is. -/
lemma supDist_le_iff {f g : ι → α} {ε : ℝ≥0∞} :
    d.supDist f g ≤ ε ↔ ∀ i, d.dist (f i) (g i) ≤ ε :=
  LeanInterp.LawvereMetric.supDist_le_iff d

/-- A family is at supremum distance zero from itself. -/
@[simp] lemma supDist_self (f : ι → α) : d.supDist f f = 0 :=
  LeanInterp.LawvereMetric.supDist_self d f

/-- The supremum distance obeys the triangle inequality. -/
lemma supDist_triangle (f g h : ι → α) : d.supDist f h ≤ d.supDist f g + d.supDist g h :=
  LeanInterp.LawvereMetric.supDist_triangle d f g h

/-- Looking at fewer cases can only shrink the supremum distance. -/
lemma supDist_comp_le {κ : Type*} (r : κ → ι) (f g : ι → α) :
    d.supDist (f ∘ r) (g ∘ r) ≤ d.supDist f g :=
  LeanInterp.LawvereMetric.supDist_comp_le d r f g

/-- An `L`-Lipschitz map stretches the supremum distance by at most `L`. -/
lemma supDist_map_le {d₂ : LawvereMetric β} {L : ℝ≥0∞} {J : α → β}
    (hJ : IsLipschitz d d₂ L J) (f g : ι → α) :
    d₂.supDist (J ∘ f) (J ∘ g) ≤ L * d.supDist f g :=
  LeanInterp.LawvereMetric.supDist_map_le d hJ f g

/-- **Footnote 41, precisely.** A distance computed through `g` sees exactly what
transporting the observations through `g` sees. So choosing such a distance has "the
equivalent effect of doing an `𝘐𝕐^lossy` transformation". -/
lemma comap_supDist {γ : Type*} (d : LawvereMetric γ) (g : α → γ) (f f' : ι → α) :
    (d.comap g).supDist f f' = d.supDist (g ∘ f) (g ∘ f') := rfl

/-! ### The size of a gap -/

variable {Index : Type*} [Category Index] {Obs : Type*} [Category Obs]

/-- **The size of a gap** `‖φ‖` (Section 6, "Observational Faithfulness"). For a 2-cell
`φ : 𝔽 ⇒ 𝔾` between functors into an observation category with a Lawvere metric `d` on its
objects, the paper sets `‖φ‖ = sup_i d(𝔽 i, 𝔾 i)`.

Note that this depends only on the two functors `𝔽` and `𝔾`, not on the components of `φ`.
We therefore define it on the pair of functors. -/
def gapSize (d : LawvereMetric Obs) (F G : Index ⥤ Obs) : ℝ≥0∞ := d.supDist F.obj G.obj

/-- The size of the gap of a 2-cell `φ : 𝔽 ⇒ 𝔾`. As the paper defines it, it ignores `φ`. -/
def size (d : LawvereMetric Obs) {F G : Index ⥤ Obs} (_φ : F ⟶ G) : ℝ≥0∞ := d.gapSize F G

/-- **Section 5, after Equation 5.17.** "With perfect observational transport, any
`‖φ‖ = 0`." When the two functors are equal the size is zero. -/
@[simp] theorem gapSize_self (d : LawvereMetric Obs) (F : Index ⥤ Obs) : d.gapSize F F = 0 :=
  d.supDist_self _

/-- Equal functors have a gap of size zero (Equation 5.17: with perfect transport every
`‖φ∙‖ = 0`). -/
theorem gapSize_eq_zero_of_eq (d : LawvereMetric Obs) {F G : Index ⥤ Obs} (h : F = G) :
    d.gapSize F G = 0 := by
  subst h; exact d.gapSize_self F

/-- Sizes of gaps obey the triangle inequality. -/
theorem gapSize_triangle (d : LawvereMetric Obs) (F G H : Index ⥤ Obs) :
    d.gapSize F H ≤ d.gapSize F G + d.gapSize G H :=
  d.supDist_triangle _ _ _

/-- Restricting to fewer cases along `ι : 𝒦 → ℐ` can only shrink a gap. -/
theorem gapSize_restrict_le {K : Type*} [Category K] (d : LawvereMetric Obs) (ι : K ⥤ Index)
    (F G : Index ⥤ Obs) : d.gapSize (ι ⋙ F) (ι ⋙ G) ≤ d.gapSize F G :=
  d.supDist_comp_le ι.obj F.obj G.obj

/-- A functor that is `L`-Lipschitz on objects stretches a gap by at most `L`. -/
theorem gapSize_comp_le {Obs' : Type*} [Category Obs'] (d : LawvereMetric Obs)
    {d' : LawvereMetric Obs'} {L : ℝ≥0∞} (J : Obs ⥤ Obs') (hJ : IsLipschitz d d' L J.obj)
    (F G : Index ⥤ Obs) : d'.gapSize (F ⋙ J) (G ⋙ J) ≤ L * d.gapSize F G :=
  d.supDist_map_le hJ F.obj G.obj

end LawvereMetric

/-! ### The log-ratio distance on semantic copresheaves (Equation 4.2 through `-log`)

`internalHom` is the internal hom of `[0, 1]` (Equation 4.3). `negLog_internalHom` shows that
`-log` turns it into a truncated difference. `logRatioDistance` is the resulting distance on
`[0, ∞]`-valued functions. All three are shared, from `LeanInterp/Common/LawvereMetric.lean`. -/

export LeanInterp (internalHom negLog_internalHom logRatioDistance)

/-! ### KL divergence is not a distance; total variation is

`klDiv`, `IsProbabilityVector` and `klDiv_not_triangle` ("KL divergence has no triangle
inequality", Section 6) are shared, from `LeanInterp/Common/Information.lean`. -/

export LeanInterp (klDiv IsProbabilityVector klDiv_not_triangle)

/-- **Total variation distance** `TV(p, q) = ½ Σ_a |p(a) - q(a)|` (Section 6). Unlike KL,
it satisfies the triangle inequality, so it can serve as the distance `d`. The numbers come
from `LeanInterp.totalVariationDist`. -/
def totalVariation (A : Type*) [Fintype A] : LawvereMetric (A → ℝ) where
  dist p q := ENNReal.ofReal (LeanInterp.totalVariationDist p q)
  dist_self p := by simp
  triangle p q r := by
    rw [← ENNReal.ofReal_add (LeanInterp.totalVariationDist_nonneg p q)
      (LeanInterp.totalVariationDist_nonneg q r)]
    exact ENNReal.ofReal_le_ofReal (LeanInterp.totalVariationDist_triangle p q r)

/-- Total variation is symmetric and separates distributions. So it is a genuine extended
metric, through `LeanInterp.LawvereMetric.toEMetricSpace`. -/
theorem totalVariation_isSymmetric_isSeparated (A : Type*) [Fintype A] :
    (totalVariation A).IsSymmetric ∧ (totalVariation A).IsSeparated := by
  refine ⟨fun p q => by simp only [totalVariation, LeanInterp.totalVariationDist_comm],
    fun p q h => ?_⟩
  have hzero := ENNReal.ofReal_eq_zero.1 h
  exact (LeanInterp.totalVariationDist_eq_zero_iff p q).1
    (le_antisymm hzero (LeanInterp.totalVariationDist_nonneg p q))

/-- **Footnote 41.** The peak distance `D_max(p, q) = |max p - max q|` is a distance pulled
back along `p ↦ max p`. Two different distributions with the same peak probability are at
distance zero: here `(0.6, 0.4)` and `(0.4, 0.6)`. -/
example :
    let peak : (Fin 2 → ℝ) → ℝ := fun p => max (p 0) (p 1)
    let dMax := (LawvereMetric.ofEMetric ℝ).comap peak
    ![(0.6 : ℝ), 0.4] ≠ ![0.4, 0.6] ∧ dMax.dist ![0.6, 0.4] ![0.4, 0.6] = 0 := by
  refine ⟨fun h => by have := congrFun h 0; norm_num at this, ?_⟩
  simp [max_comm]

end Wanderings

end
