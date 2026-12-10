import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Inv
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sizes of gaps: Lawvere metric spaces (Section 6, "Observational Faithfulness")

A bare category gives a 2-cell no size. To say how far an interpretation is from perfect,
the paper asks the proxy's observation category to carry a **Lawvere metric**: a distance
`d(y, y')` with `d(y, y) = 0` and the triangle inequality, where symmetry is optional.

The size of a gap `φ : 𝔽 ⇒ 𝔾` between two functors into such a category is then
`‖φ‖ = sup_i d(𝔽 i, 𝔾 i)`.

We take distances in `ℝ≥0∞` (the extended non-negative reals). Suprema then always exist,
and an infinite distance is allowed, as in Lawvere's original definition.

Main declarations:

* `LawvereMetric`, `LawvereMetric.ofEMetric`: Lawvere metrics, and every extended
  pseudometric as one.
* `LawvereMetric.supDist`, `LawvereMetric.gapSize`: the size `‖φ‖` of a gap.
* `LawvereMetric.gapSize_self`, `LawvereMetric.gapSize_triangle`,
  `LawvereMetric.gapSize_comp_le`: the size is zero on equal functors, obeys the triangle
  inequality, and grows at most by the Lipschitz constant under a functor.
* `LawvereMetric.comap`, `LawvereMetric.comap_supDist`: footnote 41. A distance computed
  through a map `g` is the same as transporting observations through `g` first.
* `logRatioDistance`, `negLog_internalHom`: the distance on semantic copresheaves that the
  paper reads off Equation 4.2 through `-log`.
* `klDiv`, `klDiv_not_triangle`: KL divergence has no triangle inequality.
* `totalVariation`: total variation is a Lawvere metric.
-/

noncomputable section

namespace Wanderings

open CategoryTheory
open scoped ENNReal

/-- **A Lawvere metric** on a type `α` (Section 6, citing Lawvere). A distance with values in
`[0, ∞]`, zero from a point to itself, and satisfying the triangle inequality. It need not
be symmetric, and distinct points may be at distance zero. -/
structure LawvereMetric (α : Type*) where
  /-- The distance `d(a, b)` from `a` to `b`. -/
  dist : α → α → ℝ≥0∞
  /-- `d(a, a) = 0`. -/
  dist_self : ∀ a, dist a a = 0
  /-- The triangle inequality `d(a, c) ≤ d(a, b) + d(b, c)`. -/
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c

namespace LawvereMetric

variable {α β : Type*}

/-- Every extended pseudometric space (for example every metric space) is a Lawvere metric
space. -/
def ofEMetric (α : Type*) [PseudoEMetricSpace α] : LawvereMetric α where
  dist := edist
  dist_self := edist_self
  triangle := edist_triangle

/-- **Pulling a distance back along a map** (footnote 41). Measure the distance between `a`
and `b` by the distance between `g a` and `g b`. Anything `g` merges is at distance zero. -/
def comap (d : LawvereMetric β) (g : α → β) : LawvereMetric α where
  dist a b := d.dist (g a) (g b)
  dist_self a := d.dist_self (g a)
  triangle a b c := d.triangle (g a) (g b) (g c)

/-- `f : α → β` is `L`-Lipschitz from `d₁` to `d₂`: it stretches distances by at most `L`. -/
def IsLipschitz (d₁ : LawvereMetric α) (d₂ : LawvereMetric β) (L : ℝ≥0∞) (f : α → β) : Prop :=
  ∀ a b, d₂.dist (f a) (f b) ≤ L * d₁.dist a b

/-! ### The size of a gap -/

variable (d : LawvereMetric α) {ι : Type*}

/-- The largest distance between two families of points indexed by the same cases:
`sup_i d(f i, g i)`. -/
def supDist (f g : ι → α) : ℝ≥0∞ := ⨆ i, d.dist (f i) (g i)

/-- Each pointwise distance is at most the supremum distance. -/
lemma dist_le_supDist (f g : ι → α) (i : ι) : d.dist (f i) (g i) ≤ d.supDist f g :=
  le_iSup (fun i => d.dist (f i) (g i)) i

/-- The supremum distance is at most `ε` exactly when every pointwise distance is. -/
lemma supDist_le_iff {f g : ι → α} {ε : ℝ≥0∞} :
    d.supDist f g ≤ ε ↔ ∀ i, d.dist (f i) (g i) ≤ ε :=
  iSup_le_iff

/-- A family is at supremum distance zero from itself. -/
@[simp] lemma supDist_self (f : ι → α) : d.supDist f f = 0 := by
  simp [supDist, d.dist_self]

/-- The supremum distance obeys the triangle inequality. -/
lemma supDist_triangle (f g h : ι → α) : d.supDist f h ≤ d.supDist f g + d.supDist g h :=
  (d.supDist_le_iff).2 fun i =>
    (d.triangle _ (g i) _).trans
      (add_le_add (d.dist_le_supDist f g i) (d.dist_le_supDist g h i))

/-- Looking at fewer cases can only shrink the supremum distance. -/
lemma supDist_comp_le {κ : Type*} (r : κ → ι) (f g : ι → α) :
    d.supDist (f ∘ r) (g ∘ r) ≤ d.supDist f g :=
  (d.supDist_le_iff).2 fun k => d.dist_le_supDist f g (r k)

/-- An `L`-Lipschitz map stretches the supremum distance by at most `L`. -/
lemma supDist_map_le {d₂ : LawvereMetric β} {L : ℝ≥0∞} {J : α → β}
    (hJ : IsLipschitz d d₂ L J) (f g : ι → α) :
    d₂.supDist (J ∘ f) (J ∘ g) ≤ L * d.supDist f g :=
  (d₂.supDist_le_iff).2 fun i =>
    (hJ (f i) (g i)).trans (mul_le_mul_right (d.dist_le_supDist f g i) L)

/-- **Footnote 41, precisely.** A distance computed through `g` sees exactly what
transporting the observations through `g` sees. So choosing such a distance has "the
equivalent effect of doing an `𝘐𝕐^lossy` transformation". -/
lemma comap_supDist {γ : Type*} (d : LawvereMetric γ) (g : α → γ) (f f' : ι → α) :
    (d.comap g).supDist f f' = d.supDist (g ∘ f) (g ∘ f') := rfl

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

/-! ### The log-ratio distance on semantic copresheaves (Equation 4.2 through `-log`) -/

/-- **The internal hom of `[0, 1]`** (Equation 4.3): `[a, b] = b / a` if `b < a`, and `1`
otherwise. It is the largest `c` with `a * c ≤ b`. -/
def internalHom (a b : ℝ) : ℝ := if b < a then b / a else 1

/-- Under `-log` the internal hom of Equation 4.3 becomes a truncated difference:
`-log [a, b] = max(0, log a - log b) = max(0, (-log b) - (-log a))`. This is why the hom
objects of Equation 4.2 become distances, as the paper says. -/
theorem negLog_internalHom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -Real.log (internalHom a b) = max 0 (Real.log a - Real.log b) := by
  unfold internalHom
  split_ifs with h
  · rw [Real.log_div hb.ne' ha.ne', max_eq_right]
    · ring
    · linarith [Real.log_lt_log hb h]
  · rw [Real.log_one, neg_zero, max_eq_left]
    linarith [Real.log_le_log ha (not_lt.1 h)]

/-- **The log-ratio distance** (Section 6, "Observational Faithfulness"). Represent a
`[0, 1]`-valued function `h` on strings by `u = -log h`, valued in `[0, ∞]`. The hom object
of Equation 4.2, `inf_z [h z, h' z]`, then becomes `sup_z (u' z - u z)` with truncated
subtraction. In words: the largest log-ratio `log (h z / h' z)` over all strings `z`. -/
def logRatioDistance {S : Type*} : LawvereMetric (S → ℝ≥0∞) where
  dist u v := ⨆ z, (v z - u z)
  dist_self u := by simp
  triangle u v w := by
    refine iSup_le fun z => ?_
    calc w z - u z ≤ (v z - u z) + (w z - v z) := by
          rw [add_comm]; exact tsub_le_tsub_add_tsub
      _ ≤ (⨆ z, (v z - u z)) + ⨆ z, (w z - v z) :=
          add_le_add (le_iSup (fun z => v z - u z) z) (le_iSup (fun z => w z - v z) z)

/-! ### KL divergence is not a distance; total variation is -/

/-- **KL divergence** between two finite distributions `p` and `q`:
`D_KL(p ‖ q) = Σ_a p(a) log (p(a) / q(a))`. Terms with `p(a) = 0` vanish because
`Real.log 0 = 0` in Mathlib. The formula is meant for `q` with full support: Mathlib's
convention would also give `0` where `q(a) = 0 < p(a)`, instead of `∞`. -/
def klDiv {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- A probability vector: nonnegative entries that add up to `1`. -/
def IsProbabilityVector {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- **"KL divergence has no triangle inequality"** (Section 6). Take three distributions on
two outcomes: `p = (1, 0)`, `q = (1/2, 1/2)`, `r = (1/4, 3/4)`. Then
`D_KL(p ‖ r) = log 4` is larger than `D_KL(p ‖ q) + D_KL(q ‖ r)`. -/
theorem klDiv_not_triangle :
    ∃ p q r : Fin 2 → ℝ, IsProbabilityVector p ∧ IsProbabilityVector q ∧
      IsProbabilityVector r ∧ klDiv p q + klDiv q r < klDiv p r := by
  refine ⟨![1, 0], ![1/2, 1/2], ![1/4, 3/4],
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩, ?_⟩
  simp only [klDiv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, add_zero, one_mul]
  have h₂ : Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
  have h₄ : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h₂₄ : Real.log ((1 / 2) / (1 / 4)) = Real.log 2 := by norm_num
  have h₂₃ : Real.log ((1 / 2) / (3 / 4)) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [h₂, h₄, h₂₄]
  linarith

/-- **Total variation distance** `TV(p, q) = ½ Σ_a |p(a) - q(a)|` (Section 6). Unlike KL,
it satisfies the triangle inequality, so it can serve as the distance `d`. -/
def totalVariation (A : Type*) [Fintype A] : LawvereMetric (A → ℝ) where
  dist p q := ENNReal.ofReal ((1 / 2) * ∑ a, |p a - q a|)
  dist_self p := by simp
  triangle p q r := by
    have nonneg : ∀ f g : A → ℝ, (0 : ℝ) ≤ 1 / 2 * ∑ a, |f a - g a| := fun f g =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => abs_nonneg _)
    rw [← ENNReal.ofReal_add (nonneg p q) (nonneg q r)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_add, ← Finset.sum_add_distrib]
    gcongr with a
    exact abs_sub_le (p a) (q a) (r a)

/-- **Footnote 41.** The peak distance `D_max(p, q) = |max p - max q|` is a distance pulled
back along `p ↦ max p`. Two different distributions with the same peak probability are at
distance zero: here `(0.6, 0.4)` and `(0.4, 0.6)`. -/
example :
    let peak : (Fin 2 → ℝ) → ℝ := fun p => max (p 0) (p 1)
    let dMax := (LawvereMetric.ofEMetric ℝ).comap peak
    ![(0.6 : ℝ), 0.4] ≠ ![0.4, 0.6] ∧ dMax.dist ![0.6, 0.4] ![0.4, 0.6] = 0 := by
  refine ⟨fun h => by have := congrFun h 0; norm_num at this, ?_⟩
  simp [LawvereMetric.comap, LawvereMetric.ofEMetric, max_comm]

end Wanderings

end
