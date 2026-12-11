import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Inv

/-!
# Lawvere metric spaces

A **Lawvere metric** on a set gives each ordered pair of points `a, b` a distance `d(a, b)` in
`[0, ∞]`. The distance from a point to itself is `0`, and the triangle inequality
`d(a, c) ≤ d(a, b) + d(b, c)` holds. Nothing else is required. The distance need not be
symmetric, two distinct points may be at distance `0`, and a distance may be `∞`.

Lawvere (1973) observed that such a space is exactly a category enriched over the ordered
monoid `([0, ∞], ≥, +, 0)`. The hom from `a` to `b` is the number `d(a, b)`. An identity is
the inequality `0 ≥ d(a, a)`, and composition is the triangle inequality.

Two papers of this repository use the notion. Rios-Sialer (*Wanderings*, Section 6) measures
the size of a gap between explanations with a Lawvere metric on observations. Bradley and
Vigneaux (Section 2.17) turn a language model into a Lawvere metric on texts, with
`d(x, y) = -ln π(y | x)`. Both now use the one definition in this file.

Mathlib has no asymmetric or quasi-metric class. Its `PseudoEMetricSpace` is the symmetric
case and its `EMetricSpace` the symmetric and separated case. We connect to both.

Main declarations:

* `LawvereMetric`: the structure.
* `LawvereMetric.ofEMetric`, `.toPseudoEMetricSpace`, `.toEMetricSpace`: every extended
  pseudometric is a Lawvere metric, and a symmetric Lawvere metric is an extended
  pseudometric (separated: an extended metric).
* `LawvereMetric.IsSymmetric`, `.IsSeparated`, `.IsSkeletal`: the three optional axioms.
* `LawvereMetric.reverse`, `.symmetrize`: the reversed metric, and the symmetrization
  `max (d(a, b), d(b, a))`, which is an extended metric whenever `d` is skeletal.
* `LawvereMetric.comap`, `.IsLipschitz`: pulling a metric back along a map, and Lipschitz maps.
* `LawvereMetric.supDist`: the largest distance between two families of points.
* `negLog`, `expNeg`, `negLogEquiv`: the bijection `-ln : [0, 1] → [0, ∞]` that turns
  probabilities into distances.
* `internalHom`, `negLog_internalHom`, `logRatioDistance`: the distance between `[0, ∞]`-valued
  functions that the internal hom of `[0, 1]` becomes under `-ln`.
* `LawvereMetric.logRatioDistance_yoneda`: the enriched Yoneda lemma for this distance. Sending
  a point `a` to the function `d(a, -)` reverses distances exactly.
-/

noncomputable section

namespace LeanInterp

open scoped ENNReal unitInterval

/-- **A Lawvere metric** on a type `α`. A distance with values in `[0, ∞]`, zero from a point
to itself, and satisfying the triangle inequality. It need not be symmetric, and distinct
points may be at distance zero. Equivalently, a category enriched over `([0, ∞], ≥, +, 0)`. -/
structure LawvereMetric (α : Type*) where
  /-- The distance `d(a, b)` from `a` to `b`. -/
  dist : α → α → ℝ≥0∞
  /-- `d(a, a) = 0`. -/
  dist_self : ∀ a, dist a a = 0
  /-- The triangle inequality `d(a, c) ≤ d(a, b) + d(b, c)`. -/
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c

namespace LawvereMetric

variable {α β : Type*}

/-- Two Lawvere metrics are equal when they give the same distances. -/
@[ext] theorem ext {d d' : LawvereMetric α} (h : ∀ a b, d.dist a b = d'.dist a b) :
    d = d' := by
  obtain ⟨dist, _, _⟩ := d
  obtain ⟨dist', _, _⟩ := d'
  have same : dist = dist' := funext fun a => funext fun b => h a b
  subst same
  rfl

/-- The triangle inequality under the name Mathlib uses for metric spaces. -/
theorem dist_triangle (d : LawvereMetric α) (a b c : α) :
    d.dist a c ≤ d.dist a b + d.dist b c :=
  d.triangle a b c

/-! ### Optional axioms -/

/-- The distance is **symmetric**: `d(a, b) = d(b, a)`. -/
def IsSymmetric (d : LawvereMetric α) : Prop := ∀ a b, d.dist a b = d.dist b a

/-- The distance is **separated**: only equal points are at distance zero. -/
def IsSeparated (d : LawvereMetric α) : Prop := ∀ a b, d.dist a b = 0 → a = b

/-- The distance is **skeletal**: two points at distance zero from each other in both
directions are equal. For a Lawvere metric seen as an enriched category, this says that
isomorphic objects are equal. It is weaker than being separated. -/
def IsSkeletal (d : LawvereMetric α) : Prop :=
  ∀ a b, d.dist a b = 0 → d.dist b a = 0 → a = b

/-- A separated Lawvere metric is skeletal. -/
theorem IsSeparated.isSkeletal {d : LawvereMetric α} (h : d.IsSeparated) : d.IsSkeletal :=
  fun a b hab _ => h a b hab

/-! ### Mathlib's extended metric spaces -/

/-- Every extended pseudometric space (for example every metric space) is a Lawvere metric
space, with `d = edist`. -/
def ofEMetric (α : Type*) [PseudoEMetricSpace α] : LawvereMetric α where
  dist := edist
  dist_self := edist_self
  triangle := edist_triangle

/-- The distance of `ofEMetric` is Mathlib's `edist`. -/
@[simp] theorem ofEMetric_dist (α : Type*) [PseudoEMetricSpace α] (a b : α) :
    (ofEMetric α).dist a b = edist a b := rfl

/-- An extended pseudometric is symmetric. -/
theorem ofEMetric_isSymmetric (α : Type*) [PseudoEMetricSpace α] :
    (ofEMetric α).IsSymmetric :=
  edist_comm

/-- An extended metric is separated. -/
theorem ofEMetric_isSeparated (α : Type*) [EMetricSpace α] : (ofEMetric α).IsSeparated :=
  fun _ _ h => eq_of_edist_eq_zero h

/-- **A symmetric Lawvere metric is an extended pseudometric** (`PseudoEMetricSpace`), with
`edist = d`. The topology and uniformity are the ones the distance generates. We give it as a
definition, not an instance, because a type may carry several Lawvere metrics. -/
abbrev toPseudoEMetricSpace (d : LawvereMetric α) (symm : d.IsSymmetric) :
    PseudoEMetricSpace α where
  edist := d.dist
  edist_self := d.dist_self
  edist_comm := symm
  edist_triangle := d.triangle

/-- **A symmetric and separated Lawvere metric is an extended metric** (`EMetricSpace`). -/
abbrev toEMetricSpace (d : LawvereMetric α) (symm : d.IsSymmetric) (sep : d.IsSeparated) :
    EMetricSpace α where
  __ := d.toPseudoEMetricSpace symm
  eq_of_edist_eq_zero h := sep _ _ h

/-- Going from a symmetric Lawvere metric to an extended pseudometric and back returns the
same Lawvere metric. -/
theorem ofEMetric_toPseudoEMetricSpace (d : LawvereMetric α) (symm : d.IsSymmetric) :
    @ofEMetric α (d.toPseudoEMetricSpace symm) = d :=
  ext fun _ _ => rfl

/-- Going from an extended pseudometric to a Lawvere metric and back returns the same
extended pseudometric. -/
theorem toPseudoEMetricSpace_ofEMetric (α : Type*) [m : PseudoEMetricSpace α] :
    (ofEMetric α).toPseudoEMetricSpace (ofEMetric_isSymmetric α) = m :=
  PseudoEMetricSpace.ext rfl

/-! ### Reversing and symmetrizing -/

/-- **The reversed metric** `d^op(a, b) = d(b, a)`. -/
def reverse (d : LawvereMetric α) : LawvereMetric α where
  dist a b := d.dist b a
  dist_self := d.dist_self
  triangle a b c := by
    rw [add_comm]
    exact d.triangle c b a

/-- **The symmetrization** `d^sym(a, b) = max (d(a, b), d(b, a))`. It is the smallest
symmetric Lawvere metric above `d`. -/
def symmetrize (d : LawvereMetric α) : LawvereMetric α where
  dist a b := max (d.dist a b) (d.dist b a)
  dist_self a := by simp only [d.dist_self, max_self]
  triangle a b c := by
    refine max_le ?_ ?_
    · exact (d.triangle a b c).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · calc d.dist c a ≤ d.dist c b + d.dist b a := d.triangle c b a
        _ ≤ max (d.dist b c) (d.dist c b) + max (d.dist a b) (d.dist b a) :=
          add_le_add (le_max_right _ _) (le_max_right _ _)
        _ = _ := add_comm _ _

/-- The symmetrization is symmetric. -/
theorem symmetrize_isSymmetric (d : LawvereMetric α) : d.symmetrize.IsSymmetric :=
  fun _ _ => max_comm _ _

/-- The symmetrization is at least the original distance. -/
theorem dist_le_symmetrize (d : LawvereMetric α) (a b : α) :
    d.dist a b ≤ d.symmetrize.dist a b :=
  le_max_left _ _

/-- **The symmetrization of a skeletal Lawvere metric is separated.** So every skeletal
Lawvere metric gives an extended metric space through `symmetrize`. -/
theorem symmetrize_isSeparated {d : LawvereMetric α} (h : d.IsSkeletal) :
    d.symmetrize.IsSeparated := fun a b hab => by
  have both := max_eq_bot.1 hab
  exact h a b both.1 both.2

/-- A symmetric metric is its own symmetrization. -/
theorem symmetrize_eq_self {d : LawvereMetric α} (h : d.IsSymmetric) : d.symmetrize = d :=
  ext fun a b => by simp only [symmetrize, h b a, max_self]

/-! ### Pulling back along a map, and Lipschitz maps -/

/-- **Pulling a distance back along a map.** Measure the distance between `a` and `b` by the
distance between `g a` and `g b`. Anything `g` merges is at distance zero. -/
def comap (d : LawvereMetric β) (g : α → β) : LawvereMetric α where
  dist a b := d.dist (g a) (g b)
  dist_self a := d.dist_self (g a)
  triangle a b c := d.triangle (g a) (g b) (g c)

/-- The distance of `comap` is the distance between images. -/
@[simp] theorem comap_dist (d : LawvereMetric β) (g : α → β) (a b : α) :
    (d.comap g).dist a b = d.dist (g a) (g b) := rfl

/-- `f : α → β` is `L`-Lipschitz from `d₁` to `d₂`: it stretches distances by at most `L`. -/
def IsLipschitz (d₁ : LawvereMetric α) (d₂ : LawvereMetric β) (L : ℝ≥0∞) (f : α → β) : Prop :=
  ∀ a b, d₂.dist (f a) (f b) ≤ L * d₁.dist a b

/-! ### The largest distance between two families -/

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
  simp only [supDist, d.dist_self, ENNReal.iSup_zero]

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

/-- A distance computed through `g` sees exactly what transporting the families through `g`
first sees. -/
lemma comap_supDist {γ : Type*} (d : LawvereMetric γ) (g : α → γ) (f f' : ι → α) :
    (d.comap g).supDist f f' = d.supDist (g ∘ f) (g ∘ f') := rfl

end LawvereMetric

/-! ### The bijection `-ln : [0, 1] → [0, ∞]` -/

/-- **`-ln p` with values in `[0, ∞]`.** It sends `0` to `∞` and a positive `p ≤ 1` to
`-ln p ≥ 0`. In information theory this is the **surprisal** of an event of probability `p`.
It is defined on all of `ℝ` for convenience. Outside `[0, 1]` its value means nothing, and
the lemmas below assume `0 ≤ p ≤ 1` where it matters. -/
def negLog (p : ℝ) : ℝ≥0∞ :=
  if p = 0 then ⊤ else ENNReal.ofReal (-Real.log p)

/-- **`e^{-d}` for `d ∈ [0, ∞]`**, with `e^{-∞} = 0`. It is the inverse of `negLog`. -/
def expNeg (d : ℝ≥0∞) : ℝ := if d = ⊤ then 0 else Real.exp (-d.toReal)

/-- `-ln 0 = ∞`. -/
@[simp] theorem negLog_zero : negLog 0 = ⊤ := by simp [negLog]

/-- `-ln 1 = 0`. -/
@[simp] theorem negLog_one : negLog 1 = 0 := by simp [negLog]

/-- For `p > 0`, `negLog p` is the real number `-ln p`. -/
theorem negLog_of_pos {p : ℝ} (hp : 0 < p) : negLog p = ENNReal.ofReal (-Real.log p) := by
  simp [negLog, hp.ne']

/-- `negLog` turns products of probabilities into sums of distances. -/
theorem negLog_mul {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    negLog (p * q) = negLog p + negLog q := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  rw [negLog_of_pos (mul_pos hp' hq'), negLog_of_pos hp', negLog_of_pos hq',
    Real.log_mul hp'.ne' hq'.ne', neg_add, ENNReal.ofReal_add]
  · exact neg_nonneg.2 (Real.log_nonpos hp hp1)
  · exact neg_nonneg.2 (Real.log_nonpos hq hq1)

/-- `negLog` reverses the order on `[0, 1]`: if `p ≤ q`, then `negLog q ≤ negLog p`. A
likelier event is less surprising. -/
theorem negLog_le_negLog {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) : negLog q ≤ negLog p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  rw [negLog_of_pos hp', negLog_of_pos (hp'.trans_le hpq)]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp' hpq))

/-- `expNeg` undoes `negLog` on `[0, 1]`. -/
theorem expNeg_negLog {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : expNeg (negLog p) = p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [expNeg]
  rw [negLog_of_pos hp', expNeg, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (neg_nonneg.2 (Real.log_nonpos hp hp1)), neg_neg, Real.exp_log hp']

/-- `negLog` undoes `expNeg`. -/
theorem negLog_expNeg (d : ℝ≥0∞) : negLog (expNeg d) = d := by
  rcases eq_or_ne d ⊤ with rfl | hd
  · simp [expNeg]
  rw [expNeg, ite_eq_right hd, negLog_of_pos (Real.exp_pos _), Real.log_exp, neg_neg,
    ENNReal.ofReal_toReal hd]

/-- `e^{-d}` lies in `[0, 1]`. -/
theorem expNeg_mem_unitInterval (d : ℝ≥0∞) : expNeg d ∈ I := by
  unfold expNeg
  split_ifs
  · exact unitInterval.zero_mem
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)⟩

/-- `expNeg` reverses the order: a larger distance gives a smaller probability. -/
theorem expNeg_antitone : Antitone expNeg := by
  intro d d' h
  by_cases hd' : d' = ⊤
  · rw [expNeg, ite_eq_left hd']
    exact (expNeg_mem_unitInterval d).1
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top hd' h
  rw [expNeg, expNeg, ite_eq_right hd', ite_eq_right hd]
  exact Real.exp_le_exp.2 (neg_le_neg (ENNReal.toReal_mono hd' h))

/-- **`negLog` reflects the order on `[0, 1]`.** If `negLog q ≤ negLog p`, then `p ≤ q`. With
`negLog_le_negLog`, comparing surprisals is the same as comparing probabilities. -/
theorem le_of_negLog_le_negLog {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (h : negLog q ≤ negLog p) : p ≤ q := by
  have reversed := expNeg_antitone h
  rwa [expNeg_negLog hp hp1, expNeg_negLog hq hq1] at reversed

/-- On `[0, 1]`, the surprisal is zero exactly for the certain event `p = 1`. -/
theorem negLog_eq_zero_iff {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : negLog p = 0 ↔ p = 1 := by
  constructor
  · intro h
    have back := expNeg_negLog hp hp1
    rw [h] at back
    simpa [expNeg] using back.symm
  · rintro rfl
    exact negLog_one

/-- **`-ln` is a bijection from `[0, 1]` onto `[0, ∞]`**, with inverse `e^{-d}`. -/
def negLogEquiv : I ≃ ℝ≥0∞ where
  toFun p := negLog p
  invFun d := ⟨expNeg d, expNeg_mem_unitInterval d⟩
  left_inv p := Subtype.ext (expNeg_negLog (unitInterval.nonneg p) (unitInterval.le_one p))
  right_inv := negLog_expNeg

/-! ### The log-ratio distance and the Yoneda lemma -/

/-- **The internal hom of `[0, 1]`**: `[a, b] = b / a` if `b < a`, and `1` otherwise. It is the
largest `c` with `a * c ≤ b`. -/
def internalHom (a b : ℝ) : ℝ := if b < a then b / a else 1

/-- Under `-ln` the internal hom becomes a truncated difference:
`-ln [a, b] = max(0, ln a - ln b) = max(0, (-ln b) - (-ln a))`. So hom objects between
`[0, 1]`-valued functions become distances. -/
theorem negLog_internalHom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -Real.log (internalHom a b) = max 0 (Real.log a - Real.log b) := by
  unfold internalHom
  split_ifs with h
  · rw [Real.log_div hb.ne' ha.ne', max_eq_right]
    · ring
    · linarith [Real.log_lt_log hb h]
  · rw [Real.log_one, neg_zero, max_eq_left]
    linarith [Real.log_le_log ha (not_lt.1 h)]

/-- **The log-ratio distance** on `[0, ∞]`-valued functions. Represent a `[0, 1]`-valued
function `h` by `u = -ln h`. The hom object `inf_z [h z, h' z]` then becomes
`sup_z (u' z - u z)` with truncated subtraction: the largest log-ratio `ln (h z / h' z)` over
all points `z`. -/
def logRatioDistance {S : Type*} : LawvereMetric (S → ℝ≥0∞) where
  dist u v := ⨆ z, (v z - u z)
  dist_self u := by simp
  triangle u v w := by
    refine iSup_le fun z => ?_
    calc w z - u z ≤ (v z - u z) + (w z - v z) := by
          rw [add_comm]; exact tsub_le_tsub_add_tsub
      _ ≤ (⨆ z, (v z - u z)) + ⨆ z, (w z - v z) :=
          add_le_add (le_iSup (fun z => v z - u z) z) (le_iSup (fun z => w z - v z) z)

/-- The log-ratio distance from `u` to `v` is `sup_z (v z - u z)`. -/
theorem logRatioDistance_dist {S : Type*} (u v : S → ℝ≥0∞) :
    logRatioDistance.dist u v = ⨆ z, (v z - u z) := rfl

/-- **The enriched Yoneda lemma for a Lawvere metric.** Send each point `a` to the function
`d(a, -)`. The log-ratio distance from `d(a, -)` to `d(b, -)` is exactly `d(b, a)`. So the
embedding reverses distances and loses nothing. Taking `z = a` gives `d(b, a)`, and the
triangle inequality shows no `z` gives more. -/
theorem LawvereMetric.logRatioDistance_yoneda {α : Type*} (d : LawvereMetric α) (a b : α) :
    logRatioDistance.dist (d.dist a) (d.dist b) = d.dist b a := by
  rw [logRatioDistance_dist]
  refine le_antisymm (iSup_le fun z => ?_) ?_
  · exact tsub_le_iff_right.2 (d.triangle b a z)
  · calc d.dist b a = d.dist b a - d.dist a a := by rw [d.dist_self, tsub_zero]
      _ ≤ ⨆ z, (d.dist b z - d.dist a z) := le_iSup (fun z => d.dist b z - d.dist a z) a

/-! ### Sanity checks -/

/-- The real line, as a Lawvere metric through `edist`, is symmetric and separated, and the
points `0` and `1` are at distance `1`. -/
example : (LawvereMetric.ofEMetric ℝ).IsSymmetric ∧ (LawvereMetric.ofEMetric ℝ).IsSeparated ∧
    (LawvereMetric.ofEMetric ℝ).dist 0 1 = 1 := by
  refine ⟨LawvereMetric.ofEMetric_isSymmetric ℝ, LawvereMetric.ofEMetric_isSeparated ℝ, ?_⟩
  simp [edist_dist]

/-- **A Lawvere metric that is skeletal but neither symmetric nor separated.** On `Bool`, set
`d(false, true) = 0`, `d(true, false) = 1`. It is a Lawvere metric. Its symmetrization is
separated, as `symmetrize_isSeparated` says. -/
def boolOrderMetric : LawvereMetric Bool where
  dist a b := if a = true ∧ b = false then 1 else 0
  dist_self a := by cases a <;> simp
  triangle a b c := by cases a <;> cases b <;> cases c <;> simp

/-- `boolOrderMetric` is skeletal, not symmetric, and not separated. -/
theorem boolOrderMetric_properties :
    boolOrderMetric.IsSkeletal ∧ ¬ boolOrderMetric.IsSymmetric ∧
      ¬ boolOrderMetric.IsSeparated := by
  refine ⟨fun a b h₁ h₂ => ?_, fun h => ?_, fun h => ?_⟩
  · cases a <;> cases b <;> simp_all [boolOrderMetric]
  · have := h true false
    simp [boolOrderMetric] at this
  · have := h false true (by simp [boolOrderMetric])
    simp at this

example : boolOrderMetric.symmetrize.IsSeparated :=
  LawvereMetric.symmetrize_isSeparated boolOrderMetric_properties.1

end LeanInterp

end
