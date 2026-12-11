import LeanInterp.Wanderings.Metric
import LeanInterp.Common.GraphLaplacian
import LeanInterp.Common.Spectral
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The spectral distance on quotient graphs (Section 6, "Observational Faithfulness")

Section 6 suggests a distance between two observations of the same prompt `x`, one made
by the target model and one by the proxy model.

Notation. `t` marks the target model and `p` the proxy model. `L_syn` is Section 4's
category of prompts, where the weight `L_syn(x, y) ∈ [0, 1]` is the probability that the
model continues prompt `x` to prompt `y`. `h_x^t` and `h_x^p` are the observations of `x`:
everything each model says about the continuations below `x`. `Q_ε` is Section 4's quotient
of `L_syn` that merges prompts with `ε`-close continuations, and `ℚ_ε : L_syn → Q_ε` is the
map onto it.

The paper's proposal: collapse each model's prompts below `x` with `ℚ_ε`, take the underlying
graph `𝘎` of each quotient, and compare the two graphs with the spectral distance of Gu, Hua
and Liu: `d(h_x^t, h_x^p) = D_spectral(𝘎(ℚ_ε L_syn^t), 𝘎(ℚ_ε L_syn^p))`.

**What we take from Section 4.** We take only what the distance needs. We keep a finite
set of prompts, the transition weights `L_syn(x, y)`, and a distance `d(π_x, π_y)` between
continuation distributions. From these we build the approximate continuation similarity
(Equation 4.5), its chain closure `≡_ε` (Equation 4.6), the classes (Equation 4.7) and the
direct edges between classes (Equation 4.8). We do not build the hom-objects of
Equation 4.10, the enrichment, or the functor `ℚ_ε` itself.

**Our precise reading of `𝘎`.** The paper does not define the underlying graph. We take the
simple graph on the classes with an edge between two distinct classes when the direct edge
is positive in at least one direction.

**The spectral distance of Gu, Hua and Liu**, the paper's reference [78]. They attach to a
graph the spectrum `σ(G)` of its normalized Laplacian, then the probability measure
`μ_{σ(G)} = (1/N) ∑_i δ_{λ_i}`, and compare two graphs by a Wasserstein distance between these
measures. We take `p = 1`. On the real line, `d_1(μ, ν) = ∫ |F_μ(t) - F_ν(t)| dt`, where `F` is
the distribution function. We use this formula as the definition and do not prove that it
equals the optimal transport definition. The distance compares graphs of any sizes, so two
quotients with different numbers of classes need no padding.

Main declarations:

* `ContinuationData`, `ContinuationData.Similar`, `ContinuationData.equivalence`,
  `ContinuationData.directEdge`: Equations 4.5 to 4.8, minimally.
* `ContinuationData.quotientGraph`: the underlying graph `𝘎(ℚ_ε L_syn)`.
* `normalizedLaplacian`, `laplacianSpectrum`, `spectralCDF`: the spectral measure of a graph.
  The normalized Laplacian is the shared `WeightedGraph.normalizedLaplacian` of
  `LeanInterp/Common/GraphLaplacian.lean`, applied to the graph with weights `0` and `1`.
* `card_laplacianSpectrum`, `mem_Icc_of_mem_laplacianSpectrum`: the spectrum has one eigenvalue
  per vertex, and every eigenvalue lies in `[0, 2]`.
* `wassersteinOne`, `graphSpectralDistance`: the spectral distance `d_1` of Gu, Hua and Liu.
* `graphSpectralDistance_le_two`: the spectral distance between non-empty graphs is at most `2`.
* `quotientSpectralDistance`: the paper's distance between observations, a Lawvere metric.
* `graphSpectralDistance_top_bot_pos`, `twoPromptExample_adj`: sanity checks.
-/

noncomputable section

namespace Wanderings

open scoped ENNReal
open Matrix Polynomial MeasureTheory

/-! ### The minimal piece of Section 4 -/

/-- **The continuation data of one model** (Section 4, minimal). It lives on a set of
prompts; in the paper these are the prompts below a fixed prompt `x`. It holds the transition
weight `L_syn(x, y)` of continuing `x` to `y`, and a distance `d(π_x, π_y)` between the
continuation distributions of two prompts (Equation 4.5's `d`, such as the Jensen-Shannon
distance or total variation). The paper's weights lie in `[0, 1]`; we do not need that bound,
so the type allows any weight. Likewise `continuationDistance` may be any function: nothing
below needs it to be symmetric or a metric. -/
structure ContinuationData (Prompt : Type*) where
  /-- The transition weight `L_syn(x, y)`. -/
  transition : Prompt → Prompt → ℝ≥0∞
  /-- The distance `d(π_x, π_y)` between continuation distributions. -/
  continuationDistance : Prompt → Prompt → ℝ≥0∞

namespace ContinuationData

variable {Prompt : Type*} (D : ContinuationData Prompt) (ε : ℝ≥0∞)

/-- **Approximate continuation similarity** `x ∼_ε y ⟺ d(π_x, π_y) < ε` (Equation 4.5). -/
def Similar (x y : Prompt) : Prop := D.continuationDistance x y < ε

/-- **Approximate continuation equivalence** `≡_ε` (Equation 4.6): two prompts are equivalent
when a chain of `ε`-similar steps links them. Mathlib's `EqvGen` is exactly this chain
closure, taken in both directions. -/
def equivalence : Setoid Prompt := Relation.EqvGen.setoid (D.Similar ε)

/-- **The classes** `[x]` (Equation 4.7): the objects of the quotient `Q_ε`. -/
abbrev Class := Quotient (D.equivalence ε)

/-- **The direct edge** `Q⁰_ε([x], [y]) = sup_{x' ∈ [x], y' ∈ [y]} L_syn(x', y')`
(Equation 4.8): the best transition weight between any two representatives. -/
def directEdge (a b : D.Class ε) : ℝ≥0∞ :=
  ⨆ (x : Prompt) (y : Prompt)
    (_ : Quotient.mk (D.equivalence ε) x = a ∧ Quotient.mk (D.equivalence ε) y = b),
    D.transition x y

/-- A direct edge is positive exactly when some representatives have a positive
transition weight. -/
theorem directEdge_pos_iff (a b : D.Class ε) :
    0 < D.directEdge ε a b ↔
      ∃ x y, Quotient.mk (D.equivalence ε) x = a ∧ Quotient.mk (D.equivalence ε) y = b ∧
        0 < D.transition x y := by
  simp only [directEdge, lt_iSup_iff, exists_prop, and_assoc]

/-- **The underlying graph** `𝘎(ℚ_ε L_syn)` (Section 6, our precise reading): the classes, with
an edge between two distinct classes when the direct edge is positive in at least one
direction. -/
def quotientGraph : SimpleGraph (D.Class ε) where
  Adj a b := a ≠ b ∧ (0 < D.directEdge ε a b ∨ 0 < D.directEdge ε b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end ContinuationData

/-! ### The spectral distance of Gu, Hua and Liu -/

/-- **The normalized Laplacian** of a graph, `Δ = I - D^{-1/2} A D^{-1/2}`, with `A` the
adjacency matrix and `D` the diagonal matrix of degrees. Gu, Hua and Liu's Equation 1 defines
the random-walk form `I - D^{-1} A`. That operator is similar to this symmetric one, so the two
have the same spectrum. At an isolated vertex the factor `D^{-1/2}` is `0` (Lean's
`0⁻¹ = 0`), so `Δ` acts there as the identity, as Gu, Hua and Liu require. -/
abbrev normalizedLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.toWeightedGraph.normalizedLaplacian

/-- The normalized Laplacian of a graph, written out: `I - D^{-1/2} A D^{-1/2}`. -/
theorem normalizedLaplacian_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    normalizedLaplacian G = 1 - diagonal (fun v => (√(G.degree v : ℝ))⁻¹) * G.adjMatrix ℝ *
      diagonal (fun v => (√(G.degree v : ℝ))⁻¹) := by
  have hfactor : G.toWeightedGraph.invSqrtDegree = fun v => (√(G.degree v : ℝ))⁻¹ := by
    funext v
    rw [WeightedGraph.invSqrtDegree, WeightedGraph.degree_toWeightedGraph]
  rw [normalizedLaplacian, WeightedGraph.normalizedLaplacian, hfactor]
  rfl

/-- **The spectrum of a graph** `σ(G)`: the eigenvalues of its normalized Laplacian, with
multiplicity, as the roots of the characteristic polynomial. -/
def laplacianSpectrum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset ℝ :=
  (normalizedLaplacian G).charpoly.roots

/-- The normalized Laplacian of a graph is symmetric. -/
theorem isHermitian_normalizedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (normalizedLaplacian G).IsHermitian :=
  G.toWeightedGraph.isHermitian_normalizedLaplacian

/-- **The spectrum has one eigenvalue per vertex**, counted with multiplicity. -/
theorem card_laplacianSpectrum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset.card (laplacianSpectrum G) = Fintype.card V :=
  (isHermitian_normalizedLaplacian G).card_roots_charpoly

/-- **Every eigenvalue of the normalized Laplacian lies in `[0, 2]`.** -/
theorem mem_Icc_of_mem_laplacianSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : μ ∈ laplacianSpectrum G) :
    μ ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨v, rfl⟩ := (isHermitian_normalizedLaplacian G).mem_roots_charpoly_iff.1 hμ
  exact G.toWeightedGraph.eigenvalues_normalizedLaplacian_mem_Icc v

/-- A graph with at least one vertex has a non-empty spectrum. -/
theorem laplacianSpectrum_ne_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : laplacianSpectrum G ≠ 0 := by
  rw [← Multiset.card_pos, card_laplacianSpectrum]
  exact Fintype.card_pos

/-- **The distribution function of a spectral measure.** Gu, Hua and Liu attach to a spectrum
`{λ_1, …, λ_N}` the measure `μ = (1/N) ∑_i δ_{λ_i}` (their Equation 3). Its distribution
function is `F(t) = μ((-∞, t]) = #{i : λ_i ≤ t} / N`. -/
def spectralCDF (spectrum : Multiset ℝ) (t : ℝ) : ℝ :=
  (Multiset.card (spectrum.filter (· ≤ t)) : ℝ) / Multiset.card spectrum

/-- The distribution function never decreases. -/
theorem spectralCDF_monotone (spectrum : Multiset ℝ) : Monotone (spectralCDF spectrum) := by
  intro t t' hle
  have moreBelow : Multiset.card (spectrum.filter (· ≤ t)) ≤
      Multiset.card (spectrum.filter (· ≤ t')) :=
    Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ h => h.trans hle)
  exact div_le_div_of_nonneg_right (by exact_mod_cast moreBelow) (Nat.cast_nonneg _)

/-- **The Wasserstein distance `d_1` between spectral measures**, through the formula
`d_1(μ, ν) = ∫ |F_μ(t) - F_ν(t)| dt` for measures on the real line. That formula equals the
optimal transport definition that Gu, Hua and Liu use (a classical fact on the line; we take
the formula as our definition and do not prove the equality). It is a Lawvere metric on
spectra. -/
def wassersteinOne : LawvereMetric (Multiset ℝ) where
  dist s s' := ∫⁻ t, ENNReal.ofReal |spectralCDF s t - spectralCDF s' t|
  dist_self s := by simp
  triangle s s' s'' := by
    have measurable : Measurable fun t => ENNReal.ofReal |spectralCDF s t - spectralCDF s' t| :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((spectralCDF_monotone s).measurable.sub (spectralCDF_monotone s').measurable))
    have pointwise : ∀ t, ENNReal.ofReal |spectralCDF s t - spectralCDF s'' t| ≤
        ENNReal.ofReal |spectralCDF s t - spectralCDF s' t| +
          ENNReal.ofReal |spectralCDF s' t - spectralCDF s'' t| := fun t => by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    rw [← lintegral_add_left measurable]
    exact lintegral_mono pointwise

/-- `d_1` is symmetric. -/
theorem wassersteinOne_symm (s s' : Multiset ℝ) :
    wassersteinOne.dist s s' = wassersteinOne.dist s' s := by
  simp only [wassersteinOne, abs_sub_comm]

/-- A distribution function takes values in `[0, 1]`. -/
theorem spectralCDF_mem_Icc (spectrum : Multiset ℝ) (t : ℝ) :
    spectralCDF spectrum t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_le_one_of_le₀ ?_ ?_⟩
  · exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
  · exact Nat.cast_nonneg _

/-- Below every element of the spectrum, the distribution function is `0`. -/
theorem spectralCDF_eq_zero {spectrum : Multiset ℝ} {t : ℝ} (h : ∀ μ ∈ spectrum, t < μ) :
    spectralCDF spectrum t = 0 := by
  have hempty : spectrum.filter (· ≤ t) = 0 :=
    Multiset.filter_eq_nil.2 fun μ hμ => not_le.2 (h μ hμ)
  simp [spectralCDF, hempty]

/-- At or above every element of a non-empty spectrum, the distribution function is `1`. -/
theorem spectralCDF_eq_one {spectrum : Multiset ℝ} (hne : spectrum ≠ 0) {t : ℝ}
    (h : ∀ μ ∈ spectrum, μ ≤ t) : spectralCDF spectrum t = 1 := by
  have hall : spectrum.filter (· ≤ t) = spectrum := Multiset.filter_eq_self.2 h
  have hcard : (Multiset.card spectrum : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mt Multiset.card_eq_zero.1 hne)
  rw [spectralCDF, hall, div_self hcard]

/-- **`d_1` is at most the length of a common support.** If two non-empty spectra lie in
`[a, b]`, their distance `d_1` is at most `b - a`: the distribution functions agree outside
`[a, b)` and differ by at most `1` inside. -/
theorem wassersteinOne_dist_le {s s' : Multiset ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) {a b : ℝ}
    (hsub : ∀ μ ∈ s, μ ∈ Set.Icc a b) (hsub' : ∀ μ ∈ s', μ ∈ Set.Icc a b) :
    wassersteinOne.dist s s' ≤ ENNReal.ofReal (b - a) := by
  have pointwise : ∀ t, ENNReal.ofReal |spectralCDF s t - spectralCDF s' t| ≤
      (Set.Ico a b).indicator 1 t := by
    intro t
    by_cases hin : t ∈ Set.Ico a b
    · rw [Set.indicator_of_mem hin, Pi.one_apply, ENNReal.ofReal_le_one, abs_le]
      have h1 := spectralCDF_mem_Icc s t
      have h2 := spectralCDF_mem_Icc s' t
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [Set.indicator_of_notMem hin, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      rcases lt_or_ge t a with hlow | hhigh
      · rw [spectralCDF_eq_zero fun μ hμ => hlow.trans_le (hsub μ hμ).1,
          spectralCDF_eq_zero fun μ hμ => hlow.trans_le (hsub' μ hμ).1]
        simp
      · have hb : b ≤ t := by
          by_contra hlt
          exact hin ⟨hhigh, not_le.1 hlt⟩
        rw [spectralCDF_eq_one hs fun μ hμ => (hsub μ hμ).2.trans hb,
          spectralCDF_eq_one hs' fun μ hμ => (hsub' μ hμ).2.trans hb]
        simp
  calc wassersteinOne.dist s s'
      ≤ ∫⁻ t, (Set.Ico a b).indicator 1 t := lintegral_mono pointwise
    _ = ENNReal.ofReal (b - a) := by
        rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]

/-- **The spectral distance of Gu, Hua and Liu** (their Definition 1.1 with `p = 1`):
`d_1(G, G') = d_1(μ_{σ(G)}, μ_{σ(G')})`. It compares graphs of any sizes. Two graphs with the
same spectrum are at distance zero, even when they are not isomorphic. -/
def graphSpectralDistance {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] :
    ℝ≥0∞ :=
  wassersteinOne.dist (laplacianSpectrum G) (laplacianSpectrum H)

/-- **The spectral distance between non-empty graphs is at most `2`.** Both spectra lie in
`[0, 2]` and have one eigenvalue per vertex. -/
theorem graphSpectralDistance_le_two {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] : graphSpectralDistance G H ≤ 2 := by
  have hbound := wassersteinOne_dist_le (laplacianSpectrum_ne_zero G)
    (laplacianSpectrum_ne_zero H) (fun _ => mem_Icc_of_mem_laplacianSpectrum G)
    (fun _ => mem_Icc_of_mem_laplacianSpectrum H)
  rw [graphSpectralDistance]
  simpa using hbound

/-! ### The distance between observations -/

/-- **The spectral distance between observations** (Section 6). An observation is the
continuation data of one model over a fixed finite set of prompts, shared by both models.
The distance is `D_spectral(𝘎(ℚ_ε L_syn^t), 𝘎(ℚ_ε L_syn^p))`. It is a Lawvere metric, so
Section 6 can use it to measure the size of a gap between the target's transported
observations and the proxy's. -/
def quotientSpectralDistance (Prompt : Type*) (ε : ℝ≥0∞) [Finite Prompt] :
    LawvereMetric (ContinuationData Prompt) :=
  wassersteinOne.comap fun D =>
    -- The classes have no computable equality or adjacency, so we decide them classically.
    -- The spectrum does not depend on these choices.
    haveI := Fintype.ofFinite (D.Class ε)
    haveI := Classical.decRel (D.quotientGraph ε).Adj
    haveI := Classical.decEq (D.Class ε)
    laplacianSpectrum (D.quotientGraph ε)

/-! ### Sanity checks -/

/-- Two isolated vertices: the normalized Laplacian is the identity, so the spectrum is
`{1, 1}`. -/
theorem laplacianSpectrum_bot_fin_two :
    laplacianSpectrum (⊥ : SimpleGraph (Fin 2)) = {1, 1} := by
  have identity : normalizedLaplacian (⊥ : SimpleGraph (Fin 2)) = 1 := by
    simp [normalizedLaplacian_eq]
  have charpoly : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - C 1) * (X - C 1) := by
    rw [charpoly_fin_two]
    simp only [trace_one, Fintype.card_fin, Nat.cast_ofNat, det_one, map_one, map_ofNat]
    ring
  rw [laplacianSpectrum, identity, charpoly,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C]
  rfl

/-- The complete graph on two vertices (one edge): the normalized Laplacian is
`[[1, -1], [-1, 1]]`, so the spectrum is `{0, 2}`. -/
theorem laplacianSpectrum_top_fin_two :
    laplacianSpectrum (⊤ : SimpleGraph (Fin 2)) = {0, 2} := by
  have charpoly : (normalizedLaplacian (⊤ : SimpleGraph (Fin 2))).charpoly =
      (X - C 0) * (X - C 2) := by
    rw [charpoly_fin_two, normalizedLaplacian_eq]
    simp only [SimpleGraph.complete_graph_degree, Fintype.card_fin,
      Nat.add_one_sub_one, Nat.cast_one, Real.sqrt_one, inv_one, diagonal_one,
      SimpleGraph.adjMatrix_top, one_mul, mul_one, trace_sub, trace_one, Nat.cast_ofNat,
      trace_fin_two, Fin.isValue, of_apply, ↓reduceIte, add_zero, sub_zero, det_fin_two,
      Matrix.sub_apply, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
      zero_sub, one_ne_zero, mul_neg, neg_neg, sub_self, map_zero]
    ring
  rw [laplacianSpectrum, charpoly,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

/-- A toy continuation data on two prompts. The continuation distributions are far apart
(distance `1`), and prompt `0` continues to prompt `1` with weight `1/2`. -/
def twoPromptExample : ContinuationData (Fin 2) where
  transition x y := if x = 0 ∧ y = 1 then 2⁻¹ else 0
  continuationDistance x y := if x = y then 0 else 1

/-- **The quotient graph is not degenerate.** With `ε = 1/2`, the two prompts of
`twoPromptExample` stay in separate classes, and the classes are joined by an edge. -/
theorem twoPromptExample_adj :
    (twoPromptExample.quotientGraph 2⁻¹).Adj (Quotient.mk _ 0) (Quotient.mk _ 1) := by
  have onlyItself : ∀ x y : Fin 2, twoPromptExample.Similar 2⁻¹ x y → x = y := by
    intro x y close
    by_contra differ
    simp [ContinuationData.Similar, twoPromptExample, differ] at close
  have separate : Quotient.mk (twoPromptExample.equivalence 2⁻¹) (0 : Fin 2) ≠
      Quotient.mk _ 1 := by
    intro same
    have chainIsEquality : ∀ x y : Fin 2, Relation.EqvGen (twoPromptExample.Similar 2⁻¹) x y →
        x = y := by
      intro x y chain
      induction chain with
      | rel x y h => exact onlyItself x y h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact absurd (chainIsEquality 0 1 (Quotient.exact same)) (by decide)
  refine ⟨separate, Or.inl ?_⟩
  rw [ContinuationData.directEdge_pos_iff]
  exact ⟨0, 1, rfl, rfl, by simp [twoPromptExample]⟩

/-- **The spectral distance separates some graphs.** The spectral measures `(δ_0 + δ_2)/2`
and `δ_1` are at positive distance: on `[0, 1)` their distribution functions are `1/2` and
`0`. So the complete graph on two vertices and two isolated vertices are at positive spectral
distance. -/
theorem graphSpectralDistance_top_bot_pos :
    0 < graphSpectralDistance (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) := by
  have gapOnUnitInterval : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal
        |spectralCDF {0, 2} t - spectralCDF {1, 1} t| := by
    intro t ⟨nonneg, belowOne⟩
    have notTwo : ¬ (2 : ℝ) ≤ t := by linarith
    have notOne : ¬ (1 : ℝ) ≤ t := by linarith
    simp [spectralCDF, Multiset.filter_singleton, nonneg, notTwo, notOne]
  rw [graphSpectralDistance, laplacianSpectrum_top_fin_two, laplacianSpectrum_bot_fin_two]
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) * volume (Set.Ico (0 : ℝ) 1) := by simp
    _ = ∫⁻ _ in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 / 2) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal |spectralCDF {0, 2} t - spectralCDF {1, 1} t| :=
        setLIntegral_mono' measurableSet_Ico gapOnUnitInterval
    _ ≤ wassersteinOne.dist {0, 2} {1, 1} := setLIntegral_le_lintegral _ _

end Wanderings
