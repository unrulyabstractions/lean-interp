import LeanInterp.Wanderings.Metric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The spectral distance on quotient graphs (Section 6, "Observational Faithfulness")

Section 6 suggests a distance between two observations `h_x^t` and `h_x^p` of the same
prompt `x`. Collapse each model's prompts below `x` with the `ε`-continuation quotient `ℚ_ε`
of Section 4. Take the underlying graph `𝘎` of each quotient. Compare the two graphs with
the spectral distance of Gu, Hua and Liu:
`d(h_x^t, h_x^p) = D_spectral(𝘎(ℚ_ε L_syn^t), 𝘎(ℚ_ε L_syn^p))`.

**What we take from Section 4.** Only the minimal piece the distance needs. We keep a finite
set of prompts, the transition weights `L_syn(x, y)`, and a distance `d(π_x, π_y)` between
continuation distributions. From these we build the approximate continuation similarity
(Equation 4.5), its chain closure `≡_ε` (Equation 4.6), the classes (Equation 4.7) and the
direct edges between classes (Equation 4.8). We do not build the hom-objects of
Equation 4.10, the enrichment, or the functor `ℚ_ε` itself.

**Our precise reading of `𝘎`.** The paper does not define the underlying graph. We take the
simple graph on the classes with an edge between two distinct classes when the direct edge
is positive in at least one direction.

**Our precise reading of `D_spectral`.** Gu, Hua and Liu compare two graphs on `n` vertices
by `∑_i |λ_i - μ_i|`, where `λ_1 ≥ … ≥ λ_n` and `μ_1 ≥ … ≥ μ_n` are the eigenvalues of the
adjacency matrices. The two quotients can have different numbers of classes. We pad both
spectra with zeros up to a common length `N`, the number of prompts. Padding with zeros is
the same as adding isolated vertices. On graphs with exactly `N` vertices our distance is
theirs (`spectralDistance_eq_sum_eigenvalues`).

Main declarations:

* `ContinuationData`, `ContinuationData.Similar`, `ContinuationData.equivalence`,
  `ContinuationData.directEdge`: Equations 4.5 to 4.8, minimally.
* `ContinuationData.quotientGraph`: the underlying graph `𝘎(ℚ_ε L_syn)`.
* `graphSpectrum`, `paddedSpectrum`, `spectralDistance`: the spectral distance.
* `spectralDistance_eq_sum_eigenvalues`: agreement with Gu, Hua and Liu.
* `quotientSpectralDistance`: the paper's distance between observations, a Lawvere metric.
-/

noncomputable section

namespace Wanderings

open scoped ENNReal
open Matrix Polynomial

/-! ### The minimal piece of Section 4 -/

/-- **The continuation data below a prompt** (Section 4, minimal). A set of prompts with the
transition weight `L_syn(x, y) ∈ [0, 1]` of continuing `x` to `y`, and a distance
`d(π_x, π_y)` between the continuation distributions of two prompts (Equation 4.5's `d`, such
as the Jensen-Shannon distance or total variation). -/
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

/-- **The spectrum of a graph**: the roots, with multiplicity, of the characteristic
polynomial of its adjacency matrix. This does not depend on how the vertices are labelled.
-/
def graphSpectrum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset ℝ :=
  (G.adjMatrix ℝ).charpoly.roots

/-- The spectrum, padded with zeros to length `N` and sorted in decreasing order, as a vector
`λ_0 ≥ λ_1 ≥ … ≥ λ_{N-1}`. Entries past the end of a longer list are dropped. -/
def paddedSpectrum (N : ℕ) (s : Multiset ℝ) : Fin N → ℝ := fun i =>
  ((s + Multiset.replicate (N - Multiset.card s) 0).sort (· ≥ ·)).getD i 0

/-- The `ℓ¹` distance `∑_i |u_i - v_i|` between two vectors of length `N`, as a Lawvere
metric. -/
def l1Distance (N : ℕ) : LawvereMetric (Fin N → ℝ) where
  dist u v := ENNReal.ofReal (∑ i, |u i - v i|)
  dist_self u := by simp
  triangle u v w := by
    have termwise : ∑ i, |u i - w i| ≤ ∑ i, |u i - v i| + ∑ i, |v i - w i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_sub_le (u i) (v i) (w i)
    have nonneg : 0 ≤ ∑ i, |u i - v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [← ENNReal.ofReal_add nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal termwise

/-- **The spectral distance** (Gu, Hua and Liu, padded to length `N`): the `ℓ¹` distance
between the two sorted, zero-padded spectra. It is a Lawvere metric on spectra. It is
symmetric, and cospectral graphs are at distance zero. -/
def spectralDistance (N : ℕ) : LawvereMetric (Multiset ℝ) :=
  (l1Distance N).comap (paddedSpectrum N)

/-- The spectral distance is symmetric. -/
theorem spectralDistance_symm (N : ℕ) (s t : Multiset ℝ) :
    (spectralDistance N).dist s t = (spectralDistance N).dist t s := by
  simp only [spectralDistance, LawvereMetric.comap, l1Distance, abs_sub_comm]

/-- The spectrum of a graph on `V` has exactly `|V|` elements, because the adjacency matrix
is real symmetric and so its characteristic polynomial splits. -/
theorem card_graphSpectrum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset.card (graphSpectrum G) = Fintype.card V := by
  have hermitian : (G.adjMatrix ℝ).IsHermitian :=
    isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix)
  rw [graphSpectrum, hermitian.roots_charpoly_eq_eigenvalues, Multiset.card_map,
    Finset.card_val, Finset.card_univ]

/-- **Agreement with Gu, Hua and Liu.** For two graphs on the same `N = |V|` vertices, the
spectral distance is `∑_i |λ_i - μ_i|`, with both lists of eigenvalues in decreasing order
(Mathlib's `eigenvalues₀`). No padding happens. -/
theorem spectralDistance_eq_sum_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : (G.adjMatrix ℝ).IsHermitian) (hH : (H.adjMatrix ℝ).IsHermitian) :
    (spectralDistance (Fintype.card V)).dist (graphSpectrum G) (graphSpectrum H) =
      ENNReal.ofReal (∑ i, |hG.eigenvalues₀ i - hH.eigenvalues₀ i|) := by
  have sorted : ∀ (A : Matrix V V ℝ) (hA : A.IsHermitian) (i : Fin (Fintype.card V)),
      paddedSpectrum (Fintype.card V) A.charpoly.roots i = hA.eigenvalues₀ i := by
    intro A hA i
    have noPadding : Fintype.card V - Multiset.card A.charpoly.roots = 0 := by
      rw [hA.roots_charpoly_eq_eigenvalues, Multiset.card_map, Finset.card_val,
        Finset.card_univ, Nat.sub_self]
    have sortEq := hA.sort_roots_charpoly_eq_eigenvalues₀
    simp only [RCLike.re_to_real, Multiset.map_id'] at sortEq
    simp only [paddedSpectrum, noPadding, Multiset.replicate_zero, add_zero, sortEq,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt]
    simp
  simp only [spectralDistance, LawvereMetric.comap, l1Distance, graphSpectrum,
    sorted _ hG, sorted _ hH]

/-! ### The distance between observations -/

/-- **The spectral distance between observations** (Section 6). An observation is the
continuation data below a prompt, over a fixed finite set of prompts shared by both models.
The distance is `D_spectral(𝘎(ℚ_ε L^t), 𝘎(ℚ_ε L^p))`, with spectra padded to the number of
prompts. It is a Lawvere metric, so it can measure the size of a gap. -/
def quotientSpectralDistance (Prompt : Type*) [Fintype Prompt] (ε : ℝ≥0∞) :
    LawvereMetric (ContinuationData Prompt) :=
  (spectralDistance (Fintype.card Prompt)).comap fun D =>
    haveI := Classical.decRel (D.equivalence ε).r
    haveI := Classical.decRel (D.quotientGraph ε).Adj
    haveI := Classical.decEq (D.Class ε)
    graphSpectrum (D.quotientGraph ε)

/-! ### Sanity checks -/

/-- The spectrum of the single edge on two vertices is `{1, -1}`. -/
theorem graphSpectrum_top_fin_two : graphSpectrum (⊤ : SimpleGraph (Fin 2)) = {1, -1} := by
  have charpoly : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly = (X - C 1) * (X - C (-1)) := by
    rw [charpoly_fin_two]
    simp only [SimpleGraph.adjMatrix_top, trace_fin_two, of_apply, ↓reduceIte, add_zero,
      map_zero, zero_mul, sub_zero, det_fin_two, mul_zero, zero_ne_one, one_ne_zero, mul_one,
      zero_sub, map_neg, map_one, sub_neg_eq_add, Fin.isValue]
    ring
  rw [graphSpectrum, charpoly, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- The spectrum of two isolated vertices is `{0, 0}`. -/
theorem graphSpectrum_bot_fin_two : graphSpectrum (⊥ : SimpleGraph (Fin 2)) = {0, 0} := by
  have charpoly : ((⊥ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly = (X - C 0) * (X - C 0) := by
    rw [charpoly_fin_two]
    simp only [SimpleGraph.adjMatrix_bot, trace_zero, map_zero, zero_mul, sub_zero, det_zero,
      add_zero]
    ring
  rw [graphSpectrum, charpoly, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C]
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

/-- Sorting a list that is already in decreasing order changes nothing. -/
private lemma sort_coe_of_decreasing {l : List ℝ} (decreasing : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℝ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_of_pairwise (by simpa using decreasing)

/-- **The spectral distance separates some graphs.** The single edge and two isolated
vertices are at spectral distance `2 = |1 - 0| + |(-1) - 0|`. -/
theorem spectralDistance_top_bot_fin_two :
    (spectralDistance 2).dist (graphSpectrum (⊤ : SimpleGraph (Fin 2)))
      (graphSpectrum (⊥ : SimpleGraph (Fin 2))) = 2 := by
  have edge : (({1, -1} : Multiset ℝ) +
      Multiset.replicate (2 - Multiset.card ({1, -1} : Multiset ℝ)) 0).sort (· ≥ ·) = [1, -1] :=
    sort_coe_of_decreasing (l := [1, -1]) (by norm_num)
  have isolated : (({0, 0} : Multiset ℝ) +
      Multiset.replicate (2 - Multiset.card ({0, 0} : Multiset ℝ)) 0).sort (· ≥ ·) = [0, 0] :=
    sort_coe_of_decreasing (l := [0, 0]) (by norm_num)
  have sum : |(1 : ℝ) - 0| + |(-1 : ℝ) - 0| = 2 := by norm_num
  simp only [spectralDistance, LawvereMetric.comap, l1Distance, paddedSpectrum,
    graphSpectrum_top_fin_two, graphSpectrum_bot_fin_two]
  rw [edge, isolated, Fin.sum_univ_two]
  simpa using congrArg ENNReal.ofReal sum

end Wanderings
