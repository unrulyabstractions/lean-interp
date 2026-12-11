import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases

/-!
# Selection functions and their approximation (Ghani, Sections 2.3 and 3)

Ghani, *A Category Theoretic Approach to Compositional Approximation in Game Theory*
(arXiv 2509.20932, ACT 2024).

A **selection function** takes a utility function `k : X → V` and returns the set of moves
deemed optimal for it. The standard example is `argmax`. The paper approximates a selection
function `G` by the selection function `T_ε G`: a move is `ε`-optimal for `k` when it is
exactly optimal for some utility function `k'` within `ε` of `k` in the sup metric.

This file defines the sup-metric closeness `Close`, selection functions `SelFun`, the
approximation `SelFun.approx` (the paper's `T_ε`), and proves the graded structure of Lemma 3.6.
It also compares `T_ε argmax` with the textbook `ε`-argmax (Lemmas 3.1 and 3.2).

## Main declarations

* `Close`: the sup-metric closeness `d(k', k) ≤ ε` (Definition 2.3).
* `SelFun`, `SelFun.approx`: `Sel(X, V)` and `T_ε`.
* `SelFun.approx_zero`, `approx_mono`, `approx_approx_le`: Lemma 3.6.
* `argmax`, `epsArgmax`: Example 2.6 and the textbook `ε`-argmax.
* `approx_argmax_eq_epsArgmax`: `T_ε argmax = 2ε-argmax` on the reals. This sharpens Lemmas 3.1
  and 3.2, which give only the two inclusions `T_ε argmax ⊆ 2ε-argmax` and
  `ε-argmax ⊆ T_ε argmax` (`approx_argmax_subset`, `epsArgmax_subset_approx_argmax`).
* `example_argmax`: a three-move example.

The paper asks for decidable equality on moves in Lemma 3.2 and below. We work classically, so no
such hypothesis appears.
-/

open scoped ENNReal

namespace ApproximateGames

section Selection

variable {X V : Type*}

/-- **Sup-metric closeness** (Definition 2.3). Two utility functions are `ε`-close when their
values differ by at most `ε` at every move. The paper writes `k' ∼ε k` for `d(k', k) ≤ ε`. -/
def Close [PseudoEMetricSpace V] (ε : ℝ≥0∞) (k' k : X → V) : Prop :=
  ∀ x, edist (k' x) (k x) ≤ ε

/-- Closeness is the paper's `d(k', k) = sup_x d(k' x, k x)` being at most `ε`. -/
theorem close_iff_iSup_edist_le [PseudoEMetricSpace V] {ε : ℝ≥0∞} {k' k : X → V} :
    Close ε k' k ↔ ⨆ x, edist (k' x) (k x) ≤ ε :=
  iSup_le_iff.symm

theorem Close.refl [PseudoEMetricSpace V] (k : X → V) : Close 0 k k := fun _ => by simp

theorem Close.symm [PseudoEMetricSpace V] {ε : ℝ≥0∞} {k' k : X → V} (h : Close ε k' k) :
    Close ε k k' := fun x => by rw [edist_comm]; exact h x

theorem Close.mono [PseudoEMetricSpace V] {ε δ : ℝ≥0∞} {k' k : X → V} (h : Close ε k' k)
    (hεδ : ε ≤ δ) : Close δ k' k := fun x => (h x).trans hεδ

/-- The triangle inequality: errors add. -/
theorem Close.trans [PseudoEMetricSpace V] {ε δ : ℝ≥0∞} {k₁ k₂ k₃ : X → V}
    (h₁ : Close ε k₁ k₂) (h₂ : Close δ k₂ k₃) : Close (ε + δ) k₁ k₃ := fun x =>
  (edist_triangle _ _ _).trans (add_le_add (h₁ x) (h₂ x))

theorem close_zero_iff [EMetricSpace V] {k' k : X → V} : Close 0 k' k ↔ k' = k := by
  refine ⟨fun h => funext fun x => ?_, fun h => h ▸ Close.refl k'⟩
  exact edist_le_zero.1 (h x)

/-- A **selection function** `Sel(X, V) = (X → V) → P(X)` (Section 2.3). It sends a utility
function to the set of moves deemed optimal. -/
def SelFun (X V : Type*) : Type _ := (X → V) → Set X

/-- **Approximation** `T_ε G` (Section 3). A move `x` is in `(T_ε G) k` when `x ∈ G k'` for some
utility function `k'` with `k' ∼ε k`. -/
def SelFun.approx [PseudoEMetricSpace V] (ε : ℝ≥0∞) (G : SelFun X V) : SelFun X V :=
  fun k => {x | ∃ k', Close ε k' k ∧ x ∈ G k'}

/-- Membership in `T_ε G`, unfolded. -/
theorem SelFun.mem_approx [PseudoEMetricSpace V] {ε : ℝ≥0∞} {G : SelFun X V} {k : X → V}
    {x : X} : x ∈ SelFun.approx ε G k ↔ ∃ k', Close ε k' k ∧ x ∈ G k' :=
  Iff.rfl

/-- **Lemma 3.6, first item.** `T₀ G = G`. -/
theorem SelFun.approx_zero [EMetricSpace V] (G : SelFun X V) : SelFun.approx 0 G = G := by
  funext k
  ext x
  refine ⟨fun ⟨k', h, hx⟩ => ?_, fun hx => ⟨k, Close.refl k, hx⟩⟩
  rwa [close_zero_iff.1 h] at hx

/-- Every selection function lies inside its approximation (the inclusion `G ⊆ T_ε G`). -/
theorem SelFun.subset_approx [EMetricSpace V] (ε : ℝ≥0∞) (G : SelFun X V) (k : X → V) :
    G k ⊆ SelFun.approx ε G k := fun _ hx => ⟨k, (Close.refl k).mono bot_le, hx⟩

/-- **Lemma 3.6, second item.** If `ε ≤ ε'` then `T_ε G ⊆ T_ε' G`. -/
theorem SelFun.approx_mono [PseudoEMetricSpace V] {ε ε' : ℝ≥0∞} (h : ε ≤ ε') (G : SelFun X V)
    (k : X → V) : SelFun.approx ε G k ⊆ SelFun.approx ε' G k :=
  fun _ ⟨k', hk', hx⟩ => ⟨k', hk'.mono h, hx⟩

/-- **Lemma 3.6, third item.** `T_ε (T_δ G) ⊆ T_{ε + δ} G`: approximation errors add. -/
theorem SelFun.approx_approx_le [PseudoEMetricSpace V] (ε δ : ℝ≥0∞) (G : SelFun X V)
    (k : X → V) : SelFun.approx ε (SelFun.approx δ G) k ⊆ SelFun.approx (ε + δ) G k := by
  rintro x ⟨k₁, h₁, k₂, h₂, hx⟩
  exact ⟨k₂, h₂.trans h₁ |>.mono (le_of_eq (add_comm _ _)), hx⟩

end Selection

section Argmax

variable {X : Type*}

/-- **Example 2.6.** `argmax f` is the set of moves `x` with `f x ≥ f x'` for every move `x'`. -/
def argmax {V : Type*} [Preorder V] : SelFun X V := fun f => {x | ∀ x', f x' ≤ f x}

/-- The textbook **`ε`-argmax**: moves that no other move beats by more than `ε`, that is
`f x ≥ f x' − ε` for every `x'`. -/
def epsArgmax (ε : ℝ) : SelFun X ℝ := fun f => {x | ∀ x', f x' - ε ≤ f x}

theorem epsArgmax_mono {ε ε' : ℝ} (h : ε ≤ ε') (f : X → ℝ) : epsArgmax ε f ⊆ epsArgmax ε' f :=
  fun _ hx x' => by linarith [hx x']

theorem epsArgmax_zero : (epsArgmax 0 : SelFun X ℝ) = argmax := by
  funext f
  ext x
  simp [epsArgmax, argmax]

/-- On the reals, `Close (ofReal ε)` says `|k' x - k x| ≤ ε` at every move. -/
theorem close_ofReal_iff {ε : ℝ} (hε : 0 ≤ ε) {k' k : X → ℝ} :
    Close (ENNReal.ofReal ε) k' k ↔ ∀ x, |k' x - k x| ≤ ε := by
  refine forall_congr' fun x => ?_
  rw [edist_le_ofReal hε, Real.dist_eq]

/-- **Lemma 3.1.** `T_ε argmax ⊆ 2ε-argmax`. -/
theorem approx_argmax_subset {ε : ℝ} (hε : 0 ≤ ε) (k : X → ℝ) :
    SelFun.approx (ENNReal.ofReal ε) argmax k ⊆ epsArgmax (2 * ε) k := by
  rintro x ⟨k', hk', hx⟩ x'
  have h₁ := abs_le.1 ((close_ofReal_iff hε).1 hk' x)
  have h₂ := abs_le.1 ((close_ofReal_iff hε).1 hk' x')
  linarith [hx x']

/-- **Sharpening of Lemma 3.2.** Every `2ε`-optimal move is exactly optimal for the utility
function that raises `x` by `ε` and lowers every other move by `ε`. -/
theorem epsArgmax_subset_approx_argmax {ε : ℝ} (hε : 0 ≤ ε) (k : X → ℝ) :
    epsArgmax (2 * ε) k ⊆ SelFun.approx (ENNReal.ofReal ε) argmax k := by
  classical
  intro x hx
  refine ⟨fun z => if z = x then k z + ε else k z - ε, ?_, fun z => ?_⟩
  · rw [close_ofReal_iff hε]
    intro z
    by_cases h : z = x <;> simp [h, abs_of_nonneg hε]
  · by_cases h : z = x
    · simp [h]
    · simp only [h, ite_false, ite_true]
      linarith [hx z]

/-- **Lemmas 3.1 and 3.2 combined.** On the reals, `T_ε argmax = 2ε-argmax` exactly.
The factor `2` arises because a
perturbation can raise `x` by `ε` and lower its rival by `ε`, which closes a gap of `2ε`. The paper
shows the two inclusions `T_ε argmax ⊆ 2ε-argmax` and `ε-argmax ⊆ T_ε argmax`. -/
theorem approx_argmax_eq_epsArgmax {ε : ℝ} (hε : 0 ≤ ε) :
    SelFun.approx (ENNReal.ofReal ε) (argmax : SelFun X ℝ) = epsArgmax (2 * ε) :=
  funext fun k => (approx_argmax_subset hε k).antisymm (epsArgmax_subset_approx_argmax hε k)

/-- **Lemma 3.2** as the paper states it: `ε-argmax ⊆ T_ε argmax`. -/
theorem epsArgmax_subset_approx_argmax_paper {ε : ℝ} (hε : 0 ≤ ε) (k : X → ℝ) :
    epsArgmax ε k ⊆ SelFun.approx (ENNReal.ofReal ε) argmax k :=
  (epsArgmax_mono (by linarith) k).trans (epsArgmax_subset_approx_argmax hε k)

end Argmax

/-! ### Example: argmax over three moves -/

section Example

/-- The utility function `0, 1, 3` on three moves. -/
def exampleUtility : Fin 3 → ℝ := ![0, 1, 3]

/-- **Example for Lemma 3.6 and the argmax lemmas.** For the utility function `0, 1, 3` the
exact optimum is move `2`. With error `ε = 1`, move `1` becomes approximately optimal and move
`0` does not. With error `3/2`, all three moves are approximately optimal. So `T_ε` grows
strictly with `ε`. -/
theorem example_argmax :
    (2 : Fin 3) ∈ argmax exampleUtility ∧ (1 : Fin 3) ∉ argmax exampleUtility ∧
    (1 : Fin 3) ∈ SelFun.approx (ENNReal.ofReal 1) argmax exampleUtility ∧
    (0 : Fin 3) ∉ SelFun.approx (ENNReal.ofReal 1) argmax exampleUtility ∧
    (0 : Fin 3) ∈ SelFun.approx (ENNReal.ofReal (3 / 2)) argmax exampleUtility := by
  rw [approx_argmax_eq_epsArgmax (by norm_num : (0 : ℝ) ≤ 1),
    approx_argmax_eq_epsArgmax (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  refine ⟨fun x => ?_, fun h => ?_, fun x => ?_, fun h => ?_, fun x => ?_⟩
  · fin_cases x <;> simp [exampleUtility]
  · have := h 2
    simp [exampleUtility] at this
  · fin_cases x <;> simp [exampleUtility] <;> norm_num
  · have := h 2
    simp [exampleUtility] at this
    norm_num at this
  · fin_cases x <;> simp [exampleUtility] <;> norm_num

end Example

end ApproximateGames
