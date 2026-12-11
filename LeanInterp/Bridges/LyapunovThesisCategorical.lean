import LeanInterp.CategoricalLyapunov
import LeanInterp.LyapunovThesis.Observer
import LeanInterp.LyapunovThesis.Stability
import LeanInterp.LyapunovThesis.PathCompleteExample

/-!
# Bridge: path-complete Lyapunov functions give categorical stability of every mode

Mattenet, *Lyapunov theory done categorically*, Chapter 9, against Ames, Moeller and Tabuada,
*Categorical Lyapunov Theory I* (arXiv 2502.15276), Section 4.2 (Proposition 2), as formalized in
`LeanInterp/CategoricalLyapunov`.

**The idea.** A switched system has one map `f i : E → E` for every label `i`. The categorical
theory treats one map at a time: a fixed point `x*` of `F` is **stable** when one order
isomorphism `α` of `ℝ≥0` bounds `‖Fᵏ y‖ ≤ α ‖y‖`. This holds exactly when a Lyapunov
function squeezed between two order isomorphisms exists (`discreteStable_iff_exists_lyapunov`).
A path-complete Lyapunov function supplies such a function for every mode at once. On a complete
graph it is the pointwise minimum of the node functions. On any path-complete graph on finitely
many nodes it is the minimum of the observer graph's maxima.

**What this does not say.** It proves stability of each mode alone. The stability of the switched
system under every switching word is `RespectsEdges.norm_run_le`, which uses a norm and is
proved in `LyapunovThesis/Stability.lean`. The thesis's own categorical setting for switching
systems is not formalized.

Main declarations: `modes_stable_of_complete`, `modes_stable_of_pathComplete`,
`example_modes_stable`.
-/

open NNReal

namespace LyapunovThesis

variable {E : Type} [MetricSpace E] {L N : Type}

/-- A function that is squeezed between two order isomorphisms of `ℝ≥0` applied to the distance,
and does not increase along `F`, is a categorical Lyapunov function. -/
theorem discreteLyapunov_of_squeeze {F : E → E} {x₀ : E} {W : E → ℝ}
    (lo up : ℝ≥0 ≃o ℝ≥0)
    (hlo : ∀ y, (lo (nnDist y x₀) : ℝ) ≤ W y) (hup : ∀ y, W y ≤ up (nnDist y x₀))
    (hdec : ∀ y, W (F y) ≤ W y) :
    ∃ V : E → ℝ≥0,
      LeanInterp.CategoricalLyapunov.TypeSetting.DiscreteLyapunov F x₀ V := by
  have hnn : ∀ y, 0 ≤ W y := fun y => (NNReal.coe_nonneg _).trans (hlo y)
  refine ⟨fun y => (W y).toNNReal, lo, up, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hnn y)]; exact hlo y
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hnn y)]; exact hup y
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hnn _), Real.coe_toNNReal _ (hnn _)]
    exact hdec y

/-- **A PCLF on a complete graph makes every mode categorically stable.** If the node functions
are squeezed by `lo` and `up` around `x₀` and respect every edge of a complete graph, then every
`f i` has `x₀` as a stable fixed point in the sense of Paper I. -/
theorem modes_stable_of_complete [Finite N] [Nonempty N] {G : LGraph L N} {f : L → E → E}
    {V : N → E → ℝ} {x₀ : E} (hV : RespectsEdges G f V) (hG : Complete G) (lo up : ℝ≥0 ≃o ℝ≥0)
    (hlo : ∀ a y, (lo (nnDist y x₀) : ℝ) ≤ V a y) (hup : ∀ a y, V a y ≤ up (nnDist y x₀))
    (i : L) : LeanInterp.CategoricalLyapunov.TypeSetting.DiscreteStable (f i) x₀ := by
  have := Fintype.ofFinite N
  rw [LeanInterp.CategoricalLyapunov.TypeSetting.discreteStable_iff_exists_lyapunov]
  refine discreteLyapunov_of_squeeze lo up (W := minFamily V) ?_ ?_ ?_
  · exact fun y => Finset.le_inf' _ _ fun a _ => hlo a y
  · intro y
    obtain ⟨a⟩ := ‹Nonempty N›
    exact (Finset.inf'_le _ (Finset.mem_univ a)).trans (hup a y)
  · exact fun y => hV.minFamily_le hG i y

/-- **A PCLF on any path-complete graph makes every mode categorically stable.** The graph needs
finitely many nodes. The proof passes to the observer graph, which is complete (Theorem 9.0.1,
third bullet), and applies `modes_stable_of_complete` to the observer maxima. -/
theorem modes_stable_of_pathComplete [Finite N] {G : LGraph L N} {f : L → E → E}
    {V : N → E → ℝ} {x₀ : E} (hV : RespectsEdges G f V) (hG : PathComplete G)
    (lo up : ℝ≥0 ≃o ℝ≥0) (hlo : ∀ a y, (lo (nnDist y x₀) : ℝ) ≤ V a y)
    (hup : ∀ a y, V a y ≤ up (nnDist y x₀)) (i : L) :
    LeanInterp.CategoricalLyapunov.TypeSetting.DiscreteStable (f i) x₀ := by
  have : Nonempty (ObsNode G) := ⟨⟨G.reach [], [], rfl⟩⟩
  refine modes_stable_of_complete (hV.observer hG) (observer_complete G) lo up ?_ ?_ i
  · intro q y
    obtain ⟨a, ha⟩ := ObsNode.nonempty hG q
    exact (hlo a y).trans (le_ciSup (f := fun b : q.val => V b y)
      (Set.finite_range _).bddAbove ⟨a, ha⟩)
  · intro q y
    have : Nonempty q.val := (ObsNode.nonempty hG q).to_subtype
    exact ciSup_le fun a => hup a y

/-- **Sanity: the two-matrix example.** Both modes `A₀` and `A₁` of the example of
`PathCompleteExample.lean` have the origin as a categorically stable fixed point, certified by the
path-complete Lyapunov function. The squeeze uses `lo = id` and `up = (3 *)`. -/
theorem example_modes_stable (i : Fin 2) :
    LeanInterp.CategoricalLyapunov.TypeSetting.DiscreteStable (exampleDynamics i)
      (0 : Fin 2 → ℝ) := by
  refine modes_stable_of_complete exampleRespects exampleGraph_complete (OrderIso.refl _)
    (OrderIso.mulLeft₀ (3 : ℝ≥0) (by norm_num)) ?_ ?_ i
  · intro a y
    change ((nnDist y 0 : ℝ≥0) : ℝ) ≤ _
    rw [coe_nnDist, dist_zero_right]
    simpa using (exampleV_bounds a y).1
  · intro a y
    change _ ≤ ((3 * nnDist y 0 : ℝ≥0) : ℝ)
    push_cast
    rw [dist_zero_right]
    exact (exampleV_bounds a y).2

end LyapunovThesis
