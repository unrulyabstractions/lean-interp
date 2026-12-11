import LeanInterp.CategoricalLyapunov.TypeSetting
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Classical Lyapunov test for flows of vector fields

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Section 4.1 and Proposition 3.

For a flow `ϕ` of the ODE `ẋ = f(x)` and a differentiable `V`, the condition
`V̇(x) = ∂V/∂x · f(x) ≤ 0` implies `V(ϕ_t(x)) ≤ V(x)` for all `t ≥ 0`. This is the "comparison
lemma" direction of Proposition 3: the diagram `T V ∘ f ≤ 0 ∘ V` (the vector field condition)
gives the diagram `V ∘ ϕ ≤ V ∘ π` (the flow condition). It turns a check on `f` into the
decrescent condition on the flow.

Main declarations:

* `antitone_comp_flow`: the comparison lemma for `t ↦ V (ϕ_t x)`.
-/

namespace LeanInterp.CategoricalLyapunov.TypeSetting

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition 3, from vector field to flow.** Let `t ↦ ϕ_t x` solve `ẋ = f(x)` for `t ≥ 0`
and let `V` have derivative `V' y` at every `y` with `V' y (f y) ≤ 0`. Then `V` does not increase
along the flow. -/
theorem antitone_comp_flow (φ : ℝ → E → E) (f : E → E) (V : E → ℝ) (V' : E → E →L[ℝ] ℝ)
    (hφ : ∀ x t, 0 ≤ t → HasDerivWithinAt (fun s => φ s x) (f (φ t x)) (Set.Ici 0) t)
    (hV : ∀ y, HasFDerivAt V (V' y) y) (hdec : ∀ y, V' y (f y) ≤ 0) (x : E) :
    AntitoneOn (fun s => V (φ s x)) (Set.Ici 0) := by
  have hder : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => V (φ s x)) (V' (φ t x) (f (φ t x)))
      (Set.Ici 0) t := fun t ht => (hV (φ t x)).comp_hasDerivWithinAt t (hφ x t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · exact fun t ht => (hder t ht).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact ((hder t (le_of_lt ht)).differentiableWithinAt.differentiableAt
      (Ici_mem_nhds ht)).differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have := ((hder t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).deriv
    rw [this]
    exact hdec _

end LeanInterp.CategoricalLyapunov.TypeSetting
