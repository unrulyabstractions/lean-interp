import LeanInterp.CompositionalAbstraction.Causal.DistributedIntervention
import LeanInterp.CompositionalAbstraction.Causal.Interchange

/-!
# Interchange interventions on parallel mechanism channels (Lorenz and Tull, Example 41)

Example 41 states Equation (39): a hard intervention changes the parallel mechanism channel `F_M`
into `F_M` followed by an overwrite. `Causal/DistributedIntervention.lean` proves this for any
hard intervention that leaves the inputs alone. This file applies it to the interchange
interventions of Section 3.2.4.

## Main declarations

* `OpenModel.parallel_interchange`: Equation (39) for interchange interventions.
-/

namespace CompositionalAbstraction.Causal

open CausalAbstraction

universe u

namespace OpenModel

variable {V : Type u} {Val : V → Type u} (M : OpenModel Val)

/-- **Equation (39), interchange interventions.** `F_{M_{Inc(S_j, x_j)}}` is `F_M` followed by
setting each variable of `S_j` to its value in the run of `M` on the source input `x_j`, as long
as no input is a target. -/
theorem parallel_interchange [∀ X, Nonempty (Val X)] (A : Set V) {n : ℕ} {t : V → Option (Fin n)}
    (ht : ∀ X ∈ M.inputs, t X = none) (xs : Fin n → Setting Val A) :
    (M.hardIntervened (M.interchange A t xs)).parallel =
      (M.interchange A t xs).overwrite ∘ M.parallel :=
  M.parallel_hardIntervened fun X hX ↦ by simp [interchange, ht X hX]

end OpenModel

end CompositionalAbstraction.Causal
