import LeanInterp.FunctorDebiasing.KyFan

/-!
# Open items for the functor-based debiasing paper

Two natural statements around Section 4 and Appendix D that we state but do not prove. Neither is
claimed by the paper in this form; each sharpens a claim the paper makes informally.

* `ExactInvarianceRankCriterion`: when can a projection with orthonormal rows make every pair of
  demographic concepts indistinguishable (the main text's "Demographic Invariance")?
* `OptimalSubspaceUnique`: Property 3 says a gap between `λ_{d_u}` and `λ_{d_u + 1}` gives "a
  well-defined invariant subspace". The precise form is that every optimal projection then has
  the same row space as `P*`.
-/

namespace LeanInterp.FunctorDebiasing

open Matrix

/-- **Open: exact demographic invariance and rank.** A projection with orthonormal rows that sends
every demographic difference to zero exists exactly when the scatter matrix `S_D` has rank at most
`d_c − d_u`. The forward direction would apply the rank-nullity theorem to the kernel of `P`. The
backward direction would take the rows of `P` in the null space of `S_D`. -/
def ExactInvarianceRankCriterion : Prop :=
  ∀ (d du : ℕ) (ι : Type) [Fintype ι] (v : ι → Fin d → ℝ), du ≤ d →
    ((∃ P : Matrix (Fin du) (Fin d) ℝ, OrthonormalRows P ∧ spread v P = 0) ↔
      (scatter v).rank + du ≤ d)

/-- **Open: the optimal subspace is unique under a spectral gap.** If every one of the `d_u`
smallest eigenvalues is strictly below every other eigenvalue, then every matrix with orthonormal
rows that attains Ky Fan's minimum has the same orthogonal projector `Pᵀ P` as `P*`. -/
def OptimalSubspaceUnique : Prop :=
  ∀ (d du : ℕ) (C : Matrix (Fin d) (Fin d) ℝ) (E : SortedEigenbasis C) (h : du ≤ d),
    (∀ i j : Fin d, i.val < du → du ≤ j.val → E.val i < E.val j) →
    ∀ P : Matrix (Fin du) (Fin d) ℝ, OrthonormalRows P →
      trace (P * C * Pᵀ) = smallestSum E du →
      Pᵀ * P = (optimalProjection E h)ᵀ * optimalProjection E h

end LeanInterp.FunctorDebiasing
