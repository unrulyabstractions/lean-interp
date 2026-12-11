import LeanInterp.SpectralIdentifiability.Identifiability
import LeanInterp.SpectralIdentifiability.Minimax

/-!
# The matching of Lemma 6.5 is not unique at the boundary of its hypothesis

Paper: Dhor and Chen, arXiv 2608.10172, Lemma 6.5 and the proof of Lemma 6.6.

**The claim.** Write `A = V D V⁻¹` with `D` diagonal, and let `κ₂(V) = ‖V‖ ‖V⁻¹‖` be the
condition number of `V`. The eigenvalues of `A` are **separated by `Δ`** when every two of them
are at least `Δ` apart. Lemma 6.5 says: if `κ₂(V) ≤ κ₀`, the eigenvalues are separated by `Δ`,
and `‖Â - A‖ ≤ Δ / (2κ₀)`, then there is a *unique* permutation `π` with
`|λ_k(Â) - λ_{π(k)}(A)| ≤ κ₀ ‖Â - A‖` for all `k`. In Lean the eigenvalues `λ_k(Â)` are the
entries `ahat k` of an eigenvalue tuple.

**The counterexample.** Take `A = diag(0, 1)` (`V = I`, `κ₀ = 1`, `Δ = 1`) and `Â = (1/2) I`.
Then `‖Â - A‖ = 1/2 = Δ / (2κ₀)`, so the hypothesis holds with equality. Both eigenvalues of `Â`
equal `1/2`, at distance exactly `1/2` from `0` and from `1`. So the identity and the swap both
satisfy the bound, and the permutation is not unique. The paper's proof fails at the step "each
`λ̂` lies within `Δ/2` of a unique `λ_k(A)`". An eigenvalue `λ̂` at distance exactly `Δ/2` is
equally close to two eigenvalues of `A`.

Lemma 6.6 bounds the eigenvector error. Its proof integrates the **resolvent** `(zI - Â)⁻¹` over
a **contour**, the circle of radius `Δ/2` around an eigenvalue `λ` of `A`. The proof says `λ̂`
lies strictly inside that circle. It then bounds `‖(zI - Â)⁻¹‖ ≤ 4κ₀/Δ` on the circle. In the
example, `z = 1/2` lies on the circle around `0`, and `zI - Â = 0` is singular. By a
pen-and-paper argument that we have not formalized, uniqueness holds under the strict hypothesis
`‖Â - A‖ < Δ / (2κ₀)`, and the resolvent bound holds for `‖Â - A‖ ≤ Δ / (4κ₀)`. We do not claim
the conclusion of Lemma 6.6 is false.

The existence half of Lemma 6.5, which Theorem 6.1 uses, is stated as `MatchingUnderGap`; this
example satisfies it (both permutations work).

Here `Â` has a repeated eigenvalue. `MatchingCounterexampleSimple.lean` gives a `3 × 3` example
in which the eigenvalues of `Â` are distinct and the permutation is still not unique.

## Main declarations

* `MatchingUnderGapUnique`: the printed statement of Lemma 6.5, with uniqueness.
* `boundary_hypotheses`: the example meets every hypothesis of Lemma 6.5.
* `matching_not_unique`: two distinct permutations satisfy the bound.
* `not_matchingUnderGapUnique`: the printed lemma is false.
* `resolvent_singular_on_contour`: the contour step of Lemma 6.6 fails.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix
open scoped Matrix.Norms.L2Operator

/-- **Lemma 6.5 as printed, with a unique permutation.** We show it is false
(`not_matchingUnderGapUnique`). -/
def MatchingUnderGapUnique : Prop :=
  ∀ (N : ℕ) (A Ahat V : Matrix (Fin N) (Fin N) ℂ) (a ahat : Fin N → ℂ) (Δ κ₀ : ℝ),
    IsUnit V.det → A = V * diagonal a * V⁻¹ → conditionNumber V ≤ κ₀ → 0 < Δ →
    IsSeparated a Δ → ‖Ahat - A‖ ≤ Δ / (2 * κ₀) → IsEigenvalueTuple Ahat ahat →
    ∃! π : Equiv.Perm (Fin N), ∀ k, ‖ahat k - a (π k)‖ ≤ κ₀ * ‖Ahat - A‖

/-- The true realisation of the counterexample, `A = diag(0, 1)`. -/
def boundaryA : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]

/-- The estimate of the counterexample, `Â = diag(1/2, 1/2)`. -/
noncomputable def boundaryAhat : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1 / 2, 1 / 2]

/-- The error `Â - A` has operator norm exactly `1/2`. -/
theorem norm_boundary_error : ‖boundaryAhat - boundaryA‖ = 1 / 2 := by
  have hdiff : boundaryAhat - boundaryA = diagonal ![1 / 2, -1 / 2] := by
    rw [boundaryAhat, boundaryA, diagonal_sub]
    congr 1
    ext i
    fin_cases i <;> norm_num
  rw [hdiff, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_) ?_
  · fin_cases i <;> simp
  · have h0 := norm_le_pi_norm (![1 / 2, -1 / 2] : Fin 2 → ℂ) 0
    simpa using h0

/-- **The example meets every hypothesis of Lemma 6.5**, with `V = I`, `κ₀ = 1`, `Δ = 1`, and
the error at the boundary `‖Â - A‖ = Δ / (2κ₀)`. The conjuncts follow `MatchingUnderGapUnique`:
`V` is invertible, `A = V D V⁻¹`, `κ₂(V) ≤ κ₀`, `0 < Δ`, the eigenvalues `(0, 1)` are separated
by `Δ`, `‖Â - A‖ ≤ Δ / (2κ₀)`, and `(1/2, 1/2)` lists the eigenvalues of `Â`. -/
theorem boundary_hypotheses :
    IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det ∧ boundaryA = 1 * diagonal ![0, 1] * 1⁻¹ ∧
      conditionNumber (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1 ∧ (0 : ℝ) < 1 ∧
      IsSeparated ![(0 : ℂ), 1] 1 ∧ ‖boundaryAhat - boundaryA‖ ≤ 1 / (2 * 1) ∧
      IsEigenvalueTuple boundaryAhat ![1 / 2, 1 / 2] := by
  refine ⟨by simp, by simp [boundaryA], conditionNumber_one_le, one_pos, ?_, ?_,
    isEigenvalueTuple_diagonal _⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [norm_boundary_error]
    norm_num

/-- **Two permutations satisfy the bound of Lemma 6.5.** The tuple `(1/2, 1/2)` lists the
eigenvalues of `Â` and `(0, 1)` those of `A`. Each eigenvalue `1/2` of `Â` is at distance
`1/2 = κ₀ ‖Â - A‖` from both `0` and `1`, so the identity and the swap both work. -/
theorem matching_not_unique :
    ∃ π σ : Equiv.Perm (Fin 2), π ≠ σ ∧
      (∀ k, ‖(![1 / 2, 1 / 2] : Fin 2 → ℂ) k - ![0, 1] (π k)‖ ≤ 1 * ‖boundaryAhat - boundaryA‖) ∧
      ∀ k, ‖(![1 / 2, 1 / 2] : Fin 2 → ℂ) k - ![0, 1] (σ k)‖ ≤ 1 * ‖boundaryAhat - boundaryA‖ := by
  have hhalf : ‖(2⁻¹ - 1 : ℂ)‖ = 2⁻¹ := by
    rw [show (2⁻¹ - 1 : ℂ) = -2⁻¹ by norm_num, norm_neg]
    norm_num
  refine ⟨1, Equiv.swap 0 1, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
    simp at h0
  · intro k
    rw [norm_boundary_error, one_mul]
    fin_cases k <;> simp [hhalf]
  · intro k
    rw [norm_boundary_error, one_mul]
    fin_cases k <;> simp [hhalf]

/-- **Lemma 6.5, as printed, is false.** Its uniqueness claim fails on `boundaryA` and
`boundaryAhat`. -/
theorem not_matchingUnderGapUnique : ¬ MatchingUnderGapUnique := by
  intro h
  obtain ⟨hV, hA, hκ, hΔ, hsep, hgap, hahat⟩ := boundary_hypotheses
  obtain ⟨π, σ, hne, hπ, hσ⟩ := matching_not_unique
  obtain ⟨τ, -, huniq⟩ := h 2 boundaryA boundaryAhat 1 ![0, 1] ![1 / 2, 1 / 2] 1 1 hV hA hκ hΔ
    hsep hgap hahat
  exact hne ((huniq π hπ).trans (huniq σ hσ).symm)

/-- **The contour step of Lemma 6.6 fails at the boundary.** The point `z = 1/2` lies on the
circle of radius `Δ/2 = 1/2` around the eigenvalue `A₀₀ = 0` of `A`, and `zI - Â` is singular
there. So the resolvent `(zI - Â)⁻¹` does not exist at `z`, and the paper's bound on its norm has
no meaning. (Mathlib sets the inverse of a singular matrix to `0`, so we state singularity rather
than a norm bound.) -/
theorem resolvent_singular_on_contour :
    ‖(1 / 2 : ℂ) - boundaryA 0 0‖ = 1 / 2 ∧ ¬ IsUnit ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      boundaryAhat).det := by
  have hzero : (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - boundaryAhat = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [boundaryAhat]
  refine ⟨by norm_num [boundaryA], ?_⟩
  rw [hzero, det_zero]
  exact not_isUnit_zero

end LeanInterp.SpectralIdentifiability
