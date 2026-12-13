import Mathlib

/-!
# The released remainder (merged model M12 geometry, M14)

This module is optional and interpretive in the merged model. A psyche holds a **remainder** `r`:
the part of an enigmatic message that its narrative basis does not span. A **barrier** of size
`c ≥ 0` binds remainder up to that norm. What exceeds the barrier is **released**:

  `J = (1 - c/‖r‖)₊ r`   (`release`).

The release points along the remainder and has norm `(‖r‖ - c)₊` (`norm_release`). So it fires
only above the barrier (`release_eq_zero_iff`). It stays inside every subspace that holds the
remainder. In particular a map that kills the remainder kills the release
(`map_release_eq_zero`): if the narrative projection `P` has `P r = 0`, then `P J = 0` (LT11).

**Shared enigma (M14).** Let `N` psyches release with common variance `v` and pairwise correlation
`ρ`. The variance of the total release is `N v (1 + (N - 1) ρ)` (`sum_equicorrelated`).

The release step rests on Appendix C's synthesis. It reverses the direction of Freud's stimulus
barrier, which guards against excitation from outside. This must not be read as saying that
oppression is productive. The convexity of the expected release in the remainder variance (the
rest of M12) needs a Gaussian expectation and is not formalized here.

## Main declarations

* `release`, `norm_release`, `release_eq_zero_iff`, `map_release_eq_zero`,
  `release_mem_submodule` (LT11).
* `sum_equicorrelated` (M14).
* `release_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

open Finset

section Release

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The released remainder** `J = (1 - c/‖r‖)₊ r`: the part of the remainder `r` beyond a barrier
of size `c`. At `r = 0` it is `0`. -/
noncomputable def release (c : ℝ) (r : E) : E := max (1 - c / ‖r‖) 0 • r

/-- **The release has norm `(‖r‖ - c)₊`** for a barrier `c ≥ 0` (LT11). -/
theorem norm_release {c : ℝ} (hc : 0 ≤ c) (r : E) : ‖release c r‖ = max (‖r‖ - c) 0 := by
  rcases eq_or_ne r 0 with h | h
  · simp [release, h, hc]
  · have hr : 0 < ‖r‖ := norm_pos_iff.2 h
    have hmax : max (1 - c / ‖r‖) 0 * ‖r‖ = max (‖r‖ - c) 0 := by
      rw [max_mul_of_nonneg _ _ hr.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    rw [release, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), hmax]

/-- **The release fires only above the barrier**: for `c ≥ 0`, `J = 0` iff `‖r‖ ≤ c`. -/
theorem release_eq_zero_iff {c : ℝ} (hc : 0 ≤ c) (r : E) : release c r = 0 ↔ ‖r‖ ≤ c := by
  rw [← norm_eq_zero, norm_release hc, max_eq_right_iff, sub_nonpos]

/-- **The release stays in every subspace that holds the remainder.** -/
theorem release_mem_submodule (K : Submodule ℝ E) (c : ℝ) {r : E} (hr : r ∈ K) :
    release c r ∈ K :=
  K.smul_mem _ hr

/-- **What the narrative cannot see, it cannot see released** (LT11). If a linear map `P` kills
the remainder, it kills the release: `P r = 0` implies `P J = 0`. -/
theorem map_release_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F] (P : E →ₗ[ℝ] F) (c : ℝ)
    {r : E} (hr : P r = 0) : P (release c r) = 0 := by
  rw [release, map_smul, hr, smul_zero]

end Release

/-! ### Shared enigma -/

/-- **The variance of a sum of equicorrelated releases** (M14). If the covariance of releases `i`
and `j` is `v` on the diagonal and `ρ v` off it, the total has variance
`N v (1 + (N - 1) ρ)`. -/
theorem sum_equicorrelated (N : ℕ) (v ρ : ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i = j then v else ρ * v) = N * v * (1 + (N - 1) * ρ) := by
  have hrow : ∀ i : Fin N, ∑ j : Fin N, (if i = j then v else ρ * v) = v + (N - 1) * (ρ * v) := by
    intro i
    rw [← sum_filter_add_sum_filter_not univ (fun j => i = j)]
    simp only [filter_eq, mem_univ, ite_true, sum_singleton]
    rw [sum_congr rfl fun j hj => ite_eq_right (mem_filter.1 hj).2, sum_const, nsmul_eq_mul]
    rw [filter_ne, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact absurd i.isLt (by omega)
    · rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  rw [sum_congr rfl fun i _ => hrow i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Sanity check -/

/-- **Sanity check** (non-degenerate case). In the plane with the sup norm, take the remainder
`(0, 5)`, the barrier `2` and the narrative projection onto the first coordinate. The projection
kills the remainder, the release has norm `3`, and the projection kills the release too. -/
theorem release_hypotheses :
    (0 : ℝ) ≤ 2 ∧ LinearMap.fst ℝ ℝ ℝ ((0 : ℝ), (5 : ℝ)) = 0 ∧
      ‖release 2 ((0 : ℝ), (5 : ℝ))‖ = 3 ∧
      LinearMap.fst ℝ ℝ ℝ (release 2 ((0 : ℝ), (5 : ℝ))) = 0 := by
  have hnorm : ‖((0 : ℝ), (5 : ℝ))‖ = 5 := by
    rw [Prod.norm_def]
    norm_num
  refine ⟨by norm_num, rfl, ?_, map_release_eq_zero _ _ rfl⟩
  rw [norm_release (by norm_num), hnorm]
  norm_num

end LeanInterp.QueerSpectral.Surround
