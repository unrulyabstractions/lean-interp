import LeanInterp.CategoricalLyapunov.Discrete

/-!
# A discrete-time example where the norm is not a Lyapunov function

On `ℝ × ℝ` with the max metric, take `F (x, y) = (0, 2x)`. Then `F (F p) = 0`, so the origin is
stable. The norm itself does not decrease: `‖F (1, 0)‖ = 2 > 1 = ‖(1, 0)‖`. So the map is not
weakly contracting (Paper I, Proposition 1 does not apply), and the Lyapunov function has to be
built. Two functions work:

* `V (x, y) = max |y| (2 |x|)`, squeezed between `id` and `2 ·`, with `V (F p) = 2 |x| ≤ V p`.
* The supremum `V p = sup_k ‖Fᵏ p‖` from the converse theorem (Paper I, Theorem 2).

Main declarations:

* `exampleMap`, `exampleV`: the map and its hand-made Lyapunov function.
* `example_lyapunov`: `exampleV` is a pointwise Lyapunov function (a non-degenerate instance of
  Theorem 1's hypotheses).
* `example_stable`: the origin is stable, by Theorem 1.
* `example_norm_not_decrescent`: the norm is not a Lyapunov function for this map.
-/

open NNReal

namespace LeanInterp.CategoricalLyapunov.TypeSetting

/-- The map `F (x, y) = (0, 2 x)` of the plane. -/
def exampleMap (p : ℝ × ℝ) : ℝ × ℝ := (0, 2 * p.1)

/-- The Lyapunov function `V (x, y) = max |y| (2 |x|)`. -/
noncomputable def exampleV (p : ℝ × ℝ) : ℝ≥0 := max (Real.nnabs p.2) (2 * Real.nnabs p.1)

/-- The distance to the origin in the max metric of the plane. -/
theorem nnDist_zero_prod (p : ℝ × ℝ) : nnDist p 0 = max (Real.nnabs p.1) (Real.nnabs p.2) := by
  apply NNReal.eq
  simp [Prod.dist_eq, Real.dist_eq, coe_nnDist]

/-- `exampleV` is squeezed between `id` and `2 ·` applied to the norm, and does not increase. -/
theorem example_lyapunov : DiscreteLyapunov exampleMap (0 : ℝ × ℝ) exampleV := by
  refine ⟨OrderIso.refl _, OrderIso.mulLeft₀ (2 : ℝ≥0) (by norm_num), fun p => ?_, fun p => ?_,
    fun p => ?_⟩
  · simp only [OrderIso.refl_apply, nnDist_zero_prod, exampleV]
    exact max_le (le_max_of_le_right (le_mul_of_one_le_left zero_le one_le_two))
      (le_max_left _ _)
  · simp only [OrderIso.mulLeft₀_apply, nnDist_zero_prod, exampleV]
    exact max_le ((le_max_right _ _).trans (le_mul_of_one_le_left zero_le one_le_two))
      (mul_le_mul_right (le_max_left _ _) 2)
  · have h2 : Real.nnabs (2 * p.1) = 2 * Real.nnabs p.1 := by
      apply NNReal.eq; simp
    simp [exampleV, exampleMap, h2]

/-- **The origin is stable** for `F (x, y) = (0, 2x)`, by Theorem 1 applied to `exampleV`. -/
theorem example_stable : DiscreteStable exampleMap (0 : ℝ × ℝ) :=
  (discreteStable_iff_exists_lyapunov _ _).2 ⟨exampleV, example_lyapunov⟩

/-- The norm is not a Lyapunov function here: `F` moves `(1, 0)` away from the origin. This is
why the example is not an instance of Proposition 1. -/
theorem example_norm_not_decrescent :
    ¬ ∀ p : ℝ × ℝ, nnDist (exampleMap p) 0 ≤ nnDist p 0 := by
  intro h
  have := h (1, 0)
  simp only [nnDist_zero_prod, exampleMap] at this
  norm_num at this

end LeanInterp.CategoricalLyapunov.TypeSetting
