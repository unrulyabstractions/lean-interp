import LeanInterp.RewardHacking.KarwowskiStopping
import LeanInterp.RewardHacking.KarwowskiRegularizer
import LeanInterp.RewardHacking.KarwowskiAngle

/-!
# Sanity checks for the Karwowski et al. geometry

Concrete instances in the Euclidean plane, with numbers, showing that the hypotheses of
Theorem 1 and Proposition 4 hold and the conclusions are not vacuous.

* `sanity_karwowski_theorem1`: proxy `(1, 0)`, a step `(0, -1)` that the proxy does not value.
  For every `θ = π/6` some reward within that angle of the proxy loses on the step.
* `sanity_prop2`: two non-constant rewards that order the whole plane the same way have
  projected angle `0`.
* `sanity_prop4`: for `η = (0, 1)` at angle `π/2` from the proxy and `θ = π/6`, the worst-case
  return over the cone is exactly `-1/2`.
-/

open InnerProductGeometry Real

namespace RewardHacking

/-- The proxy `(1, 0)` is not the zero vector. -/
theorem proxyOne_ne_zero : proxyOne ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at this

/-- **Theorem 1, instance.** The proxy `(1, 0)` gains nothing along `(0, -1)`, so with
`θ = π/6` some plausible reward loses on that step. -/
theorem sanity_karwowski_theorem1 :
    ∃ r : EuclideanSpace ℝ (Fin 2), r ≠ 0 ∧ angle r proxyOne ≤ π / 6 ∧
      inner ℝ r (pt 0 (-1)) < 0 := by
  have hr₁ := proxyOne_ne_zero
  rw [exists_reward_decreasing_iff hr₁ (by positivity) (by linarith [Real.pi_pos])]
  simp [proxyOne, pt, EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_two,
    Real.sin_pi_div_six]

/-- **Proposition 4, instance.** With `η = (0, 1)`, proxy `(1, 0)` and `θ = π/6`, the least
return over the cone is `-1/2`. -/
theorem sanity_prop4 :
    IsLeast {x | ∃ r ∈ rewardCone proxyOne (π / 6), x = inner ℝ (pt 0 1) r} (-1 / 2) := by
  have hr₁ := proxyOne_ne_zero
  have hα : angle (pt 0 1) proxyOne = π / 2 := by
    rw [← inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [proxyOne, pt, PiLp.inner_apply, Fin.sum_univ_two]
  have hn : ‖proxyOne‖ = 1 := by
    simp [proxyOne, pt, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hnη : ‖pt 0 1‖ = 1 := by
    simp [pt, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have := isLeast_inner_rewardCone (η := pt 0 1) hr₁ (θ := π / 6) (by positivity)
    (by rw [hα]; linarith [Real.pi_pos]) (by
      simp [proxyOne, pt, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_eq, hn])
  rw [hα, hn, hnη, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sin_pi_div_six] at this
  have e : (1 : ℝ) * 1 * (0 * Real.cos (π / 6) - 1 * (1 / 2)) = -1 / 2 := by ring
  rwa [e] at this

/-- **Proposition 2, instance.** On the whole plane, the rewards `(1, 0)` and `(2, 0)` are not
constant and order the plane the same way, so their projected angle is `0`. -/
theorem sanity_prop2 :
    projectedAngle (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (pt 1 0) (pt 2 0) = 0 := by
  have hopen : ContainsRelativelyOpen (affineSpan ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
      Set.univ :=
    ⟨Set.univ, isOpen_univ, ⟨0, trivial, subset_affineSpan ℝ _ (Set.mem_univ _)⟩,
      fun _ _ _ => trivial⟩
  have hnt : ∀ c : ℝ, 0 < c →
      ¬ Trivial (fun x => inner ℝ (pt c 0) x) (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro c hc h
    have := h (pt 1 0) trivial 0 trivial
    simp [pt, PiLp.inner_apply, Fin.sum_univ_two] at this
    linarith
  refine projectedAngle_eq_zero_of_equivalent hopen (hnt 1 one_pos) (hnt 2 two_pos) ?_
  intro x _ y _
  simp only [pt, PiLp.inner_apply, Fin.sum_univ_two]
  simp

end RewardHacking
