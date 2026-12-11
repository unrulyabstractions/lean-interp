import LeanInterp.RewardHacking.KarwowskiGeometry
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The worst-case regularizer (Karwowski et al. 2023, Proposition 4)

Suppose the designer only knows that the true reward lies in the **reward cone**
`F = {r : ‖r‖ = ‖r₁‖, angle r r₁ ≤ θ}` around the proxy `r₁`. A pessimist scores a policy with
occupancy vector `η` by its worst return over the cone, `min_{r ∈ F} ⟪η, r⟫`.

We compute this minimum in closed form. With `α` the angle between `η` and `r₁`,
`min_{r ∈ F} ⟪η, r⟫ = ‖η‖ ‖r₁‖ cos(α + θ)`. We then rewrite it as the paper's objective: the
proxy return minus a penalty that grows with the angle between `η` and the proxy,
`cos θ · (⟪η, r₁⟫ - tan θ ‖r₁‖ ‖η‖ sin α)`. Since `cos θ > 0`, maximizing one maximizes the other.

**Two hypotheses the paper leaves implicit.** The formula needs `α + θ ≤ π`. Otherwise the cone
contains `-η` and the minimum is `-‖η‖ ‖r₁‖`, which the formula does not give. Attaining the
minimum also needs `η` not parallel to `r₁`.

**Not proved.** The paper's claim that each local maximum of the objective is a global one is
not formalized.

Main declarations: `rewardCone`, `inner_ge_of_mem_rewardCone`, `exists_mem_rewardCone_eq`,
`isLeast_inner_rewardCone`, `worstCase_eq_objective`.
-/

open InnerProductGeometry Real

namespace RewardHacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **reward cone** `F_R^θ` of Proposition 4: rewards of the same size as the proxy `r₁`
that lie within angle `θ` of it. -/
def rewardCone (r₁ : E) (θ : ℝ) : Set E := {r | ‖r‖ = ‖r₁‖ ∧ angle r r₁ ≤ θ}

/-- **Lower bound.** If `α + θ ≤ π`, every reward in the cone returns at least
`‖η‖ ‖r₁‖ cos(α + θ)` on `η`, because the angle between `η` and `r` is at most `α + θ`. -/
theorem inner_ge_of_mem_rewardCone {η r₁ r : E} {θ : ℝ} (hα : angle η r₁ + θ ≤ π)
    (hr : r ∈ rewardCone r₁ θ) :
    ‖η‖ * ‖r₁‖ * Real.cos (angle η r₁ + θ) ≤ inner ℝ η r := by
  have h1 := angle_le_angle_add_angle η r₁ r
  have h2 : angle r₁ r ≤ θ := by rw [angle_comm]; exact hr.2
  have hcos : Real.cos (angle η r₁ + θ) ≤ Real.cos (angle η r) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hα (h1.trans (by linarith))
  have key := cos_angle_mul_norm_mul_norm η r
  rw [hr.1] at key
  nlinarith [mul_nonneg (norm_nonneg η) (norm_nonneg r₁)]

/-- **The bound is attained.** If `η` is not parallel to `r₁` (the part of `η` orthogonal to the
unit proxy has positive length) there is a reward in the cone returning exactly
`‖η‖ ‖r₁‖ cos(α + θ)`. -/
theorem exists_mem_rewardCone_eq {η r₁ : E} (hr₁ : r₁ ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ π)
    (hp : 0 < ‖η - inner ℝ ((‖r₁‖⁻¹ : ℝ) • r₁) η • ((‖r₁‖⁻¹ : ℝ) • r₁)‖) :
    ∃ r ∈ rewardCone r₁ θ,
      inner ℝ η r = ‖η‖ * ‖r₁‖ * Real.cos (angle η r₁ + θ) := by
  have hn₁ : 0 < ‖r₁‖ := norm_pos_iff.2 hr₁
  set a : E := (‖r₁‖⁻¹ : ℝ) • r₁ with ha_def
  have ha : ‖a‖ = 1 := by rw [ha_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn₁.ne']
  obtain ⟨r', hr'n, hr'a, hr'd⟩ := exists_rotation (d := η) ha hθ0 hθ hp
  set c := inner ℝ a η with hc
  set p := ‖η - c • a‖ with hpdef
  -- the components of `η` in terms of the angle `α`
  have hcα : c = ‖η‖ * Real.cos (angle η r₁) := by
    have := cos_angle_mul_norm_mul_norm η r₁
    rw [hc, ha_def, real_inner_smul_left, real_inner_comm, ← this]
    field_simp
  have hpα : p = ‖η‖ * Real.sin (angle η r₁) := by
    have hsq : p ^ 2 = ‖η‖ ^ 2 - c ^ 2 := by
      have hae : inner ℝ a (η - c • a) = 0 := by
        simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hc]
        ring
      have hd : η = c • a + (η - c • a) := by simp
      have := norm_add_sq_real (c • a) (η - c • a)
      rw [← hd, real_inner_smul_left, hae, norm_smul, ha] at this
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs] at this
      rw [hpdef]; linarith
    have hsin0 : 0 ≤ Real.sin (angle η r₁) := Real.sin_nonneg_of_nonneg_of_le_pi
      (angle_nonneg _ _) (angle_le_pi _ _)
    have : p ^ 2 = (‖η‖ * Real.sin (angle η r₁)) ^ 2 := by
      rw [hsq, hcα, mul_pow, mul_pow]; nlinarith [Real.sin_sq_add_cos_sq (angle η r₁)]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hsin0)).1 this
  refine ⟨‖r₁‖ • r', ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, hr'n, norm_norm, mul_one]
  · rw [angle_smul_left_of_pos _ _ hn₁]
    have : angle r' r₁ = θ := by
      rw [← hr'a, ha_def, angle_smul_right_of_pos _ _ (inv_pos.2 hn₁)]
    exact this.le
  · rw [real_inner_smul_right, real_inner_comm, hr'd, hcα, hpα, Real.cos_add]
    ring

/-- **Proposition 4, the closed form.** Let `η ≠ 0` and `r₁ ≠ 0` with `α + θ ≤ π`, and let
`η` be not parallel to `r₁`. Then the worst return of `η` over the reward cone is exactly
`‖η‖ ‖r₁‖ cos(α + θ)`, where `α` is the angle between `η` and `r₁`. -/
theorem isLeast_inner_rewardCone {η r₁ : E} (hr₁ : r₁ ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hα : angle η r₁ + θ ≤ π)
    (hp : 0 < ‖η - inner ℝ ((‖r₁‖⁻¹ : ℝ) • r₁) η • ((‖r₁‖⁻¹ : ℝ) • r₁)‖) :
    IsLeast {x | ∃ r ∈ rewardCone r₁ θ, x = inner ℝ η r}
      (‖η‖ * ‖r₁‖ * Real.cos (angle η r₁ + θ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, h⟩ := exists_mem_rewardCone_eq (η := η) hr₁ hθ0
      (by linarith [angle_nonneg η r₁]) hp
    exact ⟨r, hr, h.symm⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact inner_ge_of_mem_rewardCone hα hr

/-- **Proposition 4, the regularized objective.** For `θ < π/2`, the worst-case return equals
`cos θ` times the proxy return minus `tan θ ‖r₁‖ ‖η‖ sin α`. This is the paper's
`J_{R₁}(π) - κ ‖η^π‖ sin(arg(η^π, R₁))` with `κ = tan θ ‖r₁‖`, scaled by `cos θ > 0`. So a policy
maximizes the worst case over the cone exactly when it maximizes that objective. -/
theorem worstCase_eq_objective (η r₁ : E) {θ : ℝ} (hθ : θ < π / 2) (hθ0 : 0 ≤ θ) :
    ‖η‖ * ‖r₁‖ * Real.cos (angle η r₁ + θ) =
      Real.cos θ * (inner ℝ η r₁ - Real.tan θ * ‖r₁‖ * (‖η‖ * Real.sin (angle η r₁))) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  rw [Real.cos_add, Real.tan_eq_sin_div_cos, ← cos_angle_mul_norm_mul_norm η r₁]
  field_simp

end RewardHacking
