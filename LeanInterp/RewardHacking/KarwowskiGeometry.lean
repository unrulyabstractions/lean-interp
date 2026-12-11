import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The geometry behind Goodhart's law in RL (Karwowski et al. 2023, Appendix B)

The paper reduces optimal stopping to a question about angles. A policy change moves the
occupancy vector by `d`. A reward `r` gains by `⟪r, d⟫`. The proxy reward is `r₁`. We ask
whether some reward `r` within angle `θ` of the proxy loses, that is `⟪r, d⟫ < 0`.

This file proves the answer in any real inner product space `E`, the space where the projected
rewards live: such a reward exists exactly when `⟪r₁, d⟫ < sin θ ‖r₁‖ ‖d‖`.

**A correction to the printed statement.** The paper states this for every `θ ∈ [0, π]`. It is
true for `θ ∈ [0, π/2]`. For `θ > π/2` it fails: take `d = r₁`. The proxy gains, so the
right-hand side `sin θ ‖r₁‖²` is smaller than the left-hand side `‖r₁‖²` for any `θ`, yet at
`θ = π` the reward `-r₁` is within angle `π` and loses. We prove the statement for
`θ ≤ π/2` and the failure above it. The paper's proof assumes `π/2 - θ ≥ 0` when it passes from
`angle > π/2 - θ` to `cos < sin θ`. `KarwowskiMDPCounterexample.lean` builds the same failure
in an actual MDP, for every `θ ∈ (π/2, π]`.

Main declarations:

* `inner_lt_of_angle_le`, `exists_angle_le_inner_neg`: the two halves, on unit vectors.
* `exists_reward_decreasing_iff`: **Theorem 1** (Optimal Stopping), for `θ ≤ π/2`.
* `theorem1_fails_above_half_pi`: the failure for `θ = π`.
* `exists_rotation`, `exists_angle_le_inner_neg`: the rotation that builds the worst-case
  reward, used by `KarwowskiRegularizer.lean` for Proposition 4.
-/

open InnerProductGeometry Real

namespace RewardHacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cosine of the angle between unit vectors is their inner product. -/
theorem inner_eq_cos_angle {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    inner ℝ a b = Real.cos (angle a b) := by
  rw [cos_angle, ha, hb]; simp

/-- **First half of Theorem 1, on unit vectors.** If a unit vector `b` is within angle `θ ≤ π/2`
of a unit vector `a` and loses along `d` (`⟪b, d⟫ < 0`), then `a` gains less than `sin θ ‖d‖`
along `d`. -/
theorem inner_lt_of_angle_le {a b d : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {θ : ℝ}
    (hθ : θ ≤ π / 2) (hang : angle a b ≤ θ) (hbd : inner ℝ b d < 0) :
    inner ℝ a d < Real.sin θ * ‖d‖ := by
  have hθ0 : 0 ≤ θ := (angle_nonneg a b).trans hang
  have hcos : Real.cos θ ≤ inner ℝ a b := by
    rw [inner_eq_cos_angle ha hb]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg a b) (by linarith [Real.pi_pos]) hang
  have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  set g := inner ℝ a b with hg
  set v := a - g • b with hv
  have hvb : inner ℝ v b = 0 := by
    simp only [hv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, hg]
    rw [real_inner_comm]; ring
  have hvn : ‖v‖ ^ 2 = 1 - g ^ 2 := by
    rw [hv, norm_sub_sq_real, norm_smul, mul_pow, real_inner_smul_right, ha, hb, ← hg]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hvle : ‖v‖ ≤ Real.sin θ := by
    refine le_of_sq_le_sq ?_ hsin0
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_self_le_mul_self hcos0 hcos]
  have hsplit : inner ℝ a d = g * inner ℝ b d + inner ℝ v d := by
    simp only [hv, inner_sub_left, real_inner_smul_left]; ring
  have hvd : inner ℝ v d ≤ Real.sin θ * ‖d‖ :=
    (real_inner_le_norm v d).trans (mul_le_mul_of_nonneg_right hvle (norm_nonneg d))
  rcases (hcos0.trans hcos).lt_or_eq with hgpos | hg0
  · nlinarith [mul_neg_of_pos_of_neg hgpos hbd]
  · -- `g = 0`: then `θ = π/2`, `v = a`, and we need `⟪a, d⟫ < ‖d‖`
    have hc0 : Real.cos θ = 0 := le_antisymm (hg0 ▸ hcos) hcos0
    have hs1 : Real.sin θ = 1 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hc0] at this
      nlinarith
    have hva : v = a := by simp [hv, ← hg0]
    rw [hs1, one_mul]
    rw [hs1, one_mul, hva] at hvd
    refine hvd.lt_of_ne fun h => ?_
    have hcol := inner_eq_norm_mul_iff_real.1
      (show inner ℝ a d = ‖a‖ * ‖d‖ by rw [ha, one_mul]; exact h)
    have hd : d = ‖d‖ • a := by simpa [ha] using hcol.symm
    have h2 : inner ℝ b d = inner ℝ b (‖d‖ • a) := by rw [← hd]
    have hba : inner ℝ b a = 0 := by rw [real_inner_comm, ← hg, ← hg0]
    rw [real_inner_smul_right, hba, mul_zero] at h2
    rw [h2] at hbd
    exact lt_irrefl _ hbd

/-- The algebra of the construction below. For `0 ≤ θ ≤ π/2`, `p > 0` and
`c < sin θ √(c² + p²)`, we get `c cos θ < sin θ p`. -/
theorem mul_cos_lt_mul_sin {c p θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ π / 2) (hp : 0 < p)
    (h : c < Real.sin θ * √(c ^ 2 + p ^ 2)) : c * Real.cos θ < Real.sin θ * p := by
  have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsc := Real.sin_sq_add_cos_sq θ
  rcases hsin0.lt_or_eq with hs | hs
  · rcases le_or_gt c 0 with hc | hc
    · nlinarith [mul_nonneg (neg_nonneg.2 hc) hcos0, mul_pos hs hp]
    · have hsq : c ^ 2 < Real.sin θ ^ 2 * (c ^ 2 + p ^ 2) := by
        have := pow_lt_pow_left₀ h hc.le (by norm_num : (2 : ℕ) ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
      have : (c * Real.cos θ) ^ 2 < (Real.sin θ * p) ^ 2 := by nlinarith
      exact (abs_lt_of_sq_lt_sq' this (by positivity)).2
  · rw [← hs] at h
    have hc1 : Real.cos θ = 1 := by
      have : Real.cos θ ^ 2 = 1 := by rw [← hs] at hsc; nlinarith
      nlinarith
    rw [hc1, ← hs]; nlinarith

/-- **Rotation away from `d`.** Let `a` be a unit vector and let `d` have a part orthogonal to
`a` of length `p > 0`. For every `0 ≤ θ ≤ π`, rotating `a` by `θ` inside the plane of `a` and `d`
and away from `d` gives a unit vector `r` at angle exactly `θ` from `a` with
`⟪r, d⟫ = cos θ ⟪a, d⟫ - sin θ p`. This is the worst case among all vectors within angle `θ`. -/
theorem exists_rotation {a d : E} (ha : ‖a‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ π)
    (hp : 0 < ‖d - inner ℝ a d • a‖) :
    ∃ r : E, ‖r‖ = 1 ∧ angle r a = θ ∧
      inner ℝ r d = Real.cos θ * inner ℝ a d - Real.sin θ * ‖d - inner ℝ a d • a‖ := by
  set c := inner ℝ a d with hc
  set e := d - c • a with he
  set p := ‖e‖ with hpdef
  have hae : inner ℝ a e = 0 := by
    simp only [he, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hc]
    ring
  have hd : d = c • a + e := by simp [he]
  set w := p⁻¹ • e with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have haw : inner ℝ a w = 0 := by rw [hw, real_inner_smul_right, hae, mul_zero]
  have hwd : inner ℝ w d = p := by
    have : inner ℝ e d = p ^ 2 := by
      conv_lhs => rw [hd]
      rw [inner_add_right, real_inner_smul_right, real_inner_comm, hae, mul_zero, zero_add,
        real_inner_self_eq_norm_sq]
    rw [hw, real_inner_smul_left, this]; field_simp
  set r := Real.cos θ • a - Real.sin θ • w with hr
  have hrn : ‖r‖ = 1 := by
    have : ‖r‖ ^ 2 = 1 := by
      rw [hr, norm_sub_sq_real, norm_smul, norm_smul, ha, hwn, real_inner_smul_left,
        real_inner_smul_right, haw]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, sub_zero, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg r]
  have hra : inner ℝ r a = Real.cos θ := by
    rw [hr, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, real_inner_comm, haw]
    ring
  refine ⟨r, hrn, ?_, ?_⟩
  · rw [angle, hra, hrn, ha, one_mul, div_one, Real.arccos_cos hθ0 hθ]
  · rw [hr, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hwd, hc]

/-- **Second half of Theorem 1, on a unit vector.** If a unit vector `a` gains less than
`sin θ ‖d‖` along `d`, some unit vector within angle `θ` of `a` loses along `d`. The loser is
`a` rotated by `θ` in the plane of `a` and `d`, away from `d`. -/
theorem exists_angle_le_inner_neg {a d : E} (ha : ‖a‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ π / 2) (h : inner ℝ a d < Real.sin θ * ‖d‖) :
    ∃ r : E, ‖r‖ = 1 ∧ angle r a ≤ θ ∧ inner ℝ r d < 0 := by
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  set c := inner ℝ a d with hc
  set e := d - c • a with he
  have hae : inner ℝ a e = 0 := by
    simp only [he, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hc]
    ring
  have hd : d = c • a + e := by simp [he]
  have hnorm : ‖d‖ ^ 2 = c ^ 2 + ‖e‖ ^ 2 := by
    rw [hd, norm_add_sq_real, real_inner_smul_left, hae, norm_smul, ha]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
  rcases (norm_nonneg e).lt_or_eq with hp | hp
  · obtain ⟨r, hrn, hang, hrd⟩ :=
      exists_rotation ha hθ0 (by linarith [Real.pi_pos]) hp
    refine ⟨r, hrn, hang.le, ?_⟩
    have hlt := mul_cos_lt_mul_sin hθ0 hθ hp (by
      rw [← Real.sqrt_sq (norm_nonneg d), hnorm] at h; exact h)
    rw [hrd]; linarith
  · -- `e = 0`, so `d` is a multiple of `a` and `a` itself already loses
    have he0 : e = 0 := (norm_eq_zero.1 hp.symm)
    have hdc : d = c • a := by rw [hd, he0, add_zero]
    have hdn : ‖d‖ = |c| := by rw [hdc, norm_smul, ha, mul_one, Real.norm_eq_abs]
    refine ⟨a, ha, by rw [angle_self (by rintro rfl; simp at ha)]; exact hθ0, ?_⟩
    rw [← hc]
    rw [hdn] at h
    rcases lt_trichotomy c 0 with hneg | hzero | hpos
    · exact hneg
    · rw [hzero, abs_zero, mul_zero] at h; exact absurd h (lt_irrefl _)
    · rw [abs_of_pos hpos] at h; nlinarith

/-- **Theorem 1** (Optimal Stopping, Karwowski et al. 2023), for `0 ≤ θ ≤ π/2`.
In the space of projected rewards, `d` is the change in occupancy vector between two policies
and `r₁` the proxy. Some reward `r` within angle `θ` of the proxy has a **lower** return on the
second policy than on the first (`⟪r, d⟫ < 0`) exactly when the proxy's gain per unit of
distance is below `sin θ` times the proxy's size:
`⟪r₁, d⟫ / ‖d‖ < sin θ ‖r₁‖`. -/
theorem exists_reward_decreasing_iff {r₁ d : E} (hr₁ : r₁ ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ π / 2) :
    (∃ r : E, r ≠ 0 ∧ angle r r₁ ≤ θ ∧ inner ℝ r d < 0) ↔
      inner ℝ r₁ d < Real.sin θ * ‖r₁‖ * ‖d‖ := by
  have hn₁ : 0 < ‖r₁‖ := norm_pos_iff.2 hr₁
  have ha : ‖(‖r₁‖⁻¹ : ℝ) • r₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn₁.ne']
  have hinner : inner ℝ r₁ d = ‖r₁‖ * inner ℝ ((‖r₁‖⁻¹ : ℝ) • r₁) d := by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn₁.ne', one_mul]
  constructor
  · rintro ⟨r, hr, hang, hrd⟩
    have hn : 0 < ‖r‖ := norm_pos_iff.2 hr
    have hb : ‖(‖r‖⁻¹ : ℝ) • r‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hang' : angle ((‖r₁‖⁻¹ : ℝ) • r₁) ((‖r‖⁻¹ : ℝ) • r) ≤ θ := by
      rw [angle_smul_left_of_pos _ _ (inv_pos.2 hn₁), angle_smul_right_of_pos _ _ (inv_pos.2 hn),
        angle_comm]
      exact hang
    have hbd : inner ℝ ((‖r‖⁻¹ : ℝ) • r) d < 0 := by
      rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg (inv_pos.2 hn) hrd
    have := inner_lt_of_angle_le ha hb hθ hang' hbd
    rw [hinner]
    nlinarith
  · intro h
    have h' : inner ℝ ((‖r₁‖⁻¹ : ℝ) • r₁) d < Real.sin θ * ‖d‖ := by
      rw [hinner] at h
      refine lt_of_mul_lt_mul_left ?_ hn₁.le
      linarith
    obtain ⟨r, hrn, hang, hrd⟩ := exists_angle_le_inner_neg ha hθ0 hθ h'
    refine ⟨r, fun h0 => by simp [h0] at hrn, ?_, hrd⟩
    rwa [angle_smul_right_of_pos _ _ (inv_pos.2 hn₁)] at hang

/-- **Theorem 1 fails above `π/2`.** Take the one-dimensional space `ℝ`, the proxy `r₁ = 1`, the
change `d = 1` and `θ = π`. The proxy gains `1 > 0 = sin π ‖r₁‖ ‖d‖`, so the inequality of the
theorem is false. But `r = -1` is at angle `π` from the proxy and loses along `d`. The
equivalence of `exists_reward_decreasing_iff` therefore needs `θ ≤ π/2`.
`karwowski_theorem1_fails_in_mdp` repeats this inside a finite MDP. -/
theorem theorem1_fails_above_half_pi :
    (∃ r : ℝ, r ≠ 0 ∧ angle r (1 : ℝ) ≤ π ∧ inner ℝ r (1 : ℝ) < 0) ∧
      ¬ inner ℝ (1 : ℝ) (1 : ℝ) < Real.sin π * ‖(1 : ℝ)‖ * ‖(1 : ℝ)‖ := by
  refine ⟨⟨-1, by norm_num, angle_le_pi _ _, by simp⟩, ?_⟩
  simp

end RewardHacking
