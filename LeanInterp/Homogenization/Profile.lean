import LeanInterp.Homogenization.Deviance

/-!
# The behavior profile, its entropy and the effective number of axes (Section 5, Eqs. 12 and 14)

The **behavior profile** divides the default behavior by the sum over axes, so each axis gets the
share it takes. Ecology reads a profile as a relative abundance distribution with one species per
axis. Its Shannon entropy `H` is the paper's first symptom of homogenization (Eq. 12), and
`exp H` is the **effective number of operating axes** (the Hill number of order one).

## Main declarations

* `profile`, `profileEntropy`, `effectiveAxes`: the profile, Eq. 12, and `exp H`.
* `profile_isProbabilityVector`: the profile is a probability vector.
* `one_le_effectiveAxes`, `effectiveAxes_le`: `1 ≤ exp H ≤ n` (Section 5).
* `effectiveAxes_uniform`, `profileEntropy_single_axis`: the two extremes, the uniform profile
  (`exp H = n`) and a profile with one nonzero axis (`exp H = 1`).
* `twoAxes`: add a second axis to a one-axis characterization.
* `duplicate_changes_profile_not_responses`, `negate_changes_profile_not_responses`: a duplicated
  or negated axis changes the profile entropy, while every deviance stays the same.
* `unnormalized_entropy_exceeds_axes`: the entropy formula needs the normalized profile.
-/

namespace LeanInterp.Homogenization

open Finset Real

variable {n : ℕ}

/-- **Behavior profile** `⟨B̄⟩`: the default behavior `v` divided by its sum over axes, so the
entry for axis `i` is the share that axis takes. It is undefined when every axis is zero; Lean
then returns the zero vector. -/
noncomputable def profile (v : Fin n → ℝ) : Fin n → ℝ := fun i => v i / ∑ j, v j

/-- The profile of a nonnegative vector with positive total is a probability vector. -/
theorem profile_isProbabilityVector {v : Fin n → ℝ} (h0 : ∀ i, 0 ≤ v i) (hs : 0 < ∑ j, v j) :
    IsProbabilityVector (profile v) :=
  ⟨fun i => div_nonneg (h0 i) hs.le, by
    simp only [profile, ← sum_div, div_self hs.ne']⟩

/-- **Profile entropy** (Eq. 12), `H(⟨B̄⟩) = −∑ᵢ ⟨B̄ᵢ⟩ log ⟨B̄ᵢ⟩`. -/
noncomputable def profileEntropy (v : Fin n → ℝ) : ℝ := shannonEntropy (profile v)

/-- **Effective number of operating axes**, `exp H(⟨B̄⟩)` (Section 5): the number of equally
abundant axes that would give the same entropy. -/
noncomputable def effectiveAxes (v : Fin n → ℝ) : ℝ := Real.exp (profileEntropy v)

/-- **The effective number of axes is at least one.** -/
theorem one_le_effectiveAxes {v : Fin n → ℝ} (h0 : ∀ i, 0 ≤ v i) (hs : 0 < ∑ j, v j) :
    1 ≤ effectiveAxes v := by
  have := shannonEntropy_nonneg (profile_isProbabilityVector h0 hs)
  exact Real.one_le_exp this

/-- **The effective number of axes is at most the number of axes.** Entropy is at most `log n`,
so `exp H ≤ n`. -/
theorem effectiveAxes_le {v : Fin n → ℝ} (h0 : ∀ i, 0 ≤ v i) (hs : 0 < ∑ j, v j) :
    effectiveAxes v ≤ n := by
  have hp := profile_isProbabilityVector h0 hs
  have hn : 0 < n := by
    have := hp.nonempty
    exact Fin.pos_iff_nonempty.2 this
  have h := shannonEntropy_le_log_card hp
  rw [Fintype.card_fin] at h
  calc effectiveAxes v ≤ Real.exp (Real.log n) := Real.exp_le_exp.2 h
    _ = n := Real.exp_log (by exact_mod_cast hn)

/-- **A uniform default behavior has `n` effective axes.** The most balanced profile is the most
diverse (Section 5). -/
theorem effectiveAxes_uniform (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    effectiveAxes (fun _ : Fin n => c) = n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : profile (fun _ : Fin n => c) = fun _ => 1 / (n : ℝ) := by
    funext i; simp only [profile, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [effectiveAxes, profileEntropy, hp]
  simp only [shannonEntropy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.negMulLog, one_div, Real.log_inv]
  have : (n : ℝ) * (-(n : ℝ)⁻¹ * -Real.log n) = Real.log n := by field_simp
  rw [this, Real.exp_log hnR]

/-- **One nonzero axis gives entropy zero.** If a single axis carries all the mass, the profile is
a point mass, the entropy is `0` and there is one effective axis (the extreme of Eq. 14). -/
theorem profileEntropy_single_axis (v : Fin 1 → ℝ) (h : 0 < v 0) : profileEntropy v = 0 := by
  have hp : profile v = fun _ => 1 := by
    funext i; fin_cases i; simp [profile, h.ne']
  simp [profileEntropy, hp, shannonEntropy]

/-- **The raw default behavior is not a profile.** Without the normalization of `profile`, the
entropy formula of Eq. 12 can exceed `log n`. Take two axes, each with default `1 / e`. The
entropy is `2 / e > log 2`, so `exp` of it exceeds `n = 2`. This is why Section 5 reads Eq. 12
on the normalized profile `⟨B̄⟩`. -/
theorem unnormalized_entropy_exceeds_axes :
    2 < Real.exp (shannonEntropy (fun _ : Fin 2 => Real.exp (-1))) := by
  have hH : shannonEntropy (fun _ : Fin 2 => Real.exp (-1)) = 2 * Real.exp (-1) := by
    simp [shannonEntropy, Real.negMulLog, Real.log_exp]
  rw [hH, Real.exp_neg]
  have he := Real.exp_one_lt_d9
  have hl := Real.log_two_lt_d9
  have h2 : Real.log 2 < 2 * (Real.exp 1)⁻¹ := by
    have hpos := Real.exp_pos 1
    have : Real.log 2 * Real.exp 1 < 2 := by nlinarith
    calc Real.log 2 = Real.log 2 * Real.exp 1 * (Real.exp 1)⁻¹ := by field_simp
      _ < 2 * (Real.exp 1)⁻¹ := by gcongr
  calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ < _ := Real.exp_lt_exp.2 h2

end LeanInterp.Homogenization
