import Mathlib

/-!
# Scaling laws for reward model overoptimization (Gao, Schulman and Hilton, 2022)

**These are empirical fits, not theorems of the paper.** The paper trains a policy against a
learned proxy reward model and measures a "gold" reward model's score. It reports that the gold
score follows a simple curve in the distance `d = sqrt(KL)` between the optimized policy and the
initial policy (Section 1, page 2):

* best-of-n sampling: `R_bon(d) = d (α - β d)`,
* reinforcement learning: `R_RL(d) = d (α - β log d)`, with `R(0) := 0`.

The coefficients `α` and `β` depend on the reward model size and data. The paper fits them to
data. It does not prove anything about these curves. The paper also says it could not fit the
proxy score ("we were unable to obtain a satisfactory fit", Section 3.1), so we state no proxy
form.

What we prove is only the elementary calculus of the two fitted forms, assuming `α, β > 0`:
each has a unique maximizer, rises before it and falls after it, and tends to `-∞`. This is the
mathematical shape that the paper calls overoptimization. We also prove facts about the paper's
closed form for the best-of-n KL divergence, `KL_bon(n) = log n - (n - 1) / n`
(Section 1, citing Stiennon et al.): it is `0` at `n = 1`, strictly increasing and unbounded.

Main declarations:

* `bonGold`, `rlGold`: the two fitted gold-score curves (defined).
* `bonGold_le_max`, `bonGold_eq_max_iff`: unique maximizer `d = α / (2 β)`, value `α² / (4 β)`.
* `bonGold_strictMonoOn`, `bonGold_strictAntiOn`, `bonGold_tendsto_atBot`.
* `hasDerivAt_bonGold_zero`: slope `α` at the origin.
* `bonMax_antitone_beta`: a smaller `β` (a larger reward model) gives a higher peak.
* `rlGold_le_max`, `rlGold_eq_max_iff`: unique maximizer `d = exp (α / β - 1)`, value `β d`.
* `rlGold_strictMonoOn`, `rlGold_strictAntiOn`, `rlGold_tendsto_atBot`.
* `klBon`, `klBon_one`, `klBon_strictMonoOn`, `klBon_tendsto_atTop`.
-/

noncomputable section

namespace RewardHacking.Scaling

open Real Filter Set

/-- **Empirical fit** (Gao et al., Section 1): the gold reward of a best-of-n policy at
distance `d = sqrt(KL)` from the initial policy is `d (α - β d)`. -/
def bonGold (α β d : ℝ) : ℝ := d * (α - β * d)

/-- **Empirical fit** (Gao et al., Section 1): the gold reward of an RL policy at distance
`d = sqrt(KL)` is `d (α - β log d)`. Lean's `log 0 = 0`, so the value at `0` is `0`, which
matches the paper's convention `R(0) := 0`. -/
def rlGold (α β d : ℝ) : ℝ := d * (α - β * Real.log d)

/-- The paper's convention `R(0) := 0` holds for the best-of-n fit. -/
theorem bonGold_zero (α β : ℝ) : bonGold α β 0 = 0 := by simp [bonGold]

/-- The paper's convention `R(0) := 0` holds for the RL fit. -/
theorem rlGold_zero (α β : ℝ) : rlGold α β 0 = 0 := by simp [rlGold]

/-! ### Best-of-n fit -/

/-- Completing the square: the best-of-n curve is a parabola with peak at `α / (2 β)`. -/
theorem bonGold_eq_peak_sub {α β : ℝ} (hβ : 0 < β) (d : ℝ) :
    bonGold α β d = α ^ 2 / (4 * β) - β * (d - α / (2 * β)) ^ 2 := by
  unfold bonGold
  field_simp
  ring

/-- The best-of-n gold score never exceeds `α² / (4 β)`. -/
theorem bonGold_le_max {α β : ℝ} (hβ : 0 < β) (d : ℝ) :
    bonGold α β d ≤ α ^ 2 / (4 * β) := by
  rw [bonGold_eq_peak_sub hβ]
  nlinarith [sq_nonneg (d - α / (2 * β))]

/-- The best-of-n peak is reached exactly at `d = α / (2 β)`: the maximizer is unique. -/
theorem bonGold_eq_max_iff {α β : ℝ} (hβ : 0 < β) (d : ℝ) :
    bonGold α β d = α ^ 2 / (4 * β) ↔ d = α / (2 * β) := by
  rw [bonGold_eq_peak_sub hβ]
  constructor
  · intro h
    have : β * (d - α / (2 * β)) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hβ.ne'
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
  · intro h
    simp [h]

/-- Before the peak the best-of-n gold score strictly rises with `d`. -/
theorem bonGold_strictMonoOn {α β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (bonGold α β) (Iic (α / (2 * β))) := by
  intro a ha b hb hab
  rw [bonGold_eq_peak_sub hβ, bonGold_eq_peak_sub hβ]
  have ha' : a ≤ α / (2 * β) := ha
  have hb' : b ≤ α / (2 * β) := hb
  nlinarith [mul_pos hβ (sub_pos.mpr hab)]

/-- After the peak the best-of-n gold score strictly falls with `d`. -/
theorem bonGold_strictAntiOn {α β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (bonGold α β) (Ici (α / (2 * β))) := by
  intro a ha b hb hab
  rw [bonGold_eq_peak_sub hβ, bonGold_eq_peak_sub hβ]
  have ha' : α / (2 * β) ≤ a := ha
  nlinarith [mul_pos hβ (sub_pos.mpr hab)]

/-- A line with negative slope tends to `-∞`. Used by both fits. -/
theorem tendsto_sub_mul_atBot {α β : ℝ} {f : ℝ → ℝ} (hβ : 0 < β) (hf : Tendsto f atTop atTop) :
    Tendsto (fun d => α - β * f d) atTop atBot := by
  have h1 : Tendsto (fun d => β * f d) atTop atTop := hf.const_mul_atTop hβ
  have h2 : Tendsto (fun d => -(β * f d) + α) atTop atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp h1)
  exact h2.congr (fun d => by ring)

/-- Unbounded loss: with `β > 0` the best-of-n gold score tends to `-∞` as `d` grows. -/
theorem bonGold_tendsto_atBot {α β : ℝ} (hβ : 0 < β) :
    Tendsto (bonGold α β) atTop atBot :=
  tendsto_id.atTop_mul_atBot₀ (tendsto_sub_mul_atBot hβ tendsto_id)

/-- The slope of the best-of-n fit at the origin is `α`. -/
theorem hasDerivAt_bonGold_zero (α β : ℝ) : HasDerivAt (bonGold α β) α 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul α).sub
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul β)
  have e : bonGold α β = fun d : ℝ => α * id d - β * (id d) ^ 2 := by
    funext d; simp only [bonGold, id]; ring
  rw [e]
  convert h using 1
  simp

/-- A smaller `β` (a larger reward model, in the paper's reading) gives a higher peak. -/
theorem bonMax_antitone_beta {α β₁ β₂ : ℝ} (hα : 0 < α) (h₁ : 0 < β₁) (h : β₁ ≤ β₂) :
    α ^ 2 / (4 * β₂) ≤ α ^ 2 / (4 * β₁) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- A smaller `β` also moves the peak to a larger distance. -/
theorem bonPeak_antitone_beta {α β₁ β₂ : ℝ} (hα : 0 < α) (h₁ : 0 < β₁) (h : β₁ ≤ β₂) :
    α / (2 * β₂) ≤ α / (2 * β₁) := by
  apply div_le_div_of_nonneg_left hα.le (by positivity) (by linarith)

/-- Sanity instance for the two `β` monotonicity lemmas: `α = 2`, `β₁ = 1 ≤ β₂ = 2` gives
peak value `1 ≥ 1/2` and peak position `1 ≥ 1/2`. -/
example : (2 : ℝ) ^ 2 / (4 * 2) ≤ 2 ^ 2 / (4 * 1) ∧ (2 : ℝ) / (2 * 2) ≤ 2 / (2 * 1) :=
  ⟨bonMax_antitone_beta (by norm_num) (by norm_num) (by norm_num),
    bonPeak_antitone_beta (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sanity instance for the best-of-n fit with `α = 2`, `β = 1`: the peak is at `d = 1`
with value `1`, the score at `d = 0` is `0`, and the score at `d = 3` is `-3`. -/
example : bonGold 2 1 1 = 1 ∧ bonGold 2 1 0 = 0 ∧ bonGold 2 1 3 = -3 ∧
    (1 : ℝ) = 2 / (2 * 1) ∧ (1 : ℝ) = 2 ^ 2 / (4 * 1) := by
  norm_num [bonGold]

/-! ### Reinforcement learning fit -/

/-- The distance at which the RL fit peaks. -/
def rlPeak (α β : ℝ) : ℝ := Real.exp (α / β - 1)

theorem rlPeak_pos (α β : ℝ) : 0 < rlPeak α β := Real.exp_pos _

/-- At the peak the RL gold score equals `β` times the peak distance. -/
theorem rlGold_peak {α β : ℝ} (hβ : β ≠ 0) : rlGold α β (rlPeak α β) = β * rlPeak α β := by
  unfold rlGold rlPeak
  rw [Real.log_exp]
  field_simp
  ring

/-- For `d > 0`, the RL gold score is `β d (1 - log (d / d*))` where `d*` is the peak. -/
theorem rlGold_eq {α β : ℝ} (hβ : β ≠ 0) {d : ℝ} (hd : 0 < d) :
    rlGold α β d = β * d * (1 - Real.log (d / rlPeak α β)) := by
  unfold rlGold rlPeak
  rw [Real.log_div hd.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- The RL gold score never exceeds its value `β d*` at the peak, for `d ≥ 0`. -/
theorem rlGold_le_max {α β : ℝ} (hβ : 0 < β) {d : ℝ} (hd : 0 ≤ d) :
    rlGold α β d ≤ β * rlPeak α β := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [rlGold_zero]; exact mul_nonneg hβ.le (rlPeak_pos _ _).le
  · set p := rlPeak α β with hp
    have hp0 : 0 < p := rlPeak_pos _ _
    have hx : 0 < d / p := div_pos hd hp0
    rw [rlGold_eq hβ.ne' hd]
    have key : (d / p) * Real.log (d / p) ≥ d / p - 1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [Real.log_inv] at this
      have h2 : (d / p) * (-Real.log (d / p)) ≤ (d / p) * ((d / p)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left this hx.le
      rw [mul_sub, mul_inv_cancel₀ hx.ne'] at h2
      linarith
    have : d * (1 - Real.log (d / p)) ≤ p := by
      have : d = p * (d / p) := by field_simp
      nlinarith [mul_pos hp0 hx]
    nlinarith

/-- The RL peak is the unique maximizer on `d ≥ 0`. -/
theorem rlGold_eq_max_iff {α β : ℝ} (hβ : 0 < β) {d : ℝ} (hd : 0 ≤ d) :
    rlGold α β d = β * rlPeak α β ↔ d = rlPeak α β := by
  constructor
  · intro h
    rcases hd.eq_or_lt with rfl | hd
    · rw [rlGold_zero] at h
      exact absurd h.symm (mul_pos hβ (rlPeak_pos _ _)).ne'
    · by_contra hne
      set p := rlPeak α β with hp
      have hp0 : 0 < p := rlPeak_pos _ _
      have hx : 0 < d / p := div_pos hd hp0
      have hx1 : d / p ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hp0.ne').mp h1)
      have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) (inv_ne_one.mpr hx1)
      rw [Real.log_inv] at hl
      have h2 : (d / p) * (-Real.log (d / p)) < (d / p) * ((d / p)⁻¹ - 1) :=
        mul_lt_mul_of_pos_left hl hx
      rw [mul_sub, mul_inv_cancel₀ hx.ne'] at h2
      rw [rlGold_eq hβ.ne' hd] at h
      have hd' : d = p * (d / p) := by field_simp
      have : β * d * (1 - Real.log (d / p)) < β * p := by
        have : d * (1 - Real.log (d / p)) < p := by nlinarith [mul_pos hp0 hx]
        nlinarith
      linarith
  · rintro rfl
    exact rlGold_peak hβ.ne'

/-- Derivative of the RL fit for `d > 0`: `α - β log d - β`. -/
theorem hasDerivAt_rlGold {α β d : ℝ} (hd : 0 < d) :
    HasDerivAt (rlGold α β) (α - β * Real.log d - β) d := by
  have h : HasDerivAt (fun x : ℝ => x * (α - β * Real.log x))
      (1 * (α - β * Real.log d) + d * (-(β * d⁻¹))) d :=
    (hasDerivAt_id d).mul (((Real.hasDerivAt_log hd.ne').const_mul β).const_sub α)
  have e : (1 * (α - β * Real.log d) + d * (-(β * d⁻¹))) = α - β * Real.log d - β := by
    field_simp; ring
  rw [e] at h
  exact h

/-- Before the peak the RL gold score strictly rises with `d`. -/
theorem rlGold_strictMonoOn {α β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (rlGold α β) (Ioc 0 (rlPeak α β)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (hasDerivAt_rlGold hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_rlGold hx.1).deriv]
    have : Real.log x < α / β - 1 := by
      rw [← Real.log_exp (α / β - 1)]
      exact Real.log_lt_log hx.1 hx.2
    have h2 : β * Real.log x < β * (α / β - 1) := mul_lt_mul_of_pos_left this hβ
    have : β * (α / β - 1) = α - β := by field_simp
    linarith

/-- After the peak the RL gold score strictly falls with `d`. -/
theorem rlGold_strictAntiOn {α β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (rlGold α β) (Ici (rlPeak α β)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    have : 0 < x := lt_of_lt_of_le (rlPeak_pos _ _) hx
    exact (hasDerivAt_rlGold this).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans (rlPeak_pos _ _) hx
    rw [(hasDerivAt_rlGold hx0).deriv]
    have : α / β - 1 < Real.log x := by
      rw [← Real.log_exp (α / β - 1)]
      exact Real.log_lt_log (rlPeak_pos _ _) hx
    have h2 : β * (α / β - 1) < β * Real.log x := mul_lt_mul_of_pos_left this hβ
    have : β * (α / β - 1) = α - β := by field_simp
    linarith

/-- Unbounded loss: with `β > 0` the RL gold score tends to `-∞` as `d` grows. -/
theorem rlGold_tendsto_atBot {α β : ℝ} (hβ : 0 < β) :
    Tendsto (rlGold α β) atTop atBot :=
  tendsto_id.atTop_mul_atBot₀ (tendsto_sub_mul_atBot hβ Real.tendsto_log_atTop)

/-- Sanity instance for the RL fit with `α = β = 1`: the peak is at `d = exp 0 = 1` with
value `1`, and the score at `d = 1` beats the score at `d = exp 2`, which is `-exp 2`. -/
example : rlPeak 1 1 = 1 ∧ rlGold 1 1 1 = 1 ∧ rlGold 1 1 (Real.exp 2) = -Real.exp 2 := by
  refine ⟨by simp [rlPeak], by simp [rlGold], ?_⟩
  simp only [rlGold, Real.log_exp]
  ring

/-! ### The best-of-n KL divergence -/

/-- **Closed form** (Gao et al., Section 1, citing Stiennon et al.): the KL divergence between
the best-of-n policy and the initial policy is `log n - (n - 1) / n`. We use a real `n`. -/
def klBon (n : ℝ) : ℝ := Real.log n - (n - 1) / n

/-- With one sample there is no optimization, so the KL divergence is `0`. -/
theorem klBon_one : klBon 1 = 0 := by simp [klBon]

/-- Derivative of `klBon` for `n > 0`. -/
theorem hasDerivAt_klBon {n : ℝ} (hn : 0 < n) :
    HasDerivAt klBon ((n - 1) / n ^ 2) n := by
  have h1 := Real.hasDerivAt_log hn.ne'
  have h2 : HasDerivAt (fun x : ℝ => 1 - x⁻¹) (-(-(n ^ 2)⁻¹)) n :=
    (hasDerivAt_inv hn.ne').const_sub 1
  have h := h1.sub h2
  have e : (fun x : ℝ => Real.log x - (1 - x⁻¹)) =ᶠ[nhds n] klBon := by
    filter_upwards [Ioi_mem_nhds hn] with x hx
    have : x ≠ 0 := ne_of_gt hx
    simp only [klBon]; field_simp
  refine (h.congr_of_eventuallyEq e.symm).congr_deriv ?_
  field_simp

/-- More samples means strictly more KL divergence, for `n ≥ 1`. -/
theorem klBon_strictMonoOn : StrictMonoOn klBon (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx
    exact (hasDerivAt_klBon (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_klBon (lt_trans one_pos hx)).deriv]
    have : (1 : ℝ) < x := hx
    have : 0 < x ^ 2 := by positivity
    apply div_pos <;> linarith

/-- The KL divergence is at least `log n - 1`, so it grows without bound. -/
theorem klBon_tendsto_atTop : Tendsto klBon atTop atTop := by
  have h : Tendsto (fun n : ℝ => Real.log n - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ Real.tendsto_log_atTop
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n - 1) / n ≤ 1 := by rw [div_le_one hn]; linarith
  simp only [klBon]
  linarith

/-- The best-of-n KL divergence is nonnegative for `n ≥ 1`. -/
theorem klBon_nonneg {n : ℝ} (hn : 1 ≤ n) : 0 ≤ klBon n := by
  have := klBon_strictMonoOn.monotoneOn (le_refl (1 : ℝ) |> fun h => (show (1:ℝ) ∈ Ici 1 from h))
    (show n ∈ Ici 1 from hn) hn
  rwa [klBon_one] at this

/-- Sanity instance: with `n = 2` samples the KL divergence is `log 2 - 1/2`, which is
positive, so `klBon` is strictly above its value `0` at `n = 1`. -/
example : klBon 2 = Real.log 2 - 1 / 2 ∧ 0 < klBon 2 := by
  have h : klBon 1 < klBon 2 := klBon_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num [klBon], ?_⟩
  rwa [klBon_one] at h

/-- The distance `d = sqrt(KL)` of a best-of-n policy from the initial policy. -/
def bonDist (n : ℝ) : ℝ := Real.sqrt (klBon n)

/-- With more samples the best-of-n distance grows without bound, so the best-of-n gold fit
eventually falls to `-∞` as `n` grows (when `β > 0`). -/
theorem bonGold_bonDist_tendsto_atBot {α β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℝ => bonGold α β (bonDist n)) atTop atBot := by
  have hd : Tendsto bonDist atTop atTop := by
    have := Real.tendsto_sqrt_atTop.comp klBon_tendsto_atTop
    exact this
  exact (bonGold_tendsto_atBot hβ).comp hd

end RewardHacking.Scaling
