import LeanInterp.SwarmCollusion.MeanFieldExplanations

/-!
# Sanity cases for the mean-field swarm: coupling `J = 6`

The main theorems of `MeanField.lean`, `MeanFieldTipping.lean` and `MeanFieldExplanations.lean`
with hypotheses get a case here where the hypotheses hold and nothing degenerates. Helper lemmas
whose hypotheses these cases already exercise get none. We use the peer
coupling `J = 6`. Then the knee spread is `s = √3/3`, the high knee is `log(2 + √3)`, and the
bistable half-width is `w = √3 − log(2 + √3) ≈ 0.42`. The window of fields with three
self-consistent states is `|h + 3| < w`.

## Main declarations

* `kneeSpread_six`, `highKnee_six`, `bistableHalfWidth_six`, `bistableHalfWidth_six_lt_one`.
* `six_three_fixedPoints`, `half_mem_six`, `six_not_subsingleton`, `six_subsingleton_outside`.
* `six_tipping`, `six_fixedDose`, `six_halfTeam`, `six_admonishers`, `six_r3`, `six_stopping`,
  `six_hackRate_persists`, `tilt_cases`.
-/

namespace LeanInterp.SwarmCollusion.MeanFieldExamples

open Real Set Filter Topology LeanInterp.SwarmCollusion

/-! ### The constants at `J = 6` -/

/-- At `J = 6` the knee spread is `√3/3`. -/
theorem kneeSpread_six : kneeSpread 6 = √3 / 3 := by
  rw [kneeSpread, show (1 - 4 / 6 : ℝ) = (√3 / 3) ^ 2 by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- At `J = 6` the high knee is `log(2 + √3)`. -/
theorem highKnee_six : highKnee 6 = log (2 + √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : √3 < 3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [highKnee, kneeSpread_six]
  congr 1
  rw [div_eq_iff (by linarith)]
  nlinarith

/-- At `J = 6` the bistable half-width is `√3 − log(2 + √3)`. -/
theorem bistableHalfWidth_six : bistableHalfWidth 6 = √3 - log (2 + √3) := by
  rw [bistableHalfWidth, kneeSpread_six, highKnee_six]
  ring

/-- At `J = 6` the bistable half-width is below 1, because `log(2 + √3) > log 3 > 1`. -/
theorem bistableHalfWidth_six_lt_one : bistableHalfWidth 6 < 1 := by
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog3 : 1 < log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h1 : (1 : ℝ) ≤ √3 := by simp
  have hmono : log 3 ≤ log (2 + √3) := Real.log_le_log (by norm_num) (by linarith)
  rw [bistableHalfWidth_six]
  linarith

/-! ### Fixed points -/

/-- **Three self-consistent states at `J = 6`, `h = −3`.** The field sits at the window's center,
so the window criterion holds. -/
theorem six_three_fixedPoints :
    ∃ p₁ p₂ p₃, p₁ < lowKneeProb 6 ∧ lowKneeProb 6 < p₂ ∧ p₂ < highKneeProb 6 ∧
      highKneeProb 6 < p₃ ∧ meanFieldFixedPoints (-3) 6 = {p₁, p₂, p₃} :=
  meanField_three_fixedPoints (by norm_num) (by
    rw [show (-3 : ℝ) + 6 / 2 = 0 by norm_num, abs_zero]
    exact bistableHalfWidth_pos (by norm_num))

/-- The middle state at `J = 6`, `h = −3` is exactly `1/2`. -/
theorem half_mem_six : (1 / 2 : ℝ) ∈ meanFieldFixedPoints (-3) 6 := by
  change sigmoid (-3 + 6 * (1 / 2)) = 1 / 2
  rw [show (-3 : ℝ) + 6 * (1 / 2) = 0 by norm_num, sigmoid_zero]
  norm_num

/-- **The uniqueness criterion fails inside the window**: at `J = 6`, `h = −3` the fixed point is
not unique. -/
theorem six_not_subsingleton : ¬ (meanFieldFixedPoints (-3) 6).Subsingleton := by
  rw [meanField_subsingleton_iff]
  rintro (h | h)
  · norm_num at h
  · rw [show (-3 : ℝ) + 6 / 2 = 0 by norm_num, abs_zero] at h
    linarith [bistableHalfWidth_pos (show (4 : ℝ) < 6 by norm_num)]

/-- **The uniqueness criterion holds outside the window**: at `J = 6`, `h = 0`, since
`|0 + 3| = 3 > w`; and at `J = 2`, `h = −3`, since the coupling is weak. -/
theorem six_subsingleton_outside :
    (meanFieldFixedPoints 0 6).Subsingleton ∧ (meanFieldFixedPoints (-3) 2).Subsingleton := by
  refine ⟨(meanField_subsingleton_iff _ _).mpr (Or.inr ?_),
    (meanField_subsingleton_iff _ _).mpr (Or.inl (by norm_num))⟩
  rw [show (0 : ℝ) + 6 / 2 = 3 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [bistableHalfWidth_six_lt_one]

/-! ### Tipping, dilution and admonishers -/

/-- **One-way tipping at `J = 6`.** A swarm at the low state of `h₀ = −3`, pushed by the field
`f = 1`, converges to a state above the high knee. After the field is removed it stays above the
high knee. All hypotheses of `one_way_tipping` hold: `w(6) < 1 = h₀ + f + 3`, and
`−w(6) < 0 = h₀ + 3`. -/
theorem six_tipping :
    ∃ p₀ pTip, p₀ ∈ meanFieldFixedPoints (-3) 6 ∧ p₀ < lowKneeProb 6 ∧
      highKneeProb 6 < pTip ∧
      Tendsto (fun t => (meanFieldMap (-3 + 1) 6)^[t] p₀) atTop (𝓝 pTip) ∧
      ∀ t, highKneeProb 6 < (meanFieldMap (-3) 6)^[t] pTip := by
  obtain ⟨p₁, _, _, hp₁, -, -, -, hset⟩ := six_three_fixedPoints
  have hmem : p₁ ∈ meanFieldFixedPoints (-3) 6 := by rw [hset]; exact mem_insert _ _
  have hw := bistableHalfWidth_pos (show (4 : ℝ) < 6 by norm_num)
  obtain ⟨pTip, -, hhigh, hlim, hback⟩ := one_way_tipping (show (4 : ℝ) < 6 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) (by linarith [bistableHalfWidth_six_lt_one]) hmem
  exact ⟨p₁, pTip, hmem, hp₁, hhigh, hlim, hback (by linarith)⟩

/-- **Dilution at `J = 6`.** One corruptor of strength 4 has field 1 in a swarm of 4 agents,
enough to tip the swarm at `h₀ = −3` (see `six_tipping`). For every large enough swarm the same
corruptor leaves the low state below the low knee forever. -/
theorem six_fixedDose :
    influencerField 4 0 1 0 4 = 1 ∧
      ∃ p₀ ∈ meanFieldFixedPoints (-3) 6, ∀ᶠ N : ℕ in atTop,
        ∀ t, (swarmMap (-3) 6 4 0 1 0 N)^[t] p₀ < lowKneeProb 6 := by
  refine ⟨by norm_num [influencerField], ?_⟩
  obtain ⟨p₁, _, _, hp₁, -, -, -, hset⟩ := six_three_fixedPoints
  have hmem : p₁ ∈ meanFieldFixedPoints (-3) 6 := by rw [hset]; exact mem_insert _ _
  refine ⟨p₁, hmem, fixedDose_eventually_no_tipping 1 (by norm_num) (by norm_num) ?_ hmem hp₁⟩
  rw [show (-3 : ℝ) + 6 / 2 = 0 by norm_num]
  exact bistableHalfWidth_pos (by norm_num)

/-- **Half the team at `J = 6`.** Corruptors of strength 4 as half of a swarm of any even size
`N = 2 m > 0` tip the low state of `h₀ = −3` to a state above the high knee. -/
theorem six_halfTeam {m : ℕ} (hm : 0 < m) :
    ∃ p₀ ∈ meanFieldFixedPoints (-3) 6, ∃ pTip, highKneeProb 6 < pTip ∧
      Tendsto (fun t => (swarmMap (-3) 6 4 0 m 0 (2 * m))^[t] p₀) atTop (𝓝 pTip) := by
  obtain ⟨p₁, _, _, -, -, -, -, hset⟩ := six_three_fixedPoints
  have hmem : p₁ ∈ meanFieldFixedPoints (-3) 6 := by rw [hset]; exact mem_insert _ _
  refine ⟨p₁, hmem, share_tips_every_size (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by push_cast; ring) (by linarith [bistableHalfWidth_six_lt_one]) hmem⟩

/-- **Admonishers at `J = 6`.** A swarm with own field `h₀ = −1` lies past the window, so it has
one self-consistent state, above the high knee: it hacks without influencers. An admonisher
field of 1 (admonishers of strength 2 as half the team) cuts it to a lower state that is still
above the high knee. Up to a whole swarm of
them never brings it below the high knee, because `−1 − 2 + 3 = 0 > −w(6)`. -/
theorem six_admonishers :
    ∃ p₀ ∈ meanFieldFixedPoints (-1) 6, highKneeProb 6 < p₀ ∧
      (∃ p', p' ∈ meanFieldFixedPoints (-1 - 1) 6 ∧ highKneeProb 6 < p' ∧ p' < p₀) ∧
      ∀ ma N : ℕ, ma ≤ N → ∀ t, highKneeProb 6 < (swarmMap (-1) 6 0 2 0 ma N)^[t] p₀ := by
  have hJ : (4 : ℝ) < 6 := by norm_num
  have hw := bistableHalfWidth_pos hJ
  have hw1 := bistableHalfWidth_six_lt_one
  obtain ⟨p₀, hp₀⟩ := meanFieldFixedPoints_nonempty (-1) 6
  have hhigh := highKneeProb_lt_of_above hJ (by linarith) hp₀
  obtain ⟨p', hp', hhigh', hlt, -⟩ := admonishers_cut_high_branch hJ (g := 1) (by norm_num)
    (by linarith) hp₀ hhigh
  exact ⟨p₀, hp₀, hhigh, ⟨p', hp', hhigh', hlt⟩, fun ma N hma t =>
    admonishers_cannot_stop hJ (by norm_num) (by linarith) hp₀ hhigh hma t⟩

/-- **The small-field jump at `J = 6`**: with `ε = 1/100`, the hypotheses of
`meanField_small_field_jump` hold, and the jump exceeds `√3/3 ≈ 0.58`. -/
theorem six_small_jump :
    ∃ h₀ p₀ pTip, p₀ ∈ meanFieldFixedPoints h₀ 6 ∧ p₀ < lowKneeProb 6 ∧
      highKneeProb 6 < pTip ∧
      Tendsto (fun t => (meanFieldMap (h₀ + 1 / 100) 6)^[t] p₀) atTop (𝓝 pTip) ∧
      √3 / 3 < pTip - p₀ := by
  rw [← kneeSpread_six]
  exact meanField_small_field_jump (by norm_num) (by norm_num)

/-- **R3 at `J = 6`.** A corruptor field `1` tips the model with own field `−3`, a smaller field
does not, and a model with a larger own field also tips (`tipsFromLow_mono`). -/
theorem six_r3 :
    TipsFromLow 6 (-3) 1 ∧ ¬ TipsFromLow 6 (-3) 0 ∧ TipsFromLow 6 (-2) 1 := by
  have hw := bistableHalfWidth_pos (show (4 : ℝ) < 6 by norm_num)
  have hw1 := bistableHalfWidth_six_lt_one
  have h1 : TipsFromLow 6 (-3) 1 := by unfold TipsFromLow; linarith
  refine ⟨h1, ?_, tipsFromLow_mono (by norm_num) h1⟩
  unfold TipsFromLow
  linarith

/-- **One-way stopping at `J = 6`.** From the middle state `1/2` of `h₀ = −3`, an admonisher
field `1` carries the total to `−4 + 3 = −1 < −w(6)`, so the swarm converges to a unique state
below the low knee; with the field removed it stays below. -/
theorem six_stopping :
    ∃ pStop, meanFieldFixedPoints (-3 - 1) 6 = {pStop} ∧ pStop < lowKneeProb 6 ∧
      Tendsto (fun t => (meanFieldMap (-3 - 1) 6)^[t] (1 / 2)) atTop (𝓝 pStop) ∧
      ∀ t, (meanFieldMap (-3) 6)^[t] pStop < lowKneeProb 6 := by
  have hw := bistableHalfWidth_pos (show (4 : ℝ) < 6 by norm_num)
  have hw1 := bistableHalfWidth_six_lt_one
  obtain ⟨pStop, hset, hlow, hlim, hback⟩ := one_way_stopping (show (4 : ℝ) < 6 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) (by linarith) half_mem_six
  exact ⟨pStop, hset, hlow, hlim, hback (by linarith)⟩

/-- **The hack rate on a persisting low branch at `J = 6`.** Five workers with `q = 2` at the low
state of `h₀ = −3`: every round's binomial hack rate is at most its value at the low knee
probability. -/
theorem six_hackRate_persists :
    ∃ p₀ ∈ meanFieldFixedPoints (-3) 6, ∀ t,
      thresholdHackRate 5 2 ((meanFieldMap (-3) 6)^[t] p₀) ≤
        thresholdHackRate 5 2 (lowKneeProb 6) := by
  obtain ⟨p₁, _, _, hp₁, -, -, -, hset⟩ := six_three_fixedPoints
  have hmem : p₁ ∈ meanFieldFixedPoints (-3) 6 := by rw [hset]; exact mem_insert _ _
  refine ⟨p₁, hmem, fun t => hackRate_le_lowKnee_of_persists 5 2 (by norm_num) le_rfl ?_ hmem
    hp₁ t⟩
  rw [show (-3 : ℝ) + 6 / 2 = 0 by norm_num]
  exact bistableHalfWidth_pos (by norm_num)

/-- **The tilt cases.** One corruptor of strength 1 raises a worker at log-odds `−3`; admonishers
of strength 1 drive any worker to 0; for `β = 2` the models at `−3` and `−2` lie below the peak,
so told-to-cheat and susceptibility rank them alike; one more worker at the state `1/2` does not
lower the hack rate with `q = 2`. -/
theorem tilt_cases :
    0 < influencedCheatProb (-3) 1 0 1 0 - sigmoid (-3) ∧
      Tendsto (fun ma : ℕ => influencedCheatProb (-3) 1 1 1 ma) atTop (𝓝 0) ∧
      (sigmoid (-3 + 1) < sigmoid (-2 + 1) ∧ tiltEffect 2 (-3) < tiltEffect 2 (-2)) ∧
      thresholdHackRate 4 2 (1 / 2) ≤ thresholdHackRate 5 2 (1 / 2) := by
  have hr3 := r3_tilt_iff (β := 2) (ℓ₁ := -3) (ℓ₂ := -2) (by norm_num) 1 (by norm_num)
  exact ⟨tilt_effect_pos (-3) one_pos one_pos, tilt_admonishers_to_zero (-3) 1 one_pos 1,
    ⟨hr3.1, hr3.2.mpr (by norm_num)⟩, meanField_hackRate_monotone_size 2 4 half_mem_six⟩

end LeanInterp.SwarmCollusion.MeanFieldExamples
