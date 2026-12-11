import LeanInterp.BehaviorDynamics.XenoCollapse

/-!
# The collapse bound is sharp

`XenoCollapse.lean` proves that a tilt refit survives `k` rounds with probability at most
`(1 - n^{1-m})^k`, and that the expected time to collapse is at most `n^{m-1}`. This file shows
that both bounds are attained by xeno-reproduction itself.

Take two names, four samples and the strength `β = 2 ln 3`. Every refitted model that is not
collapsed has first share `1/4`, `1/2` or `3/4`, and the xeno tilt sends each of them to the
uniform model `(1/2, 1/2)`. So the chain restarts from the uniform model after every round that
does not collapse. From the uniform model one round collapses with probability `2 · (1/2)^4 = 1/8`.

## Main declarations

* `xenoRefit_sample_cases`: after one round the model is collapsed or uniform.
* `xenoSharp_survival`: the survival probability after `k` rounds is exactly `(7/8)^k`, which is
  the bound `(1 - 2^{1-4})^k` of `tiltRefit_uncollapsed_le`.
* `tendsto_xenoSharp_expectedTime`: the expected time to collapse is exactly `8 = 2^{4-1}`, the
  bound of `sum_tiltRefit_uncollapsed_le`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.Bridges

variable {n : ℕ}

/-- The uniform model on two names. -/
noncomputable def halfModel : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The model `(3/4, 1/4)` on two names. -/
noncomputable def threeQuarterModel : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- The recentering strength `β = 2 ln 3`. -/
noncomputable def recenterStrength : ℝ := 2 * log 3

/-- The uniform model is a probability vector. -/
theorem halfModel_isProbabilityVector : IsProbabilityVector halfModel :=
  ⟨fun i => by fin_cases i <;> norm_num [halfModel], by norm_num [halfModel, Fin.sum_univ_two]⟩

/-- The model `(3/4, 1/4)` is a probability vector. -/
theorem threeQuarterModel_isProbabilityVector : IsProbabilityVector threeQuarterModel :=
  ⟨fun i => by fin_cases i <;> norm_num [threeQuarterModel], by
    norm_num [threeQuarterModel, Fin.sum_univ_two]⟩

/-- **The xeno tilt keeps the uniform model**, at every strength: both names have the stray
reward `1/2`. -/
theorem xenoRefit_halfModel (β : ℝ) : xenoRefit twoNames β halfModel = halfModel := by
  have hq0 : halfModel 0 = 1 / 2 := rfl
  have hq1 : halfModel 1 = 1 / 2 := rfl
  have hr0 : strayReward twoNames halfModel 0 = 1 / 2 := by
    rw [strayReward_twoNames halfModel_isProbabilityVector, hq0]; norm_num
  have hr1 : strayReward twoNames halfModel 1 = 1 / 2 := by
    rw [strayReward_twoNames halfModel_isProbabilityVector, hq1]; norm_num
  have hE := exp_pos (β * (1 / 2))
  have hZ : tiltNorm halfModel (strayReward twoNames halfModel) β = exp (β * (1 / 2)) := by
    rw [tiltNorm, Fin.sum_univ_two, hr0, hr1, hq0, hq1]
    ring
  funext i
  rw [xenoRefit, tiltRefit, tilt_eq, hZ]
  fin_cases i
  · simp only [Fin.zero_eta, hr0, hq0]
    field_simp
  · simp only [Fin.mk_one, hr1, hq1]
    field_simp

/-- **The xeno tilt at `β = 2 ln 3` sends `(3/4, 1/4)` to the uniform model**, the mirror image
of `xenoRefit_recenter_example`. -/
theorem xenoRefit_threeQuarterModel :
    xenoRefit twoNames recenterStrength threeQuarterModel = halfModel := by
  have hq0 : threeQuarterModel 0 = 3 / 4 := rfl
  have hq1 : threeQuarterModel 1 = 1 / 4 := rfl
  have hh0 : halfModel 0 = 1 / 2 := rfl
  have hh1 : halfModel 1 = 1 / 2 := rfl
  have hr0 : strayReward twoNames threeQuarterModel 0 = 1 / 4 := by
    rw [strayReward_twoNames threeQuarterModel_isProbabilityVector, hq0]; norm_num
  have hr1 : strayReward twoNames threeQuarterModel 1 = 3 / 4 := by
    rw [strayReward_twoNames threeQuarterModel_isProbabilityVector, hq1]; norm_num
  have he : exp (2 * log 3 * (3 / 4)) = 3 * exp (2 * log 3 * (1 / 4)) := by
    rw [show 2 * log 3 * (3 / 4) = log 3 + 2 * log 3 * (1 / 4) by ring, exp_add,
      exp_log (by norm_num)]
  have hE := exp_pos (2 * log 3 * (1 / 4))
  have hZ : tiltNorm threeQuarterModel (strayReward twoNames threeQuarterModel)
      recenterStrength = 3 / 2 * exp (2 * log 3 * (1 / 4)) := by
    rw [tiltNorm, Fin.sum_univ_two, hr0, hr1, hq0, hq1, recenterStrength, he]
    ring
  funext i
  rw [xenoRefit, tiltRefit, tilt_eq, hZ, recenterStrength]
  fin_cases i
  · simp only [Fin.zero_eta, hr0, hq0, hh0]
    field_simp
    ring
  · simp only [Fin.mk_one, hr1, hq1, hh1]
    rw [he]
    field_simp
    ring

/-- A probability vector on two names is fixed by its first share. -/
theorem eq_of_first_share {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) :
    q = ![q 0, 1 - q 0] := by
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  funext i
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith

/-- The first share of a refit to four samples is a count over four. -/
theorem sampledMessage_four (z : Fin 4 → Fin 2) :
    ∃ c : ℕ, c ≤ 4 ∧ sampledMessage z 0 = c / 4 := by
  classical
  refine ⟨(univ.filter fun j => z j = 0).card, ?_, ?_⟩
  · exact (card_filter_le _ _).trans (by simp)
  · rw [sampledMessage, sum_boole]
    norm_num

/-- **After one round the model is collapsed or uniform.** With two names, four samples and
`β = 2 ln 3`, the xeno refit of every sample is a point mass or `(1/2, 1/2)`. -/
theorem xenoRefit_sample_cases (z : Fin 4 → Fin 2) :
    IsCollapsed (xenoRefit twoNames recenterStrength (sampledMessage z)) ∨
      xenoRefit twoNames recenterStrength (sampledMessage z) = halfModel := by
  have hq := isProbabilityVector_sampledMessage (by norm_num) z
  have hcol := tilt_isCollapsed_iff hq (strayReward twoNames (sampledMessage z)) recenterStrength
  have hform := eq_of_first_share hq
  obtain ⟨c, hc, hval⟩ := sampledMessage_four z
  rw [hval] at hform
  interval_cases c
  · left
    refine hcol.2 ⟨1, ?_⟩
    rw [hform]; norm_num
  · right
    rw [hform, show ![((1 : ℕ) : ℝ) / 4, 1 - ((1 : ℕ) : ℝ) / 4] = quarterModel by
      funext i; fin_cases i <;> norm_num [quarterModel]]
    exact xenoRefit_recenter_example
  · right
    rw [hform, show ![((2 : ℕ) : ℝ) / 4, 1 - ((2 : ℕ) : ℝ) / 4] = halfModel by
      funext i; fin_cases i <;> norm_num [halfModel]]
    exact xenoRefit_halfModel _
  · right
    rw [hform, show ![((3 : ℕ) : ℝ) / 4, 1 - ((3 : ℕ) : ℝ) / 4] = threeQuarterModel by
      funext i; fin_cases i <;> norm_num [threeQuarterModel]]
    exact xenoRefit_threeQuarterModel
  · left
    refine hcol.2 ⟨0, ?_⟩
    rw [hform]; norm_num

/-- From a collapsed model the survival probability stays `0`. -/
theorem refitExpect_uncollapsed_of_isCollapsed {F : (Fin n → ℝ) → Fin n → ℝ} {m : ℕ}
    (hm : 0 < m) (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hfix : ∀ q, IsProbabilityVector q → IsCollapsed q → IsCollapsed (F q)) (k : ℕ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) (h : IsCollapsed p) :
    refitExpect F m k uncollapsed p = 0 := by
  have hup := refit_uncollapsed_le hm hF hfix k hp
  rw [uncollapsed_of_isCollapsed h, mul_zero] at hup
  exact le_antisymm hup (refitExpect_nonneg hF hm k (fun q _ => (uncollapsed_mem q).1) p hp)

/-- **The survival probability is exactly `(7/8)^k`.** Two names, four samples, `β = 2 ln 3`,
uniform start. This attains the bound `(1 - 2^{1-4})^k` of `tiltRefit_uncollapsed_le`. -/
theorem xenoSharp_survival (k : ℕ) :
    refitExpect (xenoRefit twoNames recenterStrength) 4 k uncollapsed halfModel = (7 / 8) ^ k ∧
      (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) ^ (4 - 1) = 7 / 8 := by
  refine ⟨?_, by norm_num⟩
  have hF : ∀ q, IsProbabilityVector q →
      IsProbabilityVector (xenoRefit twoNames recenterStrength q) := fun _ hq =>
    tiltRefit_isProbabilityVector _ _ hq
  have hfix : ∀ q, IsProbabilityVector q → IsCollapsed q →
      IsCollapsed (xenoRefit twoNames recenterStrength q) := fun q hq =>
    (tilt_isCollapsed_iff hq _ _).2
  have hhalf : uncollapsed halfModel = 1 := by
    refine uncollapsed_of_not ?_
    rintro ⟨i, hi⟩
    fin_cases i <;> norm_num [halfModel] at hi
  induction k with
  | zero => simpa using hhalf
  | succ k ih =>
    have hpt : ∀ z : Fin 4 → Fin 2, refitExpect (xenoRefit twoNames recenterStrength) 4 k
        uncollapsed (xenoRefit twoNames recenterStrength (sampledMessage z)) =
        (7 / 8) ^ k * uncollapsed (xenoRefit twoNames recenterStrength (sampledMessage z)) :=
      fun z => by
        rcases xenoRefit_sample_cases z with h | h
        · rw [refitExpect_uncollapsed_of_isCollapsed (by norm_num) hF hfix k
            (hF _ (isProbabilityVector_sampledMessage (by norm_num) z)) h,
            uncollapsed_of_isCollapsed h, mul_zero]
        · rw [h, ih, hhalf, mul_one]
    have hone : refitStep (xenoRefit twoNames recenterStrength) 4 uncollapsed halfModel =
        7 / 8 := by
      rw [xenoRefit, tiltRefit_collapse_one_round (by norm_num) _ _ halfModel_isProbabilityVector]
      norm_num [halfModel, Fin.sum_univ_two]
    rw [refitExpect_succ]
    simp only [hpt, mul_left_comm (sampleWeight halfModel _), ← mul_sum]
    rw [← refitStep, hone, pow_succ]

/-- **The expected time to collapse is exactly `8 = 2^{4-1}`.** The partial sums
`∑_{k<K} P(T > k)` tend to `8`, the bound of `sum_tiltRefit_uncollapsed_le`. -/
theorem tendsto_xenoSharp_expectedTime :
    Tendsto (fun K => ∑ k ∈ range K,
        refitExpect (xenoRefit twoNames recenterStrength) 4 k uncollapsed halfModel)
      atTop (𝓝 8) := by
  have hsum := hasSum_geometric_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num)
  have h8 : (1 - (7 / 8 : ℝ))⁻¹ = 8 := by norm_num
  rw [h8] at hsum
  refine hsum.tendsto_sum_nat.congr fun K => sum_congr rfl fun k _ => ?_
  exact (xenoSharp_survival k).1.symm

end LeanInterp.BehaviorDynamics
