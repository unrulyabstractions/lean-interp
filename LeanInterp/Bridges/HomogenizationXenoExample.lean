import LeanInterp.Bridges.HomogenizationXenoConnection

/-!
# Bridge: a worked example linking disruption and stray reward (Rios-Sialer, Appendix A)

`HomogenizationXenoConnection.lean` proves that the disruption score of any reweighting is at
most its mean stray reward (`disruptionScore_le_meanStray`). This file shows on one example that
the inequality can be strict, and that the disruption score of the trajectory-level reweighting
is not monotone in the strength `β` (the paper's temperature).

The example has one behavior axis and four responses.

| response | base probability | score `B(y)` | stray reward `r_χ(y)` |
|---|---|---|---|
| `0` | `1/5` | `0` | `1/2` |
| `1` | `1/5` | `1` | `1/2` |
| `2` | `1/5` | `3/4` | `1/4` |
| `3` | `2/5` | `3/8` | `1/8` |

The base default behavior is `1/2`. Write `t = exp(β/8)`. The tilt `P exp(β r_χ)` gives the four
responses the weights `t⁴, t⁴, t², 2t` (up to a common factor). The default then shifts by
`(t − 1) / (4 (2t³ + t + 2))`. At `t = 1` the shift is `0`. At `t = 2` it is `1/80`. At `t = 10`
it is `9/8048`. So the disruption score first rises and then falls as `β` grows. The responses
of highest stray reward sit on both sides of the base default. A strong tilt splits its mass
between them, and the new default returns toward the base default. Meanwhile the mean stray
reward keeps rising (`strayReward_mean_mono`).

## Main declarations

* `fourBase`, `fourScores`: the base model and the behavior characterization.
* `four_disruption_lt_meanStray`: the inequality is strict at `β = 8 log 2`: `1/80 < 7/16`.
* `disruption_not_monotone_in_beta`: **counterexample**. The disruption score of the
  trajectory-level reweighting is neither nondecreasing nor nonincreasing in `β`.
* `disruption_not_monotone_not_antitone`: the same, stated with `Monotone` and `Antitone`.
* `meanSq_reoriented_sanity`: `meanSq_reoriented_eq` is informative here. The disruption is
  positive, so the reoriented mean square deviance is strictly below the mean square stray
  reward.
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization

/-- The base probabilities `1/5, 1/5, 1/5, 2/5` of the example form a distribution. -/
theorem fourWeights_isProbabilityVector :
    IsProbabilityVector (![1 / 5, 1 / 5, 1 / 5, 2 / 5] : Fin 4 → ℝ) :=
  ⟨fun y => by fin_cases y <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩

/-- **The base model of the example**: four responses with probabilities `1/5, 1/5, 1/5, 2/5`. -/
noncomputable def fourBase : PMF (Fin 4) := fourWeights_isProbabilityVector.toPMF

/-- The probabilities of the base model, as real numbers. -/
theorem fourBase_toReal (y : Fin 4) :
    (fourBase y).toReal = (![1 / 5, 1 / 5, 1 / 5, 2 / 5] : Fin 4 → ℝ) y :=
  IsProbabilityVector.toPMF_toReal _ y

/-- Every response of the base model has positive probability. -/
theorem fourBase_ne_zero (y : Fin 4) : fourBase y ≠ 0 := by
  intro h
  have := fourBase_toReal y
  rw [h] at this
  fin_cases y <;> norm_num at this

/-- **The behavior characterization of the example**: one axis, with scores
`0, 1, 3/4, 3/8`. -/
noncomputable def fourScores : BehaviorCharacterization (Fin 4) 1 where
  score y _ := (![0, 1, 3 / 4, 3 / 8] : Fin 4 → ℝ) y
  score_mem y _ := by fin_cases y <;> norm_num

/-- The base default behavior is `1/2`. -/
theorem fourBase_default : defaultBehavior fourBase fourScores 0 = 1 / 2 := by
  simp only [defaultBehavior, expectation_eq_sum, Fin.sum_univ_four, fourBase_toReal, fourScores]
  norm_num

/-- The stray rewards are `1/2, 1/2, 1/4, 1/8`. -/
theorem fourBase_stray (y : Fin 4) :
    localDeviance fourBase fourScores y = (![1 / 2, 1 / 2, 1 / 4, 1 / 8] : Fin 4 → ℝ) y := by
  rw [localDeviance, deviance_one_axis, fourBase_default]
  fin_cases y <;> norm_num [fourScores, abs_of_nonneg, abs_of_nonpos]

/-- `exp(k log t) = t^k` for `t > 0`. -/
theorem exp_natMul_log {t : ℝ} (ht : 0 < t) (k : ℕ) : exp (k * log t) = t ^ k := by
  rw [← log_pow, exp_log (pow_pos ht k)]

/-- **The tilted weights.** At `β = 8 log t` the trajectory-level reweighting gives the four
responses the probabilities `t⁴, t⁴, t², 2t`, divided by their sum. -/
theorem four_tilt {t : ℝ} (ht : 0 < t) (y : Fin 4) :
    tilt (fun y => (fourBase y).toReal) (localDeviance fourBase fourScores) (8 * log t) y =
      (![t ^ 4, t ^ 4, t ^ 2, 2 * t] : Fin 4 → ℝ) y / (2 * t ^ 4 + t ^ 2 + 2 * t) := by
  have e4 : exp (8 * log t * (1 / 2)) = t ^ 4 := by
    rw [← exp_natMul_log ht]; congr 1; push_cast; ring
  have e2 : exp (8 * log t * (1 / 4)) = t ^ 2 := by
    rw [← exp_natMul_log ht]; congr 1; push_cast; ring
  have e1 : exp (8 * log t * (1 / 8)) = t := by
    rw [show 8 * log t * (1 / 8) = log t by ring, exp_log ht]
  have hZ : tiltNorm (fun y => (fourBase y).toReal) (localDeviance fourBase fourScores)
      (8 * log t) = (2 * t ^ 4 + t ^ 2 + 2 * t) / 5 := by
    simp only [tiltNorm, Fin.sum_univ_four, fourBase_toReal, fourBase_stray]
    simp only [Fin.isValue, Matrix.cons_val, e4, e2, e1]
    ring
  rw [tilt_eq, hZ]
  have hD : 0 < 2 * t ^ 4 + t ^ 2 + 2 * t := by positivity
  fin_cases y <;>
    simp only [fourBase_toReal, fourBase_stray, Fin.isValue, Matrix.cons_val, e4, e2, e1,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    field_simp

/-- The strength `β = 8 log t` of the example, as a function of `t`. So `t = 1` is `β = 0`. -/
noncomputable def fourBeta (t : ℝ) : ℝ := 8 * log t

/-- The trajectory-level reweighting of the example at `β = 8 log t`. The argument is `t`, not
`β`: `fourTilt 1` is the untilted base model. -/
noncomputable def fourTilt (t : ℝ) : PMF (Fin 4) :=
  tiltPMF fourBase (localDeviance fourBase fourScores) (fourBeta t)

/-- **The disruption score in closed form**: `ρ_s = |t − 1| / (4 (2t³ + t + 2))`. -/
theorem four_disruption {t : ℝ} (ht : 0 < t) :
    disruptionScore fourBase (fourTilt t) fourScores = |t - 1| / (4 * (2 * t ^ 3 + t + 2)) := by
  have hD : 0 < 2 * t ^ 3 + t + 2 := by positivity
  have hdef : defaultBehavior (fourTilt t) fourScores 0 - defaultBehavior fourBase fourScores 0 =
      (t - 1) / (4 * (2 * t ^ 3 + t + 2)) := by
    simp only [fourTilt, fourBeta, defaultBehavior, expectation_tiltPMF, Fin.sum_univ_four,
      four_tilt ht]
    rw [← defaultBehavior, fourBase_default]
    simp only [fourScores, Fin.isValue, Matrix.cons_val]
    field_simp
    ring
  rw [disruptionScore, rms_one_axis, hdef, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * _)]

/-- **The mean stray reward in closed form**: `E[r_χ] = (t⁴ + t²/4 + t/4) / (2t⁴ + t² + 2t)`. -/
theorem four_meanStray {t : ℝ} (ht : 0 < t) :
    expectation (fourTilt t) (localDeviance fourBase fourScores) =
      (t ^ 4 + t ^ 2 / 4 + t / 4) / (2 * t ^ 4 + t ^ 2 + 2 * t) := by
  have hD : 0 < 2 * t ^ 4 + t ^ 2 + 2 * t := by positivity
  simp only [fourTilt, fourBeta, expectation_tiltPMF, Fin.sum_univ_four, four_tilt ht,
    fourBase_stray, Fin.isValue, Matrix.cons_val]
  field_simp
  ring

/-- **Strict example for the score link.** At `β = 8 log 2` the disruption score is `1/80` and
the mean stray reward is `7/16`. The bound `ρ_s ≤ E[r_χ]` of `disruptionScore_le_meanStray`
holds strictly, with a non-trivial tilt (the default does move). -/
theorem four_disruption_lt_meanStray :
    disruptionScore fourBase (fourTilt 2) fourScores = 1 / 80 ∧
    expectation (fourTilt 2) (localDeviance fourBase fourScores) = 7 / 16 ∧
    (1 / 80 : ℝ) < 7 / 16 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [four_disruption two_pos]; norm_num
  · rw [four_meanStray two_pos]; norm_num

/-- **Counterexample: disruption is not monotone in `β`.** For the trajectory-level reweighting
of the example, the disruption score is `0` at `β = 0`, `1/80` at `β = 8 log 2` and `9/8048` at
`β = 8 log 10`. It rises and then falls, so it is neither nondecreasing nor nonincreasing in
`β`. The mean stray reward, by contrast, never falls (`strayReward_mean_mono`). -/
theorem disruption_not_monotone_in_beta :
    disruptionScore fourBase (fourTilt 1) fourScores = 0 ∧
    disruptionScore fourBase (fourTilt 2) fourScores = 1 / 80 ∧
    disruptionScore fourBase (fourTilt 10) fourScores = 9 / 8048 ∧
    fourBeta 1 = 0 ∧ fourBeta 1 < fourBeta 2 ∧ fourBeta 2 < fourBeta 10 ∧
    (0 : ℝ) < 1 / 80 ∧ (9 / 8048 : ℝ) < 1 / 80 := by
  refine ⟨?_, ?_, ?_, by simp [fourBeta], ?_, ?_, by norm_num, by norm_num⟩
  · rw [four_disruption one_pos]; norm_num
  · rw [four_disruption two_pos]; norm_num
  · rw [four_disruption (by norm_num : (0 : ℝ) < 10)]; norm_num
  · unfold fourBeta; gcongr; norm_num
  · unfold fourBeta; gcongr; norm_num

/-- **The counterexample with `Monotone` and `Antitone`.** As a function of `β`, the disruption
score of the trajectory-level reweighting in the example is neither monotone nor antitone. -/
theorem disruption_not_monotone_not_antitone :
    let f : ℝ → ℝ := fun β =>
      disruptionScore fourBase (tiltPMF fourBase (localDeviance fourBase fourScores) β) fourScores
    ¬ Monotone f ∧ ¬ Antitone f := by
  intro f
  obtain ⟨h1, h2, h10, -, h12, h210, -, -⟩ := disruption_not_monotone_in_beta
  have e : ∀ t, f (fourBeta t) = disruptionScore fourBase (fourTilt t) fourScores := fun _ => rfl
  refine ⟨fun hm => ?_, fun ha => ?_⟩
  · have := hm h210.le
    rw [e, e, h2, h10] at this
    norm_num at this
  · have := ha h12.le
    rw [e, e, h1, h2] at this
    norm_num at this

/-- **Sanity check for `meanSq_reoriented_eq`.** In the example (one axis) the disruption score
is positive. So the reoriented mean square deviance is strictly below the mean square stray
reward. -/
theorem meanSq_reoriented_sanity :
    expectation (fourTilt 2) (fun y => localDeviance (fourTilt 2) fourScores y ^ 2) <
      expectation (fourTilt 2) (fun y => localDeviance fourBase fourScores y ^ 2) := by
  rw [meanSq_reoriented_eq fourBase (fourTilt 2) fourScores,
    four_disruption_lt_meanStray.1]
  norm_num

/-! ### Sanity checks for the variational principle and the embedding -/

/-- The base probabilities of the example as a real vector, for the sanity checks. -/
noncomputable def fourBaseVector : Fin 4 → ℝ := fun y => (fourBase y).toReal

/-- The strength `β = 8 log 2` is positive. -/
theorem fourBeta_two_pos : 0 < fourBeta 2 := by
  unfold fourBeta; have := log_pos (by norm_num : (1 : ℝ) < 2); positivity

/-- **Sanity check for `trajectoryTilt_isUniqueMaximizer`.** The base model of the example has
full support and `β = 8 log 2 > 0`, so the theorem applies. Its unique maximizer is not the base
model: it moves response `0` from `1/5` to `2/5`. -/
theorem trajectoryTilt_sanity :
    (∀ y, fourBase y ≠ 0) ∧ 0 < fourBeta 2 ∧
    tilt fourBaseVector (localDeviance fourBase fourScores) (fourBeta 2) ≠ fourBaseVector := by
  refine ⟨fourBase_ne_zero, fourBeta_two_pos, fun h => ?_⟩
  have h0 := congrFun h 0
  unfold fourBaseVector fourBeta at h0
  rw [four_tilt two_pos, fourBase_toReal] at h0
  norm_num at h0

/-- **Sanity check for `tilt_eq_poolPolicy_iff`.** The base model of the example is not
uniform, so its trajectory-level tilt differs from the uniform pool policy with the same score
and temperature. -/
theorem tilt_ne_poolPolicy_sanity :
    tilt fourBaseVector (localDeviance fourBase fourScores) (fourBeta 2) ≠
      poolPolicy (localDeviance fourBase fourScores) (fourBeta 2) := by
  have hP : IsProbabilityVector fourBaseVector := isProbabilityVector_pmf fourBase
  rw [Ne, tilt_eq_poolPolicy_iff hP]
  intro h
  have h0 := congrFun h 0
  unfold fourBaseVector uniformVector at h0
  rw [fourBase_toReal] at h0
  norm_num at h0

/-- **Sanity check for `poolPolicy_add_log_prior`.** Its hypotheses (a full-support base and a
nonzero temperature) hold in the example, so the base prior becomes the score term
`(1/β) log P(y)`. -/
theorem poolPolicy_add_log_prior_sanity :
    poolPolicy (fun y => localDeviance fourBase fourScores y +
        (fourBeta 2)⁻¹ * log (fourBaseVector y)) (fourBeta 2) =
      tilt fourBaseVector (localDeviance fourBase fourScores) (fourBeta 2) :=
  poolPolicy_add_log_prior
    (fun y => ENNReal.toReal_pos (fourBase_ne_zero y) (fourBase.apply_ne_top y)) _
    fourBeta_two_pos.ne'

end LeanInterp.Bridges
