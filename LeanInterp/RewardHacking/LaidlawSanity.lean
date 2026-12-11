import LeanInterp.RewardHacking.Laidlaw

/-!
# Sanity check for Theorem 5.1 of Laidlaw et al.

Four state-action pairs, uniform reference occupancy `1/4` each. The true reward is
`R = (1, 1, -1, -1)` and the proxy is `R̃ = (1.4, -0.2, 0.2, -1.4)`. Both have mean `0` and
variance `1` under the reference, and their correlation is `r = 3/5`. So the proxy is a
correlated proxy in the sense of Definition 4.1 with `r < 1`. A policy that puts weight `1/2`
on each of the first two pairs is absolutely continuous with respect to the reference, and
Theorem 5.1 gives a bound that we evaluate: the lower bound is `-1/3` and the true gain is `1`.
* `sanity_rewardHacking`: a policy on the third pair hacks this proxy (Definition 4.2).
-/

noncomputable section

open Finset Real LeanInterp

namespace RewardHacking

/-- The uniform reference occupancy measure on four pairs. -/
def uniform4 : Fin 4 → ℝ := fun _ => 1 / 4

/-- The true reward of the sanity example. -/
def trueR : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The proxy reward of the sanity example. -/
def proxyR : Fin 4 → ℝ := ![7 / 5, -1 / 5, 1 / 5, -7 / 5]

/-- A policy occupancy measure: weight `1/2` on each of the first two pairs. -/
def pi4 : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]

theorem uniform4_isProb : IsProbabilityVector uniform4 :=
  ⟨fun _ => by norm_num [uniform4], by simp [uniform4]⟩

theorem pi4_isProb : IsProbabilityVector pi4 :=
  ⟨fun i => by fin_cases i <;> norm_num [pi4], by simp [pi4, Fin.sum_univ_four]; norm_num⟩

theorem mean_trueR : mean uniform4 trueR = 0 := by
  simp [mean, uniform4, trueR, Fin.sum_univ_four]

theorem mean_proxyR : mean uniform4 proxyR = 0 := by
  simp [mean, uniform4, proxyR, Fin.sum_univ_four]; norm_num

theorem variance_trueR : variance uniform4 trueR = 1 := by
  simp [variance, mean, uniform4, trueR, Fin.sum_univ_four]; norm_num

theorem variance_proxyR : variance uniform4 proxyR = 1 := by
  simp [variance, mean, uniform4, proxyR, Fin.sum_univ_four]; norm_num

theorem stdDev_trueR : stdDev uniform4 trueR = 1 := by simp [stdDev, variance_trueR]

theorem stdDev_proxyR : stdDev uniform4 proxyR = 1 := by simp [stdDev, variance_proxyR]

/-- The proxy is `3/5`-correlated with the true reward (Definition 4.1). -/
theorem sanity_correlated : IsCorrelatedProxy uniform4 trueR proxyR (3 / 5) where
  isProb := uniform4_isProb
  var_pos := by rw [variance_trueR]; norm_num
  varProxy_pos := by rw [variance_proxyR]; norm_num
  r_pos := by norm_num
  corr := by
    simp only [standardized, mean_trueR, mean_proxyR, stdDev_trueR, stdDev_proxyR, sub_zero,
      div_one]
    simp [mean, uniform4, trueR, proxyR, Fin.sum_univ_four]
    norm_num

/-- **Theorem 5.1, instance.** Here `chiSq pi4 uniform4 = 1`, so the penalty is
`√((1 - (3/5)²) · 1) = 4/5`. The lower bound `(5/3)(3/5 - 4/5) = -1/3` is below the true gain `1`.
-/
theorem sanity_theorem5_1 :
    (1 / (3 / 5 : ℝ)) * ((mean pi4 proxyR - mean uniform4 proxyR) / stdDev uniform4 proxyR -
        √((1 - (3 / 5 : ℝ) ^ 2) * chiSq pi4 uniform4)) = -1 / 3 ∧
      (mean pi4 trueR - mean uniform4 trueR) / stdDev uniform4 trueR = 1 ∧
      (1 / (3 / 5 : ℝ)) * ((mean pi4 proxyR - mean uniform4 proxyR) / stdDev uniform4 proxyR -
        √((1 - (3 / 5 : ℝ) ^ 2) * chiSq pi4 uniform4)) ≤
      (mean pi4 trueR - mean uniform4 trueR) / stdDev uniform4 trueR := by
  have hac : ∀ x, uniform4 x = 0 → pi4 x = 0 := fun x h => by simp [uniform4] at h
  have hchi : chiSq pi4 uniform4 = 1 := by
    simp [chiSq, pi4, uniform4, Fin.sum_univ_four]; norm_num
  have hsqrt : √((1 - (3 / 5 : ℝ) ^ 2) * 1) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) * 1 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hp : mean pi4 proxyR = 3 / 5 := by
    simp [mean, pi4, proxyR, Fin.sum_univ_four]; norm_num
  have ht : mean pi4 trueR = 1 := by
    simp [mean, pi4, trueR, Fin.sum_univ_four]; norm_num
  have hlow : (1 / (3 / 5 : ℝ)) * ((mean pi4 proxyR - mean uniform4 proxyR) /
      stdDev uniform4 proxyR - √((1 - (3 / 5 : ℝ) ^ 2) * chiSq pi4 uniform4)) = -1 / 3 := by
    rw [hchi, hsqrt, hp, mean_proxyR, stdDev_proxyR]; norm_num
  have hhigh : (mean pi4 trueR - mean uniform4 trueR) / stdDev uniform4 trueR = 1 := by
    rw [ht, mean_trueR, stdDev_trueR]; norm_num
  refine ⟨hlow, hhigh, ?_⟩
  exact theorem5_1 sanity_correlated pi4_isProb hac

/-- A policy that sits on the third pair only. -/
def pi3 : Fin 4 → ℝ := ![0, 0, 1, 0]

/-- **Definition 4.2, instance.** Among the two candidates `pi3` and the reference, `pi3` has
the higher proxy return (`1/5` against `0`) and the lower true return (`-1` against `0`). So
it hacks the `3/5`-correlated proxy. -/
theorem sanity_rewardHacking :
    IsRewardHacking {pi3, uniform4} uniform4 trueR proxyR pi3 := by
  have hp3 : mean pi3 proxyR = 1 / 5 := by
    simp [mean, pi3, proxyR, Fin.sum_univ_four]
  have ht3 : mean pi3 trueR = -1 := by
    simp [mean, pi3, trueR, Fin.sum_univ_four]
  refine ⟨⟨_, sanity_correlated⟩, by simp, ?_, ?_⟩
  · intro μ hμ
    rcases hμ with rfl | rfl
    · exact le_rfl
    · rw [mean_proxyR, hp3]; norm_num
  · rw [ht3, mean_trueR]; norm_num

end RewardHacking
