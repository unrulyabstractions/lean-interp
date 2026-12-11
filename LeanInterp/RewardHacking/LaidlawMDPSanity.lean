import LeanInterp.Bridges.RewardHackingOccupancy
import LeanInterp.RewardHacking.LaidlawSanity
import LeanInterp.RewardHacking.SkalseSanity

/-!
# Sanity check for Theorem 5.1 of Laidlaw et al. in a finite MDP

`theorem5_1_mdp` is Theorem 5.1 for two stationary policies of a finite MDP. Its hypotheses are
an `r`-correlated proxy under the reference occupancy and absolute continuity. This file
instantiates it with numbers, so that the hypotheses are shown to hold at once.

The MDP `oneStateMDP4` has one state, four actions and discount `1/2`. The rescaled occupancy
measure of a policy is its action distribution. The reference policy is uniform, and the true
reward and the `3/5`-correlated proxy are those of `LaidlawSanity.lean`. The policy `pi4Policy`
puts weight `1/2` on each of the first two actions.

* `oneStateMDP4`, `uniformPolicy4`, `pi4Policy`: the MDP and the two policies.
* `normOcc_oneStateMDP4`: the rescaled occupancy of a policy is its action distribution.
* `sanity_theorem5_1_mdp`: the proxy is `3/5`-correlated under the reference occupancy, the
  policy is absolutely continuous with respect to it, the divergence is nonzero, and the
  bound of `theorem5_1_mdp` holds with lower bound `-1/3` and true gain `1`.
* `sanity_theorem5_1_mdp_bound`: `theorem5_1_mdp` applied to these hypotheses.
-/

open LeanInterp

namespace RewardHacking

noncomputable section

/-- A one-state MDP with four actions and discount `1/2`. Every action leaves the agent in the
only state. -/
def oneStateMDP4 : FiniteMDP Unit (Fin 4) where
  trans _ _ _ := 1
  reward _ _ := 0
  discount := 1 / 2
  trans_nonneg _ _ _ := by norm_num
  trans_sum _ _ := by simp
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

/-- The reference policy: each of the four actions with probability `1/4`. -/
def uniformPolicy4 : StationaryPolicy Unit (Fin 4) where
  prob _ _ := 1 / 4
  prob_nonneg _ _ := by norm_num
  prob_sum _ := by simp

/-- The policy that plays each of the first two actions with probability `1/2`. -/
def pi4Policy : StationaryPolicy Unit (Fin 4) where
  prob _ a := pi4 a
  prob_nonneg _ a := pi4_isProb.1 a
  prob_sum _ := pi4_isProb.2

/-- In `oneStateMDP4` the occupancy of a policy on action `a` is `2 π(a)`. -/
theorem occupancy_oneStateMDP4 (π : StationaryPolicy Unit (Fin 4)) (a : Fin 4) :
    oneStateMDP4.occupancy π startUnit () a = 2 * π.prob () a := by
  have hker : oneStateMDP4.stateKernel π = 1 := by
    ext s s'
    simp [FiniteMDP.stateKernel, oneStateMDP4, π.prob_sum]
  have hdist : ∀ t, oneStateMDP4.stateDistribution π startUnit t () = 1 := by
    intro t
    simp [FiniteMDP.stateDistribution, hker, startUnit]
  have hdisc : oneStateMDP4.discount = 1 / 2 := rfl
  simp only [FiniteMDP.occupancy, hdist, mul_one, hdisc]
  rw [tsum_geometric_two, mul_comm]

/-- The rescaled occupancy measure of a policy is its action distribution. -/
theorem normOcc_oneStateMDP4 (π : StationaryPolicy Unit (Fin 4)) (x : Unit × Fin 4) :
    normOcc oneStateMDP4 π startUnit x = π.prob () x.2 := by
  obtain ⟨u, a⟩ := x
  cases u
  have hdisc : oneStateMDP4.discount = 1 / 2 := rfl
  simp only [normOcc, hdisc, occupancy_oneStateMDP4]
  ring

/-- A function of the action, read as a function of the state-action pair. -/
def liftU (f : Fin 4 → ℝ) : Unit × Fin 4 → ℝ := fun x => f x.2

theorem mean_liftU (μ f : Fin 4 → ℝ) : mean (liftU μ) (liftU f) = mean μ f := by
  simp [mean, liftU, Fintype.sum_prod_type]

theorem variance_liftU (μ f : Fin 4 → ℝ) : variance (liftU μ) (liftU f) = variance μ f := by
  unfold variance
  rw [mean_liftU]
  exact mean_liftU μ fun a => (f a - mean μ f) ^ 2

theorem stdDev_liftU (μ f : Fin 4 → ℝ) : stdDev (liftU μ) (liftU f) = stdDev μ f := by
  rw [stdDev, stdDev, variance_liftU]

theorem standardized_liftU (μ f : Fin 4 → ℝ) (x : Unit × Fin 4) :
    standardized (liftU μ) (liftU f) x = standardized μ f x.2 := by
  rw [standardized, standardized, mean_liftU, stdDev_liftU]
  rfl

theorem chiSq_liftU (p q : Fin 4 → ℝ) : chiSq (liftU p) (liftU q) = chiSq p q := by
  simp [chiSq, liftU, Fintype.sum_prod_type]

/-- Lifting preserves correlated proxies. -/
theorem isCorrelatedProxy_liftU {μ R Rt : Fin 4 → ℝ} {r : ℝ} (h : IsCorrelatedProxy μ R Rt r) :
    IsCorrelatedProxy (liftU μ) (liftU R) (liftU Rt) r where
  isProb := ⟨fun x => h.isProb.1 x.2, by
    simpa [liftU, Fintype.sum_prod_type] using h.isProb.2⟩
  var_pos := by rw [variance_liftU]; exact h.var_pos
  varProxy_pos := by rw [variance_liftU]; exact h.varProxy_pos
  r_pos := h.r_pos
  corr := by
    have := mean_liftU μ fun a => standardized μ Rt a * standardized μ R a
    simp only [standardized_liftU]
    exact this.trans h.corr

/-- The true reward as a reward of `oneStateMDP4`. -/
def trueRewardMDP : Unit → Fin 4 → ℝ := fun _ a => trueR a

/-- The proxy reward as a reward of `oneStateMDP4`. -/
def proxyRewardMDP : Unit → Fin 4 → ℝ := fun _ a => proxyR a

/-- **Theorem 5.1 for a finite MDP, non-degenerate instance.** In `oneStateMDP4` with the
uniform reference policy, the proxy is `3/5`-correlated with the true reward under the reference
occupancy, `pi4Policy` is absolutely continuous with respect to the reference, and their
chi-squared divergence is `1`. The bound of `theorem5_1_mdp` then holds with lower bound
`-1/3` and true gain `1`. -/
theorem sanity_theorem5_1_mdp :
    IsCorrelatedProxy (normOcc oneStateMDP4 uniformPolicy4 startUnit)
      (fun x => trueRewardMDP x.1 x.2) (fun x => proxyRewardMDP x.1 x.2) (3 / 5) ∧
    (∀ x, normOcc oneStateMDP4 uniformPolicy4 startUnit x = 0 →
      normOcc oneStateMDP4 pi4Policy startUnit x = 0) ∧
    chiSq (normOcc oneStateMDP4 pi4Policy startUnit)
      (normOcc oneStateMDP4 uniformPolicy4 startUnit) = 1 ∧
    (1 / (3 / 5 : ℝ)) * ((mean (normOcc oneStateMDP4 pi4Policy startUnit)
          (fun x => proxyRewardMDP x.1 x.2) -
        mean (normOcc oneStateMDP4 uniformPolicy4 startUnit) (fun x => proxyRewardMDP x.1 x.2)) /
          stdDev (normOcc oneStateMDP4 uniformPolicy4 startUnit)
            (fun x => proxyRewardMDP x.1 x.2) -
        √((1 - (3 / 5 : ℝ) ^ 2) * chiSq (normOcc oneStateMDP4 pi4Policy startUnit)
          (normOcc oneStateMDP4 uniformPolicy4 startUnit))) = -1 / 3 ∧
    (mean (normOcc oneStateMDP4 pi4Policy startUnit) (fun x => trueRewardMDP x.1 x.2) -
        mean (normOcc oneStateMDP4 uniformPolicy4 startUnit) (fun x => trueRewardMDP x.1 x.2)) /
          stdDev (normOcc oneStateMDP4 uniformPolicy4 startUnit)
            (fun x => trueRewardMDP x.1 x.2) = 1 := by
  have hπ : normOcc oneStateMDP4 pi4Policy startUnit = liftU pi4 := by
    funext x; rw [normOcc_oneStateMDP4]; rfl
  have href : normOcc oneStateMDP4 uniformPolicy4 startUnit = liftU uniform4 := by
    funext x; rw [normOcc_oneStateMDP4]; rfl
  have hR : (fun x : Unit × Fin 4 => trueRewardMDP x.1 x.2) = liftU trueR := rfl
  have hRt : (fun x : Unit × Fin 4 => proxyRewardMDP x.1 x.2) = liftU proxyR := rfl
  obtain ⟨hlow, hhigh, -⟩ := sanity_theorem5_1
  have hchi : chiSq pi4 uniform4 = 1 := by
    simp [chiSq, pi4, uniform4, Fin.sum_univ_four]; norm_num
  rw [hπ, href, hR, hRt]
  refine ⟨isCorrelatedProxy_liftU sanity_correlated, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, a⟩ h
    simp only [liftU, uniform4] at h
    norm_num at h
  · rw [chiSq_liftU, hchi]
  · rw [mean_liftU, mean_liftU, stdDev_liftU, chiSq_liftU]
    exact hlow
  · rw [mean_liftU, mean_liftU, stdDev_liftU]
    exact hhigh

/-- **`theorem5_1_mdp`, applied.** The hypotheses of `sanity_theorem5_1_mdp` feed
`theorem5_1_mdp`, which returns the bound for the policy `pi4Policy` against the uniform
reference. -/
theorem sanity_theorem5_1_mdp_bound :
    (1 / (3 / 5 : ℝ)) * ((mean (normOcc oneStateMDP4 pi4Policy startUnit)
          (fun x => proxyRewardMDP x.1 x.2) -
        mean (normOcc oneStateMDP4 uniformPolicy4 startUnit) (fun x => proxyRewardMDP x.1 x.2)) /
          stdDev (normOcc oneStateMDP4 uniformPolicy4 startUnit)
            (fun x => proxyRewardMDP x.1 x.2) -
        √((1 - (3 / 5 : ℝ) ^ 2) * chiSq (normOcc oneStateMDP4 pi4Policy startUnit)
          (normOcc oneStateMDP4 uniformPolicy4 startUnit))) ≤
      (mean (normOcc oneStateMDP4 pi4Policy startUnit) (fun x => trueRewardMDP x.1 x.2) -
        mean (normOcc oneStateMDP4 uniformPolicy4 startUnit) (fun x => trueRewardMDP x.1 x.2)) /
          stdDev (normOcc oneStateMDP4 uniformPolicy4 startUnit)
            (fun x => trueRewardMDP x.1 x.2) := by
  obtain ⟨hc, hac, -⟩ := sanity_theorem5_1_mdp
  exact theorem5_1_mdp oneStateMDP4 pi4Policy uniformPolicy4 startUnit_isProbabilityVector hc hac

end

end RewardHacking
