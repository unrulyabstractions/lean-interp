import LeanInterp.RLvsSFT.PassAtK

/-!
# Counterexample: RL raises pass@1 and lowers pass@6

Empirical studies of RL with verifiable rewards report that the tuned model beats its base model
at pass@1 but loses to it at pass@k for large `k`. For one prompt with the correctness reward this
cannot happen at the exact optimum (`rl_correctReward_passAtK_mono`). It happens as soon as one
policy serves several prompts.

**Setup.** Three outputs `0, 1, 2`. Two prompts. Prompt `a` has weight `9/10` and correct answer
`0`. Prompt `b` has weight `1/10` and correct answer `1`. One policy `π` answers both prompts, the
extreme case of parameter sharing. The base model is uniform. RL maximizes the average success
`(9/10) π(0) + (1/10) π(1)` with a KL penalty of weight `β`. This is the KL-regularized objective
with the reward `(9/10, 1/10, 0)`, so its optimum is the Gibbs policy (`sharedObjective_eq`).

**Result.** As `β → 0⁺` the optimum tends to the point mass on `0`. Its average pass@k tends to
`9/10` for every `k ≥ 1`. The base has average pass@k `1 − (2/3)^k`: `1/3` at `k = 1` and
`665/729 > 9/10` at `k = 6`. So for all small `β > 0`, RL raises pass@1 and lowers pass@6
(`rl_raises_pass1_lowers_pass6`). The base keeps coverage `1` on both prompts, which RL at fixed
`β` keeps too (`coverage_gibbsPolicy`); the loss at `k = 6` comes from prompt `b`, whose answer
RL starves of mass.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges

/-- The prompt weights: `9/10` for prompt `0` and `1/10` for prompt `1`. -/
noncomputable def promptWeight : Fin 2 → ℝ := ![9 / 10, 1 / 10]

/-- The correct answer set of each prompt: output `0` for prompt `0`, output `1` for prompt `1`. -/
def correctSet : Fin 2 → Finset (Fin 3) := ![{0}, {1}]

/-- The uniform base model on three outputs. -/
noncomputable def uniformThree : Fin 3 → ℝ := fun _ => 1 / 3

/-- The uniform base is a probability vector. -/
theorem uniformThree_isProbabilityVector : IsProbabilityVector uniformThree :=
  ⟨fun _ => by norm_num [uniformThree], by simp only [uniformThree, Fin.sum_univ_three]; norm_num⟩

/-- The reward of one shared policy: the weight of the prompts that an output solves. -/
noncomputable def sharedReward : Fin 3 → ℝ := ![9 / 10, 1 / 10, 0]

/-- The average pass@k of one policy over the two prompts. -/
noncomputable def meanPassAtK (p : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  ∑ x, promptWeight x * passAtK p (correctSet x) k

/-- **The shared objective is the KL-regularized objective with the shared reward.** The average
success `∑ₓ wₓ p(Cₓ)` equals `E_p[sharedReward]`, so maximizing it with a KL penalty gives the
Gibbs policy of `sharedReward` (`rlObjective_isUniqueMaximizer`). -/
theorem sharedObjective_eq (p : Fin 3 → ℝ) :
    ∑ x, promptWeight x * successMass p (correctSet x) = ∑ y, p y * sharedReward y := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, promptWeight, correctSet, successMass,
    sharedReward, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sum_singleton]
  ring

/-- The average pass@k of a policy, in closed form. -/
theorem meanPassAtK_eq {p : Fin 3 → ℝ} (hp : IsProbabilityVector p) (k : ℕ) :
    meanPassAtK p k = 9 / 10 * (1 - (1 - p 0) ^ k) + 1 / 10 * (1 - (1 - p 1) ^ k) := by
  simp only [meanPassAtK, Fin.sum_univ_two, passAtK_eq hp, promptWeight, correctSet, successMass,
    Matrix.cons_val_zero, Matrix.cons_val_one, sum_singleton]

/-- **The base model's average pass@k** is `1 − (2/3)^k`. -/
theorem meanPassAtK_uniform (k : ℕ) : meanPassAtK uniformThree k = 1 - (2 / 3) ^ k := by
  rw [meanPassAtK_eq uniformThree_isProbabilityVector]
  simp only [uniformThree]
  norm_num
  ring

/-- **The RL optimum concentrates on output `0`** as `β → 0⁺`: the reward `9/10` of output `0` is
the largest. -/
theorem tendsto_shared_gibbs (y : Fin 3) :
    Tendsto (fun β : ℝ => gibbsPolicy uniformThree sharedReward β y) (𝓝[>] 0)
      (𝓝 (if y = 0 then 1 else 0)) := by
  have href := uniformThree_isProbabilityVector
  have hM : ∀ y, uniformThree y ≠ 0 → sharedReward y ≤ 9 / 10 := fun y _ => by
    fin_cases y <;> norm_num [sharedReward]
  have hA : ∃ y, uniformThree y ≠ 0 ∧ sharedReward y = 9 / 10 :=
    ⟨0, by norm_num [uniformThree], by simp [sharedReward]⟩
  have h := tendsto_gibbsPolicy_support_argmax href hM hA y
  have hval : argmaxCond uniformThree sharedReward (9 / 10) y = if y = 0 then 1 else 0 := by
    simp only [argmaxCond, argmaxMass, uniformThree, sharedReward, Fin.sum_univ_three]
    fin_cases y <;> norm_num
  rwa [hval] at h

/-- The average pass@k of the RL optimum tends to `9/10`, for every `k ≥ 1`. -/
theorem tendsto_meanPassAtK_shared {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun β : ℝ => meanPassAtK (gibbsPolicy uniformThree sharedReward β) k) (𝓝[>] 0)
      (𝓝 (9 / 10)) := by
  have href := uniformThree_isProbabilityVector
  have h0 := tendsto_shared_gibbs 0
  have h1 := tendsto_shared_gibbs 1
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
  have t0 : Tendsto (fun β => 9 / 10 * (1 - (1 - gibbsPolicy uniformThree sharedReward β 0) ^ k))
      (𝓝[>] 0) (𝓝 (9 / 10 * (1 - (1 - 1) ^ k))) :=
    (((tendsto_const_nhds.sub h0).pow k).const_sub 1).const_mul _
  have t1 : Tendsto (fun β => 1 / 10 * (1 - (1 - gibbsPolicy uniformThree sharedReward β 1) ^ k))
      (𝓝[>] 0) (𝓝 (1 / 10 * (1 - (1 - 0) ^ k))) :=
    (((tendsto_const_nhds.sub h1).pow k).const_sub 1).const_mul _
  have hlim := t0.add t1
  simp only [sub_self, zero_pow hk, sub_zero, one_pow, mul_one, mul_zero, add_zero] at hlim
  refine hlim.congr fun β => ?_
  rw [meanPassAtK_eq (gibbsPolicy_isProbabilityVector_of_prob href _ β)]

/-- For small `β`, the average pass@k of the RL optimum lies below any level above `9/10`. -/
theorem eventually_meanPassAtK_lt {k : ℕ} (hk : k ≠ 0) {c : ℝ} (hc : 9 / 10 < c) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), meanPassAtK (gibbsPolicy uniformThree sharedReward β) k < c :=
  (tendsto_meanPassAtK_shared hk).eventually (gt_mem_nhds hc)

/-- For small `β`, the average pass@k of the RL optimum lies above any level below `9/10`. -/
theorem eventually_lt_meanPassAtK {k : ℕ} (hk : k ≠ 0) {c : ℝ} (hc : c < 9 / 10) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), c < meanPassAtK (gibbsPolicy uniformThree sharedReward β) k :=
  (tendsto_meanPassAtK_shared hk).eventually (lt_mem_nhds hc)

/-- **Counterexample to "RL raises pass@k".** For every small enough KL weight `β > 0`, the RL
optimum of the shared two-prompt problem beats the uniform base at pass@1 and loses to it at
pass@6. -/
theorem rl_raises_pass1_lowers_pass6 :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      meanPassAtK uniformThree 1 < meanPassAtK (gibbsPolicy uniformThree sharedReward β) 1 ∧
      meanPassAtK (gibbsPolicy uniformThree sharedReward β) 6 < meanPassAtK uniformThree 6 := by
  exact (eventually_lt_meanPassAtK (k := 1) (c := meanPassAtK uniformThree 1) one_ne_zero
    (by rw [meanPassAtK_uniform]; norm_num)).and
    (eventually_meanPassAtK_lt (k := 6) (c := meanPassAtK uniformThree 6) (by decide)
      (by rw [meanPassAtK_uniform]; norm_num))

/-- **A positive KL weight that shows the effect.** Some `β > 0` gives an RL optimum with higher
pass@1 and lower pass@6 than the base. -/
theorem exists_rl_raises_pass1_lowers_pass6 :
    ∃ β > 0,
      meanPassAtK uniformThree 1 < meanPassAtK (gibbsPolicy uniformThree sharedReward β) 1 ∧
      meanPassAtK (gibbsPolicy uniformThree sharedReward β) 6 < meanPassAtK uniformThree 6 := by
  obtain ⟨β, hβ, h⟩ := (eventually_mem_nhdsWithin.and rl_raises_pass1_lowers_pass6).exists
  exact ⟨β, hβ, h⟩

/-- **Sanity check: the base covers both prompts, and so does every RL optimum.** -/
theorem passAtKExample_sanity (β : ℝ) (x : Fin 2) :
    coverage uniformThree (correctSet x) = 1 ∧
    coverage (gibbsPolicy uniformThree sharedReward β) (correctSet x) = 1 := by
  have hc : coverage uniformThree (correctSet x) = 1 := by
    fin_cases x <;> simp [coverage, correctSet, uniformThree]
  exact ⟨hc, (coverage_gibbsPolicy uniformThree_isProbabilityVector _ β _).trans hc⟩

end LeanInterp.RLvsSFT
