import LeanInterp.Bridges.LLMPolicy

/-!
# Bridge: the trajectory distribution of the text MDP is Proposition 2.9

`LLMPolicy.lean` made a language model `p` a policy in the text MDP. This file shows that the
chain this policy runs is Bradley and Vigneaux's generation chain. The `t`-step transition
probabilities of the MDP are the powers of its state kernel `K`. They agree with the iterated
step kernel of `TextMagnitude.GenerationKernel`, and so with `π(y | x)`.

* `stateKernel_apply`: one step of the MDP chain is the step kernel `p.stepKernel`.
* `stateKernel_pow_apply`: after `t` steps the chain is at `y` with probability `π(y | x)` if `y`
  can be reached in `t` steps (`Text.StepCondition`), and `0` otherwise.
* `stateKernel_pow_cutoff`: after `N` steps the chain is at `y` with probability `π(y | x)` if `y`
  is a terminating state of `x` and `0` otherwise. This is **Proposition 2.9**: the distribution
  of the final text of a trajectory is `π(- | x)` on `T(x)`.
* `sum_stateKernel_pow_cutoff`: those probabilities add up to `1`.
-/

open Finset Matrix LeanInterp LeanInterp.FiniteMDP

namespace TextMagnitude

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)
  (R : Text A N → ℝ)

/-- **One step of the MDP chain is the generation step.** The probability of moving from `x` to
`y` in the text MDP under the language model's policy is the mass of `y` under
`p.stepKernel x`. -/
theorem stateKernel_apply (x y : Text A N) :
    (textMDP N R).stateKernel p.policy x y = (p.stepKernel x y).toReal := by
  have step : p.stepKernel x y = ∑ c, ENNReal.ofReal (p.next x.body c)
      * (if y = x.appendSymbol c then 1 else 0) := by
    change ((p.nextPMF x.body).map x.appendSymbol) y = _
    rw [PMF.map_apply, tsum_fintype]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [LanguageModel.nextPMF_apply]
  rw [step, ENNReal.toReal_sum fun c _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split_ifs <;> simp)]
  refine sum_congr rfl fun c _ => ?_
  change p.next x.body c * (if x.appendSymbol c = y then 1 else 0) = _
  by_cases h : y = x.appendSymbol c
  · simp [h, ENNReal.toReal_ofReal (p.next_nonneg _ _)]
  · simp [h, Ne.symm h]

/-- The `t`-step probabilities of the MDP chain are the iterated step kernel, read in `ℝ`. -/
theorem stateKernel_pow_eq_iterate (t : ℕ) (x y : Text A N) :
    ((textMDP N R).stateKernel p.policy ^ t) x y
      = (DStoch.iterate p.stepKernel t x y).toReal := by
  induction t generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, DStoch.iterate_zero, DStoch.id_apply, PMF.pure_apply]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, DStoch.iterate_succ, DStoch.comp_apply_apply, tsum_fintype,
      ENNReal.toReal_sum fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    refine sum_congr rfl fun z _ => ?_
    rw [stateKernel_apply, ih, ENNReal.toReal_mul]

open Classical in
/-- **The `t`-step distribution of the MDP chain.** Started at `x`, the chain is at `y` after `t`
steps with probability `π(y | x)` if `y` can be reached in `t` steps, and `0` otherwise. -/
theorem stateKernel_pow_apply (t : ℕ) (x y : Text A N) :
    ((textMDP N R).stateKernel p.policy ^ t) x y
      = if Text.StepCondition t x y then p.prob y x else 0 := by
  rw [stateKernel_pow_eq_iterate, LanguageModel.iterate_stepKernel_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (p.prob_nonneg y x)
  · rfl

/-- **Proposition 2.9 as the distribution of a trajectory.** After `N` steps the chain has
stopped. Started at `x`, it is at `y` with probability `π(y | x)` if `y ∈ T(x)` and `0`
otherwise. So the final text of a trajectory of the policy has Bradley and Vigneaux's distribution
`π(- | x)` on the terminating states. -/
theorem stateKernel_pow_cutoff (x y : Text A N) :
    ((textMDP N R).stateKernel p.policy ^ N) x y
      = if y ∈ x.terminatingStates then p.prob y x else 0 := by
  rw [stateKernel_pow_apply]
  simp only [Text.stepCondition_iff_mem_terminatingStates (Nat.le_add_left N x.length)]

/-- **The probabilities of the final text add up to `1`.** Summing the `N`-step distribution
over all texts gives `∑_{y ∈ T(x)} π(y | x) = 1`, which is Proposition 2.9. -/
theorem sum_stateKernel_pow_cutoff (x : Text A N) :
    ∑ y, ((textMDP N R).stateKernel p.policy ^ N) x y = 1 := by
  simp only [stateKernel_pow_cutoff, ← sum_filter, filter_mem_eq_inter, univ_inter]
  exact p.sum_prob_terminatingStates x

/-! ### Sanity instance -/

/-- **Sanity check.** Take the completely random model on two tokens with cutoff `3`. After `3`
steps from the root prompt `⊥`, the chain is at the finished text `⊥ true †` with probability
`1/9`, which is not zero. This is `π(⊥ true † | ⊥) = p(true | ⊥) p(† | ⊥ true)`, and the same
number as in `llmPolicy_sanity`. -/
theorem trajectory_sanity (R : Text Bool 3 → ℝ) :
    ((textMDP 3 R).stateKernel (LanguageModel.uniform Bool).policy ^ 3) (Text.root (by decide))
      ⟨[true], true, by decide⟩ = 1 / 9 := by
  have hmem : (⟨[true], true, by decide⟩ : Text Bool 3)
      ∈ (Text.root (by decide) : Text Bool 3).terminatingStates :=
    Text.mem_terminatingStates.2 ⟨Text.root_le _ _, Or.inl rfl⟩
  rw [stateKernel_pow_cutoff, ite_eq_left hmem, LanguageModel.prob_true_stop_from_root]
  simp only [LanguageModel.uniform_next, Fintype.card_bool]
  norm_num

end TextMagnitude
