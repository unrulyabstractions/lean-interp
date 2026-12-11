import LeanInterp.Common.MDP

/-!
# Undiscounted (episodic) values in a finite MDP

Common.MDP discounts the future by `γ < 1`. Many problems have no discount and stop by
themselves. Text generation is one: the model writes until it ends or hits a length cutoff, and
every episode is finite. For such a problem the right value is the plain sum of expected
rewards, `V(s) = ∑ₜ (Kᵗ r_π)(s)`, which has only finitely many nonzero terms.

This file defines that value inside the same `FiniteMDP`, ignoring its `discount` field. It
proves the Bellman equations for it. The proof is the discounted one with `γ = 1`, which needs
convergence instead of `γ < 1`. We take convergence as a hypothesis, and show it holds when the
chain is absorbed: `K ^ T r_π = 0` for some `T`.

Main declarations:

* `FiniteMDP.episodeValue`, `FiniteMDP.episodeQValue`.
* `FiniteMDP.stateKernel_mulVec`: one step of the policy's chain acts on a vector `w` by
  `s ↦ ∑ₐ π(a | s) ∑ₛ' P(s' | s, a) w(s')`.
* `FiniteMDP.episodeValue_eq_reward_add_next`, `FiniteMDP.episodeValue_eq_sum_episodeQValue`: the
  Bellman equations.
* `FiniteMDP.summable_episode_of_absorbed`: a policy that is absorbed has a finite episodic sum.
-/

open Matrix Finset

namespace LeanInterp.FiniteMDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
variable (M : FiniteMDP S A) (π : StationaryPolicy S A)

/-- **The episodic value** `V(s) = ∑ₜ (Kᵗ r_π)(s)`: the expected total reward, with no discount.
It is meaningful when the series converges, for instance when the chain is absorbed
(`summable_episode_of_absorbed`). -/
noncomputable def episodeValue : S → ℝ :=
  discountedSum 1 (M.stateKernel π) (M.stateReward π)

/-- **The episodic action value**: the reward for `a` in `s`, plus the episodic value of the
next state. -/
noncomputable def episodeQValue (s : S) (a : A) : ℝ :=
  M.reward s a + ∑ s', M.trans s a s' * M.episodeValue π s'

omit [DecidableEq S] in
/-- One step of the policy's chain acts on a vector `w` by averaging over the action and then
over the next state. -/
theorem stateKernel_mulVec (w : S → ℝ) (s : S) :
    (M.stateKernel π *ᵥ w) s = ∑ a, π.prob s a * ∑ s', M.trans s a s' * w s' := by
  simp only [mulVec, dotProduct, stateKernel, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun s' _ => by ring

/-- **A policy that is absorbed has a finite episodic sum.** If the chain's `T`-step expected
reward vanishes, `K ^ T r_π = 0`, the series defining `episodeValue` has finitely many nonzero
terms. -/
theorem summable_episode_of_absorbed {T : ℕ} (h : M.stateKernel π ^ T *ᵥ M.stateReward π = 0)
    (s : S) : Summable fun t : ℕ => (1 : ℝ) ^ t * (M.stateKernel π ^ t *ᵥ M.stateReward π) s :=
  summable_of_pow_mulVec_eq_zero 1 h s

variable {M π}

/-- **Bellman equation, kernel form, without discount**: `V = r_π + K V`. -/
theorem episodeValue_eq_reward_add_next {T : ℕ}
    (h : M.stateKernel π ^ T *ᵥ M.stateReward π = 0) (s : S) :
    M.episodeValue π s = M.stateReward π s + (M.stateKernel π *ᵥ M.episodeValue π) s := by
  have := discountedSum_eq_of_summable (γ := 1) (M.summable_episode_of_absorbed π h) s
  rwa [one_mul] at this

/-- **Bellman expectation equation, without discount**: the episodic value of a state is the
policy's average of the episodic action values, `V(s) = ∑ₐ π(a | s) Q(s, a)`. -/
theorem episodeValue_eq_sum_episodeQValue {T : ℕ}
    (h : M.stateKernel π ^ T *ᵥ M.stateReward π = 0) (s : S) :
    M.episodeValue π s = ∑ a, π.prob s a * M.episodeQValue π s a := by
  rw [episodeValue_eq_reward_add_next h s, stateKernel_mulVec, stateReward, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold episodeQValue
  ring

end LeanInterp.FiniteMDP
