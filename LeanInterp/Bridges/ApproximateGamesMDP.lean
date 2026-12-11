import LeanInterp.ApproximateGames.Basic
import LeanInterp.Common.MDP

/-!
# Bridge: `ε`-optimal policies and approximate selection functions

Ghani, *A Category Theoretic Approach to Compositional Approximation in Game Theory*
(arXiv 2509.20932), Section 6, suggests that an `ε`-optimal policy of a Markov decision process
is one that is optimal for a utility function `u'` with `u' ∼ε u`. This file compares that idea
with the shared MDP code (`Common.MDP`).

Here `Q^π(s, a)` is the reward of `a` now plus the discounted value of following `π` afterwards.

**Two notions.** A policy `π` is **`ε`-optimal** (`IsEpsOptimal`) when no policy beats its value by
more than `ε` at any state. This is a statement about values. A policy is **`ε`-selected**
(`IsApproxSelected`) when at every state each action it plays lies in `T_ε argmax` of the action
values `Q^π(s, ·)`. This is a statement about one step, in the paper's selection-function
language. The paper's `T_ε` is `2ε`-argmax on the reals (`approx_argmax_eq_epsArgmax`).

**What holds.**

* `IsApproxSelected` is equivalent to the textbook rule "play only `2ε`-greedy actions"
  (`isApproxSelected_iff`).
* An `ε`-selected policy is `2ε / (1 − γ)`-optimal (`isEpsOptimal_of_approxSelected`). The loss per
  step is at most `2ε`, and the geometric series over the discount multiplies the loss by
  `1 / (1 − γ)`.

**What fails.** The converse is false, even in a one-state MDP (`epsOptimal_not_approxSelected`).
A policy can be `1/5`-optimal and still play an action whose `Q` value is far below the best, if it
plays that action with small probability.

The paper defines no `ε`-optimal policy precisely, so the two notions are ours.
-/

open Finset Matrix

namespace Bridges.ApproximateGamesMDP

open ApproximateGames LeanInterp

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **`ε`-optimal policy.** No policy earns more than `ε` above `π` at any state. -/
def IsEpsOptimal (M : FiniteMDP S A) (ε : ℝ) (π : StationaryPolicy S A) : Prop :=
  ∀ (π' : StationaryPolicy S A) (s : S), M.value π' s ≤ M.value π s + ε

/-- **`ε`-selected policy.** At every state, every action that `π` plays with positive
probability lies in `T_ε argmax` of the action values `Q^π(s, ·)`. -/
def IsApproxSelected (M : FiniteMDP S A) (ε : ℝ) (π : StationaryPolicy S A) : Prop :=
  ∀ s a, π.prob s a ≠ 0 → a ∈ SelFun.approx (ENNReal.ofReal ε) argmax (M.qValue π s)

/-- `ε`-selected is the textbook rule: play only actions whose `Q` value is within `2ε` of the
best. -/
theorem isApproxSelected_iff (M : FiniteMDP S A) {ε : ℝ} (hε : 0 ≤ ε)
    (π : StationaryPolicy S A) :
    IsApproxSelected M ε π ↔ ∀ s a, π.prob s a ≠ 0 → a ∈ epsArgmax (2 * ε) (M.qValue π s) := by
  rw [IsApproxSelected]
  simp only [approx_argmax_eq_epsArgmax hε]

/-- **An `ε`-selected policy is `2ε / (1 − γ)`-optimal.** Let `π'` be any policy and `d` its value
minus the value of `π`. One step of `π'` against `Q^π` gains at most `2ε` over `π`, so
`d ≤ 2ε + γ K d`, where `K` is the state-to-state transition matrix under `π'`.
At a state where `d` is largest this gives
`d ≤ 2ε / (1 − γ)`. -/
theorem isEpsOptimal_of_approxSelected (M : FiniteMDP S A) {ε : ℝ} (hε : 0 ≤ ε)
    (π : StationaryPolicy S A) (h : IsApproxSelected M ε π) :
    IsEpsOptimal M (2 * ε / (1 - M.discount)) π := by
  rw [isApproxSelected_iff M hε] at h
  intro π' s₀
  have hγ := M.discount_lt_one
  have hγ0 := M.discount_nonneg
  -- the advantage of one step of `π'` is at most `2ε`
  have adv : ∀ s, ∑ a, π'.prob s a * M.qValue π s a - M.value π s ≤ 2 * ε := by
    intro s
    have hne : Nonempty A := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := π.prob_sum s
      simp at this
    obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ (M.qValue π s)
      ⟨Classical.arbitrary A, mem_univ _⟩
    have hle : ∑ a, π'.prob s a * M.qValue π s a ≤ M.qValue π s a₀ := by
      calc ∑ a, π'.prob s a * M.qValue π s a ≤ ∑ a, π'.prob s a * M.qValue π s a₀ :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ha₀ a (mem_univ a))
              (π'.prob_nonneg s a)
        _ = M.qValue π s a₀ := by rw [← sum_mul, π'.prob_sum, one_mul]
    have hge : M.qValue π s a₀ - 2 * ε ≤ M.value π s := by
      rw [M.value_eq_sum_qValue π s]
      calc M.qValue π s a₀ - 2 * ε = ∑ a, π.prob s a * (M.qValue π s a₀ - 2 * ε) := by
            rw [← sum_mul, π.prob_sum, one_mul]
        _ ≤ ∑ a, π.prob s a * M.qValue π s a := by
            refine sum_le_sum fun a _ => ?_
            by_cases hp : π.prob s a = 0
            · simp [hp]
            · exact mul_le_mul_of_nonneg_left (h s a hp a₀) (π.prob_nonneg s a)
    linarith
  -- the gap `d = V^π' - V^π` satisfies `d ≤ 2ε + γ K d`
  set d : S → ℝ := fun s => M.value π' s - M.value π s with hd
  have step : ∀ s, d s ≤ 2 * ε + M.discount * (M.stateKernel π' *ᵥ d) s := by
    intro s
    have h₁ := M.value_eq_reward_add_next π' s
    have h₂ := M.sum_policy_qValue π π' s
    have h₃ : (M.stateKernel π' *ᵥ d) s = (M.stateKernel π' *ᵥ M.value π') s
        - (M.stateKernel π' *ᵥ M.value π) s := by
      have : d = M.value π' - M.value π := rfl
      rw [this, Matrix.mulVec_sub]
      rfl
    have := adv s
    simp only [hd]
    rw [h₃]
    nlinarith
  obtain ⟨s₁, -, hs₁⟩ := exists_max_image univ d ⟨s₀, mem_univ _⟩
  have kd : (M.stateKernel π' *ᵥ d) s₁ ≤ d s₁ := by
    have hK := M.stateKernel_mem π'
    calc (M.stateKernel π' *ᵥ d) s₁ = ∑ s', M.stateKernel π' s₁ s' * d s' := rfl
      _ ≤ ∑ s', M.stateKernel π' s₁ s' * d s₁ :=
          sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hs₁ s' (mem_univ s'))
            (Matrix.nonneg_of_mem_rowStochastic hK)
      _ = d s₁ := by rw [← sum_mul, Matrix.sum_row_of_mem_rowStochastic hK, one_mul]
  have hmax : d s₁ ≤ 2 * ε / (1 - M.discount) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [step s₁, mul_le_mul_of_nonneg_left kd hγ0]
  have : d s₀ ≤ d s₁ := hs₁ s₀ (mem_univ _)
  simp only [hd] at this hmax ⊢
  linarith

/-! ### One-state examples -/

/-- A one-state MDP with two actions that both return to the state. Action `false` pays `1`;
action `true` pays `r`. The discount is `1/2`. -/
noncomputable def loopMDP (r : ℝ) : FiniteMDP Unit Bool where
  trans _ _ _ := 1
  reward _ a := if a then r else 1
  discount := 1 / 2
  trans_nonneg _ _ _ := by norm_num
  trans_sum _ _ := by simp
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

/-- The policy that plays `true` with probability `p` and `false` otherwise. -/
noncomputable def mixPolicy (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : StationaryPolicy Unit Bool where
  prob _ a := if a then p else 1 - p
  prob_nonneg _ a := by split_ifs <;> linarith
  prob_sum _ := by simp

/-- In `loopMDP r`, the action value is the reward plus half the state value. -/
theorem loopMDP_qValue (r : ℝ) (π : StationaryPolicy Unit Bool) (a : Bool) :
    (loopMDP r).qValue π () a = (if a then r else 1) + 1 / 2 * (loopMDP r).value π () := by
  change (if a then r else 1) + 1 / 2 * ∑ s' : Unit, 1 * (loopMDP r).value π s' = _
  rw [Fintype.sum_unique, one_mul]

/-- In `loopMDP r`, every policy has value `2 (π(false) + r π(true))`. -/
theorem loopMDP_value (r : ℝ) (π : StationaryPolicy Unit Bool) :
    (loopMDP r).value π () = 2 * (π.prob () false + r * π.prob () true) := by
  have h := (loopMDP r).value_eq_sum_qValue π ()
  have hsum := π.prob_sum ()
  rw [Fintype.sum_bool] at h hsum
  simp only [loopMDP_qValue] at h
  simp only [ite_true, Bool.false_eq_true, ite_false] at h
  have e : (loopMDP r).value π () * (π.prob () true + π.prob () false) =
      (loopMDP r).value π () := by rw [hsum, mul_one]
  linarith

/-- **Example for `isEpsOptimal_of_approxSelected`.** In `loopMDP (3/4)`, the uniform policy plays
`true`, which is not greedy: its `Q` value is `1/4` below that of `false`. It is `ε`-selected for
`ε = 1/8`, so the theorem says it is `1/2`-optimal. Its value is `7/4` against the optimum `2`. -/
theorem approxSelected_example :
    let π := mixPolicy (1 / 2) (by norm_num) (by norm_num)
    IsApproxSelected (loopMDP (3 / 4)) (1 / 8) π ∧
      (true ∉ argmax ((loopMDP (3 / 4)).qValue π ())) ∧
      IsEpsOptimal (loopMDP (3 / 4)) (2 * (1 / 8) / (1 - 1 / 2)) π ∧
      (loopMDP (3 / 4)).value π () = 7 / 4 := by
  intro π
  have hval : (loopMDP (3 / 4)).value π () = 7 / 4 := by
    rw [loopMDP_value]
    simp [π, mixPolicy]
    norm_num
  have hq : ∀ a, (loopMDP (3 / 4)).qValue π () a =
      (if a then 3 / 4 else 1) + 1 / 2 * (7 / 4) := by
    intro a
    rw [loopMDP_qValue, hval]
  have hsel : IsApproxSelected (loopMDP (3 / 4)) (1 / 8) π := by
    rw [isApproxSelected_iff _ (by norm_num)]
    intro s a _ a'
    obtain rfl : s = () := rfl
    rw [hq, hq]
    cases a <;> cases a' <;> norm_num
  refine ⟨hsel, ?_, ?_, hval⟩
  · intro h
    have := h false
    rw [hq, hq] at this
    norm_num at this
  · have := isEpsOptimal_of_approxSelected (loopMDP (3 / 4)) (by norm_num : (0 : ℝ) ≤ 1 / 8) π hsel
    simpa [loopMDP] using this

/-- **The converse fails.** In `loopMDP 0`, let `π` play `true` (payoff `0`) with probability
`1/10`. Every policy has value at most `2`, and `π` has value `9/5`, so `π` is `1/5`-optimal. But
the `Q` values of the two actions differ by `1`, so `true` is not in `T_ε argmax` when
`ε = 1/4`. So `π` is `1/5`-optimal but not `1/4`-selected. Letting the probability of `true`
tend to `0` suggests that no constant rescaling of `ε` works. We do not prove that stronger
claim. -/
theorem epsOptimal_not_approxSelected :
    let π := mixPolicy (1 / 10) (by norm_num) (by norm_num)
    IsEpsOptimal (loopMDP 0) (1 / 5) π ∧ ¬ IsApproxSelected (loopMDP 0) (1 / 4) π := by
  intro π
  have hval : (loopMDP 0).value π () = 9 / 5 := by
    rw [loopMDP_value]
    simp [π, mixPolicy]
    norm_num
  refine ⟨fun π' s => ?_, fun h => ?_⟩
  · obtain rfl : s = () := rfl
    rw [loopMDP_value, hval]
    have h₁ := π'.prob_nonneg () true
    have h₂ := π'.prob_nonneg () false
    have h₃ := π'.prob_sum ()
    simp only [Fintype.sum_bool] at h₃
    linarith
  · rw [isApproxSelected_iff _ (by norm_num)] at h
    have := h () true (by simp [π, mixPolicy]) false
    rw [loopMDP_qValue, loopMDP_qValue, hval] at this
    norm_num at this

end Bridges.ApproximateGamesMDP
