import LeanInterp.Common.MDPDiscounted
import LeanInterp.Common.Information

/-!
# Finite Markov decision processes

A **Markov decision process** (MDP) is a sequential decision problem. An agent sits in a state,
picks an action, receives a reward, and moves to a new state drawn from a transition kernel.
Future rewards are discounted by a factor `γ ∈ [0, 1)`. This file is the one shared home of
MDPs for the repository. It imports only Mathlib, through `Common.MDPDiscounted` and
`Common.Information`.

Everything is finite and written with real-valued vectors, as in `Common.Information`.

* A **policy** `π` is a stationary stochastic rule: `π(a | s)` is the chance of action `a` in
  state `s`.
* The **return** of a trajectory is `∑ₜ γᵗ r(sₜ, aₜ)`.
* The **state value** `V^π(s)` is the expected return when the agent starts in `s` and follows
  `π`. We define it as the discounted sum `∑ₜ γᵗ (Kᵗ r_π)(s)`, where `K` is the state-to-state
  kernel under `π` and `r_π` the expected one-step reward. This is the expected return, because
  `Kᵗ r_π` is the expected reward at time `t`.
* The **action value** `Q^π(s, a)` is the expected return after taking `a` in `s` first.
* The **occupancy measure** `ρ(s, a) = ∑ₜ γᵗ Pr(sₜ = s, aₜ = a)` is the discounted number of
  visits to each state-action pair.

Main declarations:

* `FiniteMDP`, `StationaryPolicy`, `FiniteMDP.value`, `FiniteMDP.qValue`.
* `FiniteMDP.value_eq_sum_qValue`, `FiniteMDP.qValue_eq_reward_add_next`: the **Bellman
  equations**.
* `FiniteMDP.eq_value_of_bellman`: the Bellman equation has exactly one solution.
* `FiniteMDP.sum_policy_qValue`: one step of another policy against `Q^π`.
* `FiniteMDP.occupancy`, `FiniteMDP.occupancy_total`, `FiniteMDP.sum_start_mul_discountedSum`.
* `FiniteMDP.expectedReturn_eq_occupancy_dot_reward`: **expected return `= ⟨ρ, r⟩`**.
* `chainMDP_value`, `chainMDP_expectedReturn`: a two-state example whose values we compute by
  hand.
-/

open Matrix Finset

namespace LeanInterp

/-- A **finite MDP**: finitely many states and actions, a transition probability
`trans s a s'`, a reward `reward s a`, and a discount `discount ∈ [0, 1)`. -/
structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- `trans s a s'` is the probability of moving to `s'` after taking `a` in `s`. -/
  trans : S → A → S → ℝ
  /-- `reward s a` is the reward for taking `a` in `s`. -/
  reward : S → A → ℝ
  /-- The discount factor `γ`. -/
  discount : ℝ
  /-- Transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  /-- From each state-action pair the probabilities add up to `1`. -/
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1
  /-- The discount is nonnegative. -/
  discount_nonneg : 0 ≤ discount
  /-- The discount is below `1`, so discounted sums converge. -/
  discount_lt_one : discount < 1

/-- A **stationary policy**: in each state, a probability distribution over actions. -/
structure StationaryPolicy (S A : Type*) [Fintype A] where
  /-- `prob s a` is the probability of choosing `a` in state `s`. -/
  prob : S → A → ℝ
  /-- Action probabilities are nonnegative. -/
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  /-- In each state the action probabilities add up to `1`. -/
  prob_sum : ∀ s, ∑ a, prob s a = 1

namespace FiniteMDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
variable (M : FiniteMDP S A) (π : StationaryPolicy S A)

/-! ### The Markov chain induced by a policy -/

/-- **The state kernel under `π`**: the chance of moving from `s` to `s'` in one step is
`∑ₐ π(a | s) P(s' | s, a)`. -/
def stateKernel : Matrix S S ℝ := fun s s' => ∑ a, π.prob s a * M.trans s a s'

/-- **The expected one-step reward under `π`**: `r_π(s) = ∑ₐ π(a | s) r(s, a)`. -/
def stateReward : S → ℝ := fun s => ∑ a, π.prob s a * M.reward s a

/-- The state kernel under a policy is row stochastic: an average of probability vectors. -/
theorem stateKernel_mem : M.stateKernel π ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun s s' => sum_nonneg fun a _ =>
    mul_nonneg (π.prob_nonneg s a) (M.trans_nonneg s a s'), fun s => ?_⟩
  simp only [stateKernel]
  rw [sum_comm]
  simp only [← mul_sum, M.trans_sum, mul_one, π.prob_sum]

/-- A crude bound on all rewards: the sum of their absolute values. -/
def rewardBound : ℝ := ∑ s, ∑ a, |M.reward s a|

omit [DecidableEq S] in
/-- Each single reward is at most the reward bound. -/
theorem abs_reward_le (s : S) (a : A) : |M.reward s a| ≤ M.rewardBound :=
  calc |M.reward s a| ≤ ∑ a', |M.reward s a'| :=
        single_le_sum (f := fun a' => |M.reward s a'|) (fun _ _ => abs_nonneg _) (mem_univ a)
    _ ≤ M.rewardBound :=
        single_le_sum (f := fun s' => ∑ a', |M.reward s' a'|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s)

omit [DecidableEq S] in
/-- The expected one-step reward is at most the reward bound. -/
theorem abs_stateReward_le (s : S) : |M.stateReward π s| ≤ M.rewardBound := by
  have each : ∀ a, |π.prob s a * M.reward s a| ≤ π.prob s a * M.rewardBound := fun a => by
    rw [abs_mul, abs_of_nonneg (π.prob_nonneg s a)]
    exact mul_le_mul_of_nonneg_left (M.abs_reward_le s a) (π.prob_nonneg s a)
  calc |M.stateReward π s| ≤ ∑ a, |π.prob s a * M.reward s a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, π.prob s a * M.rewardBound := sum_le_sum fun a _ => each a
    _ = M.rewardBound := by rw [← sum_mul, π.prob_sum, one_mul]

/-! ### Value and Q functions -/

/-- **The state value `V^π(s)`**: the expected discounted return from `s` under `π`. -/
noncomputable def value : S → ℝ :=
  discountedSum M.discount (M.stateKernel π) (M.stateReward π)

/-- **The action value `Q^π(s, a)`**: take `a` in `s`, then follow `π`. It is the reward now
plus the discounted expected value of the next state. -/
noncomputable def qValue (s : S) (a : A) : ℝ :=
  M.reward s a + M.discount * ∑ s', M.trans s a s' * M.value π s'

/-- **Bellman equation, kernel form**: `V = r_π + γ K V`. -/
theorem value_eq_reward_add_next (s : S) :
    M.value π s = M.stateReward π s + M.discount * (M.stateKernel π *ᵥ M.value π) s :=
  discountedSum_eq M.discount_nonneg M.discount_lt_one (M.stateKernel_mem π)
    (M.abs_stateReward_le π) s

/-- **One step of another policy against `Q^π`.** Following `π'` for one step and then `π` earns
`∑ₐ π'(a | s) Q^π(s, a) = r_{π'}(s) + γ (K_{π'} V^π)(s)`. -/
theorem sum_policy_qValue (π' : StationaryPolicy S A) (s : S) :
    ∑ a, π'.prob s a * M.qValue π s a
      = M.stateReward π' s + M.discount * (M.stateKernel π' *ᵥ M.value π) s := by
  have next : (M.stateKernel π' *ᵥ M.value π) s
      = ∑ a, π'.prob s a * ∑ s', M.trans s a s' * M.value π s' := by
    simp only [mulVec, dotProduct, stateKernel, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun s' _ => by ring
  rw [next, stateReward, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by unfold qValue; ring

/-- **Bellman expectation equation for `V`**: the value of a state is the policy's average of
the action values, `V^π(s) = ∑ₐ π(a | s) Q^π(s, a)`. -/
theorem value_eq_sum_qValue (s : S) : M.value π s = ∑ a, π.prob s a * M.qValue π s a := by
  rw [M.sum_policy_qValue π π s]
  exact M.value_eq_reward_add_next π s

/-- **Bellman equation for `Q`**:
`Q^π(s, a) = r(s, a) + γ ∑ₛ' P(s' | s, a) ∑ₐ' π(a' | s') Q^π(s', a')`. -/
theorem qValue_eq_reward_add_next (s : S) (a : A) :
    M.qValue π s a = M.reward s a
      + M.discount * ∑ s', M.trans s a s' * ∑ a', π.prob s' a' * M.qValue π s' a' := by
  have inner : ∀ s', ∑ a', π.prob s' a' * M.qValue π s' a' = M.value π s' :=
    fun s' => (M.value_eq_sum_qValue π s').symm
  simp only [inner]
  rfl

/-- **The Bellman equation has one solution.** A vector `w` that satisfies the Bellman
expectation equation `w(s) = ∑ₐ π(a | s) (r(s, a) + γ ∑ₛ' P(s' | s, a) w(s'))` is the value
function. -/
theorem eq_value_of_bellman {w : S → ℝ}
    (hw : ∀ s, w s = ∑ a, π.prob s a *
      (M.reward s a + M.discount * ∑ s', M.trans s a s' * w s')) (s : S) :
    w s = M.value π s := by
  refine eq_discountedSum_of_fixedPoint M.discount_nonneg M.discount_lt_one
    (M.stateKernel_mem π) (M.abs_stateReward_le π) (fun s => ?_) s
  rw [hw s]
  simp only [mulVec, dotProduct, stateKernel, stateReward, mul_sum, sum_mul, mul_add]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun s' _ => by ring

/-! ### Occupancy measure and expected return -/

/-- **The state distribution at time `t`**: start from `μ`, take `t` steps of the policy's
chain. As a row vector, `μ Kᵗ`. -/
def stateDistribution (μ : S → ℝ) (t : ℕ) : S → ℝ := μ ᵥ* (M.stateKernel π ^ t)

/-- The state distribution at each time is a probability distribution. -/
theorem isProbabilityVector_stateDistribution {μ : S → ℝ} (hμ : IsProbabilityVector μ) (t : ℕ) :
    IsProbabilityVector (M.stateDistribution π μ t) := by
  have hK : M.stateKernel π ^ t ∈ rowStochastic ℝ S := pow_mem (M.stateKernel_mem π) t
  refine ⟨nonneg_vecMul_of_mem_rowStochastic hK hμ.1, ?_⟩
  have := vecMul_dotProduct_one_eq_one_rowStochastic hK (x := μ)
    (by simpa [dotProduct] using hμ.2)
  simpa [dotProduct, stateDistribution] using this

/-- **The occupancy measure** `ρ(s, a) = π(a | s) ∑ₜ γᵗ Pr(sₜ = s)`: the discounted number of
visits to the pair `(s, a)`, for an agent that starts in `μ` and follows `π`. -/
noncomputable def occupancy (μ : S → ℝ) (s : S) (a : A) : ℝ :=
  π.prob s a * ∑' t : ℕ, M.discount ^ t * M.stateDistribution π μ t s

/-- **The expected return** from the start distribution `μ`: `∑ₛ μ(s) V^π(s)`. -/
noncomputable def expectedReturn (μ : S → ℝ) : ℝ := ∑ s, μ s * M.value π s

/-- The discounted visit count of each state converges. -/
theorem summable_visits {μ : S → ℝ} (hμ : IsProbabilityVector μ) (s : S) :
    Summable fun t : ℕ => M.discount ^ t * M.stateDistribution π μ t s := by
  refine summable_of_geometric_bound (B := 1) M.discount_nonneg M.discount_lt_one fun t => ?_
  have mem := M.isProbabilityVector_stateDistribution π hμ t
  have le_one : M.stateDistribution π μ t s ≤ 1 := by
    rw [← mem.2]
    exact single_le_sum (f := M.stateDistribution π μ t) (fun i _ => mem.1 i) (mem_univ s)
  rw [abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t), abs_of_nonneg (mem.1 s)]
  simpa using mul_le_mul_of_nonneg_left le_one (pow_nonneg M.discount_nonneg t)

/-- The occupancy measure is nonnegative. -/
theorem occupancy_nonneg {μ : S → ℝ} (hμ : IsProbabilityVector μ) (s : S) (a : A) :
    0 ≤ M.occupancy π μ s a :=
  mul_nonneg (π.prob_nonneg s a) (tsum_nonneg fun t =>
    mul_nonneg (pow_nonneg M.discount_nonneg t)
      ((M.isProbabilityVector_stateDistribution π hμ t).1 s))

/-- **Total occupancy is `1 / (1 - γ)`**: the agent takes one step per time unit and each step
at time `t` has weight `γᵗ`. -/
theorem occupancy_total {μ : S → ℝ} (hμ : IsProbabilityVector μ) :
    ∑ s, ∑ a, M.occupancy π μ s a = (1 - M.discount)⁻¹ := by
  have per_state : ∀ s, ∑ a, M.occupancy π μ s a
      = ∑' t : ℕ, M.discount ^ t * M.stateDistribution π μ t s := fun s => by
    simp only [occupancy]
    rw [← sum_mul, π.prob_sum, one_mul]
  simp only [per_state]
  rw [← Summable.tsum_finsetSum fun s _ => M.summable_visits π hμ s]
  have : ∀ t : ℕ, ∑ s, M.discount ^ t * M.stateDistribution π μ t s = M.discount ^ t := fun t => by
    rw [← mul_sum, (M.isProbabilityVector_stateDistribution π hμ t).2, mul_one]
  simp only [this]
  exact tsum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one

/-- **Start-weighted discounted sums as an occupancy pairing.** For any bounded vector `v`,
`∑ₛ μ(s) (∑ₜ γᵗ K_πᵗ v)(s) = ∑ₛ (∑ₜ γᵗ Pr(sₜ = s)) v(s)`. -/
theorem sum_start_mul_discountedSum {μ : S → ℝ} (hμ : IsProbabilityVector μ) {v : S → ℝ} {B : ℝ}
    (hv : ∀ s, |v s| ≤ B) :
    ∑ s, μ s * discountedSum M.discount (M.stateKernel π) v s
      = ∑ s, (∑' t : ℕ, M.discount ^ t * M.stateDistribution π μ t s) * v s := by
  set K := M.stateKernel π
  have summ_value := summable_discounted_term M.discount_nonneg M.discount_lt_one
    (M.stateKernel_mem π) hv
  have lhs : ∑ s, μ s * discountedSum M.discount K v s
      = ∑' t : ℕ, M.discount ^ t * ((μ ᵥ* K ^ t) ⬝ᵥ v) := by
    have swap := Summable.tsum_finsetSum (s := univ)
      (f := fun s t => μ s * (M.discount ^ t * (K ^ t *ᵥ v) s))
      fun s _ => (summ_value s).mul_left (μ s)
    have pull : ∀ s, μ s * ∑' t : ℕ, M.discount ^ t * (K ^ t *ᵥ v) s
        = ∑' t : ℕ, μ s * (M.discount ^ t * (K ^ t *ᵥ v) s) := fun s =>
      tsum_mul_left.symm
    simp only [discountedSum, pull]
    rw [← swap]
    refine tsum_congr fun t => ?_
    rw [← dotProduct_mulVec]
    simp only [dotProduct, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have rhs : ∑ s, (∑' t : ℕ, M.discount ^ t * M.stateDistribution π μ t s) * v s
      = ∑' t : ℕ, M.discount ^ t * ((μ ᵥ* K ^ t) ⬝ᵥ v) := by
    rw [Finset.sum_congr rfl fun s _ =>
      ((M.summable_visits π hμ s).tsum_mul_right (v s)).symm]
    rw [← Summable.tsum_finsetSum fun s _ => (M.summable_visits π hμ s).mul_right (v s)]
    refine tsum_congr fun t => ?_
    simp only [dotProduct, stateDistribution, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [lhs, rhs]

/-- **Expected return `= ⟨ρ, r⟩`.** The expected discounted return equals the pairing of the
occupancy measure with the reward. This turns a sequential problem into a linear one in `ρ`. -/
theorem expectedReturn_eq_occupancy_dot_reward {μ : S → ℝ} (hμ : IsProbabilityVector μ) :
    M.expectedReturn π μ = ∑ s, ∑ a, M.occupancy π μ s a * M.reward s a := by
  have inner : ∀ s, ∑ a, M.occupancy π μ s a * M.reward s a
      = (∑' t : ℕ, M.discount ^ t * M.stateDistribution π μ t s) * M.stateReward π s :=
    fun s => by
      simp only [occupancy, stateReward, mul_sum]
      exact sum_congr rfl fun a _ => by ring
  simp only [inner]
  exact M.sum_start_mul_discountedSum π hμ (M.abs_stateReward_le π)

end FiniteMDP

/-! ### A worked example -/

/-- **A two-state example.** The action is the next state (`trans s a s' = 1` iff `s' = a`).
Standing in state `1` pays `1`, standing in state `0` pays nothing. The discount is `1/2`. -/
noncomputable def chainMDP : FiniteMDP (Fin 2) (Fin 2) where
  trans s a s' := if s' = a then 1 else 0
  reward s _ := if s = 1 then 1 else 0
  discount := 1 / 2
  trans_nonneg s a s' := by split_ifs <;> norm_num
  trans_sum s a := by simp
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

/-- The policy that always moves to the other state. -/
noncomputable def switchPolicy : StationaryPolicy (Fin 2) (Fin 2) where
  prob s a := if a = 1 - s then 1 else 0
  prob_nonneg s a := by split_ifs <;> norm_num
  prob_sum s := by fin_cases s <;> simp

/-- **Sanity check for the Bellman equation.** In the example, `V(0) = 2/3` and `V(1) = 4/3`.
We solve `V₀ = γ V₁` and `V₁ = 1 + γ V₀` by hand. The uniqueness theorem then identifies the
series with this solution, so the values are nonzero and differ between the two states. -/
theorem chainMDP_value (s : Fin 2) :
    chainMDP.value switchPolicy s = if s = 1 then 4 / 3 else 2 / 3 := by
  symm
  refine chainMDP.eq_value_of_bellman switchPolicy (w := fun s => if s = 1 then 4 / 3 else 2 / 3)
    (fun s => ?_) s
  fin_cases s <;> simp [chainMDP, switchPolicy] <;> norm_num

/-- The point mass at state `0`: an agent that always starts there. -/
def startAtZero : Fin 2 → ℝ := fun s => if s = 0 then 1 else 0

/-- The point mass is a probability vector. -/
theorem startAtZero_isProbabilityVector : IsProbabilityVector startAtZero :=
  ⟨fun s => by unfold startAtZero; split_ifs <;> norm_num, by simp [startAtZero]⟩

/-- **Sanity check for the occupancy identity.** Starting at `0` the expected return is `2/3`,
the total occupancy is `2`, and the expected return is the pairing `⟨ρ, r⟩`. -/
theorem chainMDP_expectedReturn :
    chainMDP.expectedReturn switchPolicy startAtZero = 2 / 3 ∧
    ∑ s, ∑ a, chainMDP.occupancy switchPolicy startAtZero s a = 2 ∧
    ∑ s, ∑ a, chainMDP.occupancy switchPolicy startAtZero s a * chainMDP.reward s a = 2 / 3 := by
  have ret : chainMDP.expectedReturn switchPolicy startAtZero = 2 / 3 := by
    simp [FiniteMDP.expectedReturn, startAtZero, chainMDP_value]
  refine ⟨ret, ?_, ?_⟩
  · rw [chainMDP.occupancy_total switchPolicy startAtZero_isProbabilityVector]
    simp [chainMDP]
    norm_num
  · rw [← chainMDP.expectedReturn_eq_occupancy_dot_reward switchPolicy
      startAtZero_isProbabilityVector, ret]

end LeanInterp
