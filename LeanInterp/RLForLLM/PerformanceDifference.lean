import LeanInterp.Common.MDP

/-!
# The performance-difference lemma

How much better is a policy `π'` than a policy `π`? The **performance-difference lemma**
(Kakade and Langford, 2002) answers exactly. Let `A^π(s, a) = Q^π(s, a) - V^π(s)` be the
**advantage** of action `a` in state `s` under `π`: how much better `a` is than `π`'s average
choice. Then

  `J(π') - J(π) = ∑_{s,a} ρ^{π'}(s, a) · A^π(s, a)`,

where `ρ^{π'}` is the occupancy measure of `π'` (`Common.MDP`) and `J` the expected return. A new
policy improves exactly when, on the states it visits itself, it picks actions that `π` rates above
average. This is the starting point of TRPO and PPO (`RLForLLM.TrustRegion`).

Main declarations:

* `advantage`, `policyAdvantage`.
* `sum_advantage_self`: a policy has zero average advantage against itself.
* `value_sub_value_eq_discountedSum`: the state-wise form `V^{π'} - V^π = ∑ₜ γᵗ K'ᵗ δ`.
* `performance_difference`: the lemma.
* `performance_difference_sanity`: the two-state chain of `Common.MDP` with a nonzero gap.
-/

open Finset Matrix

namespace LeanInterp.FiniteMDP

open LeanInterp

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
variable (M : FiniteMDP S A)

/-- **The advantage** `A^π(s, a) = Q^π(s, a) - V^π(s)`: how much better action `a` is than the
policy's average choice in state `s`. -/
noncomputable def advantage (π : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  M.qValue π s a - M.value π s

/-- **The average advantage of `π'` against `π`** in state `s`: `δ(s) = ∑ₐ π'(a | s) A^π(s, a)`.
It is the one-step gain from following `π'` for one step and `π` afterwards. -/
noncomputable def policyAdvantage (π π' : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ a, π'.prob s a * M.advantage π s a

/-- **A policy has zero average advantage against itself**: `∑ₐ π(a | s) A^π(s, a) = 0`. This is
the Bellman equation `V = ∑ π Q`. -/
theorem sum_advantage_self (π : StationaryPolicy S A) (s : S) :
    ∑ a, π.prob s a * M.advantage π s a = 0 := by
  have : ∀ a, π.prob s a * M.advantage π s a
      = π.prob s a * M.qValue π s a - π.prob s a * M.value π s := fun a => by
    unfold advantage
    ring
  simp only [this, sum_sub_distrib, ← sum_mul, π.prob_sum, one_mul,
    ← M.value_eq_sum_qValue π s, sub_self]

/-- **The average advantage in terms of the kernel**:
`δ(s) = r_{π'}(s) + γ (K_{π'} V^π)(s) - V^π(s)`. -/
theorem policyAdvantage_eq (π π' : StationaryPolicy S A) (s : S) :
    M.policyAdvantage π π' s
      = M.stateReward π' s + M.discount * (M.stateKernel π' *ᵥ M.value π) s - M.value π s := by
  unfold policyAdvantage advantage
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, π'.prob_sum, one_mul]
  rw [M.sum_policy_qValue π π' s]

/-- **State-wise performance difference.** The gap `V^{π'} - V^π` is the discounted sum of the
average advantage `δ` along the chain of `π'`. -/
theorem value_sub_value_eq_discountedSum (π π' : StationaryPolicy S A) (s : S) :
    M.value π' s - M.value π s
      = discountedSum M.discount (M.stateKernel π') (M.policyAdvantage π π') s := by
  refine eq_discountedSum_of_fixedPoint M.discount_nonneg M.discount_lt_one
    (M.stateKernel_mem π') (B := ∑ s, |M.policyAdvantage π π' s|)
    (fun s => single_le_sum (f := fun s => |M.policyAdvantage π π' s|)
      (fun _ _ => abs_nonneg _) (mem_univ s))
    (w := fun s => M.value π' s - M.value π s) (fun s => ?_) s
  have bellman := M.value_eq_reward_add_next π' s
  have mulVec_sub : (M.stateKernel π' *ᵥ fun s => M.value π' s - M.value π s) s
      = (M.stateKernel π' *ᵥ M.value π') s - (M.stateKernel π' *ᵥ M.value π) s := by
    rw [show (fun s => M.value π' s - M.value π s) = M.value π' - M.value π from rfl,
      Matrix.mulVec_sub]
    rfl
  rw [mulVec_sub, M.policyAdvantage_eq π π' s]
  linarith

/-- **The performance-difference lemma** (Kakade and Langford 2002). For every start distribution
`μ`, `J(π') - J(π) = ∑_{s,a} ρ^{π'}(s, a) A^π(s, a)`. -/
theorem performance_difference (π π' : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : IsProbabilityVector μ) :
    M.expectedReturn π' μ - M.expectedReturn π μ
      = ∑ s, ∑ a, M.occupancy π' μ s a * M.advantage π s a := by
  have gap : M.expectedReturn π' μ - M.expectedReturn π μ
      = ∑ s, μ s * discountedSum M.discount (M.stateKernel π') (M.policyAdvantage π π') s := by
    unfold expectedReturn
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by
      rw [← mul_sub, M.value_sub_value_eq_discountedSum π π' s]
  rw [gap, M.sum_start_mul_discountedSum π' hμ (B := ∑ s, |M.policyAdvantage π π' s|)
    fun s => single_le_sum (f := fun s => |M.policyAdvantage π π' s|)
      (fun _ _ => abs_nonneg _) (mem_univ s)]
  refine sum_congr rfl fun s _ => ?_
  simp only [occupancy, policyAdvantage, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-! ### Sanity instance -/

/-- The policy that stays in the current state, in the two-state chain `chainMDP`. -/
noncomputable def stayPolicy : StationaryPolicy (Fin 2) (Fin 2) where
  prob s a := if a = s then 1 else 0
  prob_nonneg s a := by split_ifs <;> norm_num
  prob_sum s := by fin_cases s <;> simp

/-- Staying put earns `V(0) = 0` and `V(1) = 2` in `chainMDP` (reward `1` per step in state `1`,
discount `1/2`). -/
theorem chainMDP_value_stay (s : Fin 2) :
    chainMDP.value stayPolicy s = if s = 1 then 2 else 0 := by
  symm
  refine chainMDP.eq_value_of_bellman stayPolicy (w := fun s => if s = 1 then 2 else 0)
    (fun s => ?_) s
  fin_cases s
  · simp [chainMDP, stayPolicy]
  · simp [chainMDP, stayPolicy]
    norm_num

/-- **Sanity check for the performance-difference lemma.** In `chainMDP` from state `0`,
switching earns `2/3` and staying earns `0`. The lemma's right-hand side, computed from the
occupancy of the switching policy and the advantages of the staying policy, is the same
nonzero number. -/
theorem performance_difference_sanity :
    chainMDP.expectedReturn switchPolicy startAtZero
        - chainMDP.expectedReturn stayPolicy startAtZero = 2 / 3 ∧
    ∑ s, ∑ a, chainMDP.occupancy switchPolicy startAtZero s a
        * chainMDP.advantage stayPolicy s a = 2 / 3 := by
  have switch_return := (chainMDP_expectedReturn).1
  have stay_return : chainMDP.expectedReturn stayPolicy startAtZero = 0 := by
    simp [expectedReturn, startAtZero, chainMDP_value_stay]
  have gap : chainMDP.expectedReturn switchPolicy startAtZero
      - chainMDP.expectedReturn stayPolicy startAtZero = 2 / 3 := by
    rw [switch_return, stay_return]
    norm_num
  refine ⟨gap, ?_⟩
  rw [← chainMDP.performance_difference stayPolicy switchPolicy startAtZero_isProbabilityVector,
    gap]

end LeanInterp.FiniteMDP
