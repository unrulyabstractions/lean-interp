import LeanInterp.ValueIterationOptics.Optimality

/-!
# Convergence of value iteration to the optimal value

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Introduction and Section 4.3: value iteration "also converges to the optimal policy and value
function". The paper cites Bertsekas, and Sutton and Barto, for the proof. We prove it for the
shared finite MDP, with the contraction principle of Mathlib.

**Plain intuition.** One round of the optimality operator moves two guesses closer by the
discount factor, because the best look-ahead value shifts by at most `β` times the shift in the
guess. A shrinking map on a complete space has exactly one fixed point, and every start
converges to it. That fixed point is the optimal value `V*`. It lies above the value of every
policy, and the greedy policy for `V*` attains it.

Main declarations:

From `Optimality.lean`: `actionValue M β V s a` is the look-ahead value `R(s,a) + β ∑ P V` of
action `a`; `optimalityOperator` takes the maximum over `a`; `greedyPolicy` picks a maximizing
action; `greedyChain n` composes `n` backup optics with greedy policies.

* `contractingWith_optimalityOperator`: the optimality operator is a `β`-contraction.
* `optimalValue`: its unique fixed point `V*`.
* `tendsto_greedyChain`: **the optic composite with greedy policies converges to `V*`**.
* `value_le_optimalValue`: `V^π ≤ V*` for every stationary policy.
* `value_greedyPolicy_optimalValue`: the greedy policy of `V*` has value `V*`.
* `chain_optimalValue`: on the two-state chain, `V* = (1, 2)`, strictly above the value
  `(2/3, 4/3)` of `switchPolicy`.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset Filter

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [Nonempty A]
variable (M : FiniteMDP S A)

omit [Nonempty A] in
/-- A bound `B` on the guess difference bounds the shift of each action's look-ahead value by
`β B`. -/
theorem actionValue_le_add {β : ℝ} (hβ : 0 ≤ β) {V W : S → ℝ} {B : ℝ}
    (hB : ∀ s, |V s - W s| ≤ B) (s : S) (a : A) :
    actionValue M β V s a ≤ actionValue M β W s a + β * B := by
  have hsum : ∑ s', M.trans s a s' * V s' ≤ ∑ s', M.trans s a s' * W s' + B := by
    calc ∑ s', M.trans s a s' * V s' ≤ ∑ s', (M.trans s a s' * W s' + M.trans s a s' * B) :=
          sum_le_sum fun s' _ => by
            have := (abs_le.1 (hB s')).2
            nlinarith [M.trans_nonneg s a s']
      _ = ∑ s', M.trans s a s' * W s' + B := by
          rw [sum_add_distrib, ← sum_mul, M.trans_sum, one_mul]
  unfold actionValue
  nlinarith

/-- **The optimality operator shifts by at most `β` times the guess difference.** -/
theorem abs_optimalityOperator_sub_le {β : ℝ} (hβ : 0 ≤ β) {V W : S → ℝ} {B : ℝ}
    (hB : ∀ s, |V s - W s| ≤ B) (s : S) :
    |optimalityOperator M β V s - optimalityOperator M β W s| ≤ β * B := by
  have one_side : ∀ {V W : S → ℝ}, (∀ s, |V s - W s| ≤ B) →
      optimalityOperator M β V s ≤ optimalityOperator M β W s + β * B := fun hB' =>
    sup'_le _ _ fun a _ => (actionValue_le_add M hβ hB' s a).trans
      (add_le_add_left (actionValue_le_optimalityOperator M β _ s a) _)
  have h1 := one_side hB
  have h2 := one_side (V := W) (W := V) fun s' => by rw [abs_sub_comm]; exact hB s'
  rw [abs_le]
  constructor <;> linarith

/-- **The optimality operator is a contraction** with factor the discount, for the supremum
distance on value functions. Mathlib states contraction factors as nonnegative reals, so the
discount is converted with `Real.toNNReal`. -/
theorem contractingWith_optimalityOperator :
    ContractingWith (Real.toNNReal M.discount) (optimalityOperator M M.discount) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  · rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).2 M.discount_lt_one
  · rw [Real.coe_toNNReal _ M.discount_nonneg]
    refine (dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)).2 fun s => ?_
    rw [Real.dist_eq]
    exact abs_optimalityOperator_sub_le M M.discount_nonneg
      (fun s' => by simpa [Real.dist_eq] using dist_le_pi_dist V W s') s

/-- **The optimal value `V*`**: the unique fixed point of the optimality operator. -/
noncomputable def optimalValue : S → ℝ :=
  ContractingWith.fixedPoint _ (contractingWith_optimalityOperator M)

/-- The optimal value satisfies the **Bellman optimality equation** (equation (5)). -/
theorem optimalityOperator_optimalValue :
    optimalityOperator M M.discount (optimalValue M) = optimalValue M :=
  ContractingWith.fixedPoint_isFixedPt _

/-- Any fixed point of the optimality operator is the optimal value. -/
theorem eq_optimalValue_of_fixedPoint {w : S → ℝ}
    (hw : optimalityOperator M M.discount w = w) : w = optimalValue M :=
  ContractingWith.fixedPoint_unique _ hw

/-- **The optic composite with greedy policies converges to the optimal value** (Introduction
and Section 4.3), from every starting guess. By `costate_greedyChain`, the left side is the
optimality operator applied `n` times to `V₀`, and the contraction principle gives convergence. -/
theorem tendsto_greedyChain [DecidableEq A] (V₀ : S → ℝ) (s : S) :
    Tendsto (fun n => (greedyChain M M.discount V₀ n).costate V₀ s) atTop
      (nhds (optimalValue M s)) := by
  have := ContractingWith.tendsto_iterate_fixedPoint (contractingWith_optimalityOperator M) V₀
  simp only [costate_greedyChain]
  exact tendsto_pi_nhds.1 this s

/-- The optimality operator is monotone: larger guesses give larger look-ahead values. -/
theorem optimalityOperator_mono {V W : S → ℝ} (h : ∀ s, V s ≤ W s) (s : S) :
    optimalityOperator M M.discount V s ≤ optimalityOperator M M.discount W s := by
  refine sup'_le _ _ fun a _ => (?_ : actionValue M _ V s a ≤ _).trans
    (actionValue_le_optimalityOperator M _ W s a)
  unfold actionValue
  have : ∑ s', M.trans s a s' * V s' ≤ ∑ s', M.trans s a s' * W s' :=
    sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (M.trans_nonneg s a s')
  nlinarith [M.discount_nonneg]

variable [DecidableEq S]

/-- **The optimal value dominates the value of every policy.** Starting value iteration at
`V^π`, the guess never falls, because one optimality step beats one `π` step, and `V^π` is
fixed by `π`'s step. -/
theorem value_le_optimalValue (π : StationaryPolicy S A) (s : S) :
    M.value π s ≤ optimalValue M s := by
  have grows : ∀ n s, M.value π s ≤ (optimalityOperator M M.discount)^[n] (M.value π) s := by
    intro n
    induction n with
    | zero => intro s; exact le_rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply']
      calc M.value π s = bellmanOperator M π M.discount (M.value π) s := by
              rw [bellmanOperator_value]
        _ ≤ optimalityOperator M M.discount (M.value π) s :=
              bellmanOperator_le_optimalityOperator M π _ _ s
        _ ≤ _ := optimalityOperator_mono M ih s
  have lim := tendsto_pi_nhds.1
    (ContractingWith.tendsto_iterate_fixedPoint (contractingWith_optimalityOperator M)
      (M.value π)) s
  exact ge_of_tendsto' lim fun n => grows n s

/-- **The greedy policy of `V*` is optimal**: its value is `V*` (Introduction: value iteration
"converges to the optimal policy and value function"). -/
theorem value_greedyPolicy_optimalValue [DecidableEq A] (s : S) :
    M.value (greedyPolicy M M.discount (optimalValue M)) s = optimalValue M s := by
  symm
  refine M.eq_value_of_bellman (greedyPolicy M M.discount (optimalValue M)) (fun s' => ?_) s
  have := congrFun (bellmanOperator_greedyPolicy M M.discount (optimalValue M)) s'
  rw [optimalityOperator_optimalValue] at this
  exact this.symm

/-! ### A concrete example -/

/-- **Sanity: the optimal value of the two-state chain.** In `chainMDP` the best plan is to move
to state `1` and stay. This gives `V* = (1, 2)`. It is strictly above the value `(2/3, 4/3)` of
`switchPolicy`, so `V^π ≤ V*` is not an equality here and the statements are not vacuous. -/
theorem chain_optimalValue (s : Fin 2) :
    optimalValue chainMDP s = if s = 1 then 2 else 1 := by
  have fixed : optimalityOperator chainMDP chainMDP.discount
      (fun s : Fin 2 => if s = 1 then 2 else 1) = fun s : Fin 2 => if s = 1 then 2 else 1 := by
    funext s
    have hmax : ∀ s : Fin 2, (univ : Finset (Fin 2)).sup' univ_nonempty
        (actionValue chainMDP chainMDP.discount (fun s : Fin 2 => if s = 1 then 2 else 1) s)
        = (if s = 1 then 1 else 0) + 1 := fun s => by
      refine le_antisymm (sup'_le _ _ fun a _ => ?_) (le_sup'_of_le _ (mem_univ 1) ?_)
      · fin_cases s <;> fin_cases a <;> simp [actionValue, chainMDP] <;> norm_num
      · fin_cases s <;> simp [actionValue, chainMDP]
    unfold optimalityOperator
    rw [hmax s]
    fin_cases s <;> simp
    norm_num
  exact (congrFun (eq_optimalValue_of_fixedPoint chainMDP fixed) s).symm

/-- **Sanity: the optimum is strictly better than `switchPolicy` at state `0`.** -/
theorem chain_value_lt_optimalValue :
    chainMDP.value switchPolicy 0 < optimalValue chainMDP 0 := by
  rw [chainMDP_value, chain_optimalValue]
  norm_num

end LeanInterp.ValueIterationOptics
