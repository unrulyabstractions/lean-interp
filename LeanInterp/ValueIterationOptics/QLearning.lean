import LeanInterp.ValueIterationOptics.OptimalValue

/-!
# State-action value iteration is optic composition

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Section 5. A **state-action value function** (a Q-table) `q : S × A → ℝ` scores each pair of a
state and an action. The paper improves it by the composite `λ # π # q`. The transition optic
`λ` comes first and the policy optic `π` second, which is the reverse of the order for state
values (Section 4). The paper puts it this way: "composition of the `λ` optic with `π` is
flipped", because we want an optic from `S × A` to `S × A`.

**Plain intuition.** Start at a pair `(s, a)`. Collect the reward, sample the next state `s'`,
let the policy pick the next action `a'`, and read the guess `q(s', a')`. Averaging the
discounted guess over `s'` and `a'` and adding the reward gives the new guess for `(s, a)`. With
the greedy policy of `q`, the next action is the best one, and the new guess uses
`max_{a'} q(s', a')`. That is the step Q-learning samples.

The paper's Section 5 treats a deterministic process. We state everything for the stochastic
optics of Section 4.3, which contain the deterministic case.

Main declarations:

* `stateActionOptic`: the flipped composite `λ ; π : S × A ⟶ S × A`.
* `costate_stateActionOptic`: closing it by `q` is `qBackup`, the Bellman operator for `Q`.
* `qBackup_qValue`: `Q^π` of `Common.MDP` is its fixed point.
* `tendsto_qValueIteration`: **the `n`-fold composite closed by any `q₀` converges to `Q^π`**.
* `costate_greedyQOptic`: with the greedy policy of `q`, the composite closes to
  `qOptimalityOperator`, `(s, a) ↦ r + β ∑ P(s' | s, a) max_{a'} q(s', a')`.
* `optimalQValue`, `qOptimalityOperator_optimalQValue`, `qMax_optimalQValue`: `Q*` is its fixed
  point and its row maxima are `V*`.
* `tendsto_greedyQChain`: the composite with greedy policies converges to `Q*`.
* `chain_qValue`, `chain_optimalQValue`: the Q-tables of the two-state chain, by hand.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset Filter

universe u

variable {S A : Type u} [Fintype S] [Fintype A]

/-! ### Value improvement for state-action values -/

/-- **The policy average of a Q-table**: `s ↦ ∑ₐ π(a | s) q(s, a)`. It is the paper's `π # q`,
the state value of following `π` for one step and then scoring by `q`. -/
def policyAverage (π : StationaryPolicy S A) (q : S × A → ℝ) : S → ℝ :=
  fun s => ∑ a, π.prob s a * q (s, a)

/-- **The state-action value optic** `λ ; π : S × A ⟶ S × A` (Section 5). The forward pass
takes the transition first, then lets the policy pick the next action. -/
noncomputable def stateActionOptic (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ) :
    StochOptic (S × A) (S × A) :=
  (transitionOptic M β).comp (policyOptic π)

/-- **The Bellman operator for state-action values** (Section 5, value improvement
`q ↦ λ # π # q`): `q'(s, a) = r(s, a) + β ∑ₛ' P(s' | s, a) ∑ₐ' π(a' | s') q(s', a')`. -/
def qBackup (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ) (q : S × A → ℝ) :
    S × A → ℝ :=
  fun sa => M.reward sa.1 sa.2 + β * ∑ s', M.trans sa.1 sa.2 s' * ∑ a', π.prob s' a' * q (s', a')

/-- The Q-backup is the one-step look-ahead value of the policy average of `q`. -/
theorem qBackup_eq_actionValue (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ)
    (q : S × A → ℝ) :
    qBackup M π β q = fun sa => actionValue M β (policyAverage π q) sa.1 sa.2 := rfl

/-- **The flipped composite closes to the Q-backup** (Section 5): `K(λ ; π)(q) = λ # π # q`. -/
theorem costate_stateActionOptic (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ)
    (q : S × A → ℝ) : (stateActionOptic M π β).costate q = qBackup M π β q := by
  funext ⟨s, a⟩
  rw [stateActionOptic, StochOptic.costate_comp, costate_transitionOptic]
  simp only [costate_policyOptic]
  rfl

/-- **`Q^π` of `Common.MDP` is a fixed point of the Q-backup**, with the MDP's own discount. This
is the Bellman equation for `Q`, `FiniteMDP.qValue_eq_reward_add_next`. -/
theorem qBackup_qValue [DecidableEq S] (M : FiniteMDP S A) (π : StationaryPolicy S A) :
    qBackup M π M.discount (fun sa => M.qValue π sa.1 sa.2) = fun sa => M.qValue π sa.1 sa.2 := by
  funext ⟨s, a⟩
  exact (M.qValue_eq_reward_add_next π s a).symm

/-- After one Q-backup, the next `n` backups track `n` state-value backups: the Q-table is the
look-ahead value of the `n`-th Bellman iterate of the policy average of `q₀`. -/
theorem qBackup_iterate_succ (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ)
    (q₀ : S × A → ℝ) (n : ℕ) :
    (qBackup M π β)^[n + 1] q₀
      = fun sa => actionValue M β ((bellmanOperator M π β)^[n] (policyAverage π q₀)) sa.1 sa.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

/-- The look-ahead value is continuous in the guess: if `V i → W` pointwise, then
`q_{V i}(s, a) → q_W(s, a)`. -/
theorem tendsto_actionValue (M : FiniteMDP S A) (β : ℝ) {ι : Type*} {l : Filter ι}
    {V : ι → S → ℝ} {W : S → ℝ} (h : ∀ s', Tendsto (fun i => V i s') l (nhds (W s')))
    (s : S) (a : A) :
    Tendsto (fun i => actionValue M β (V i) s a) l (nhds (actionValue M β W s a)) := by
  unfold actionValue
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun s' _ => tendsto_const_nhds.mul (h s')))

/-- **The `n`-step state-action optic**: the `n`-fold composite of `λ ; π` at the MDP's own
discount. -/
noncomputable def qValueIterationOptic (M : FiniteMDP S A) (π : StationaryPolicy S A) (n : ℕ) :
    StochOptic (S × A) (S × A) :=
  (stateActionOptic M π M.discount).pow n

/-- **State-action value iteration is iterated optic composition.** Closing the `n`-step
composite by `q₀` gives `n` Q-backups of `q₀`. -/
theorem costate_qValueIterationOptic (M : FiniteMDP S A) (π : StationaryPolicy S A) (n : ℕ)
    (q₀ : S × A → ℝ) :
    (qValueIterationOptic M π n).costate q₀ = (qBackup M π M.discount)^[n] q₀ := by
  rw [qValueIterationOptic, StochOptic.costate_pow]
  congr 1
  funext q
  exact costate_stateActionOptic M π M.discount q

/-- **The state-action composite converges to `Q^π`** (Section 5 with the convergence of the
Introduction). For every start `q₀` and every pair `(s, a)`, the `n`-step composite closed by
`q₀` tends to `FiniteMDP.qValue`. The proof reduces to `tendsto_valueIteration`. -/
theorem tendsto_qValueIteration [DecidableEq S] (M : FiniteMDP S A) (π : StationaryPolicy S A)
    (q₀ : S × A → ℝ) (s : S) (a : A) :
    Tendsto (fun n => (qValueIterationOptic M π n).costate q₀ (s, a)) atTop
      (nhds (M.qValue π s a)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [costate_qValueIterationOptic, qBackup_iterate_succ]
  have hV : ∀ s', Tendsto (fun n => (bellmanOperator M π M.discount)^[n]
      (policyAverage π q₀) s') atTop (nhds (M.value π s')) := fun s' => by
    simpa only [costate_valueIterationOptic] using
      tendsto_valueIteration M π (policyAverage π q₀) s'
  exact tendsto_actionValue M M.discount hV s a

/-! ### The greedy step -/

variable [Nonempty A]

/-- **The best entry of a row of the Q-table**: `max_{a} q(s, a)`. -/
noncomputable def qMax (q : S × A → ℝ) (s : S) : ℝ :=
  (univ : Finset A).sup' univ_nonempty fun a => q (s, a)

/-- **A greedy action of a Q-table**: an action with the largest entry in row `s`. -/
noncomputable def qGreedyAction (q : S × A → ℝ) (s : S) : A :=
  Classical.choose (exists_max_image univ (fun a => q (s, a)) univ_nonempty)

omit [Fintype S] in
/-- The greedy action attains the row maximum. -/
theorem apply_qGreedyAction (q : S × A → ℝ) (s : S) : q (s, qGreedyAction q s) = qMax q s := by
  obtain ⟨_, hmax⟩ := Classical.choose_spec
    (exists_max_image univ (fun a => q (s, a)) (univ_nonempty (α := A)))
  exact le_antisymm (le_sup' (fun a => q (s, a)) (mem_univ _))
    (sup'_le _ _ fun a _ => hmax a (mem_univ a))

/-- **The greedy policy of a Q-table** (Section 5, policy improvement `x ↦ arg maxₐ q(x, a)`):
in each state, all weight on a greedy action. -/
noncomputable def qGreedyPolicy [DecidableEq A] (q : S × A → ℝ) : StationaryPolicy S A :=
  deterministicPolicy (qGreedyAction q)

omit [Fintype S] in
/-- Averaging a Q-table over its own greedy policy gives its row maxima. -/
theorem policyAverage_qGreedyPolicy [DecidableEq A] (q : S × A → ℝ) :
    policyAverage (qGreedyPolicy q) q = qMax q := by
  funext s
  simp [policyAverage, qGreedyPolicy, deterministicPolicy, apply_qGreedyAction]

/-- **The Bellman optimality operator for state-action values**:
`q'(s, a) = r(s, a) + β ∑ₛ' P(s' | s, a) max_{a'} q(s', a')`. -/
noncomputable def qOptimalityOperator (M : FiniteMDP S A) (β : ℝ) (q : S × A → ℝ) : S × A → ℝ :=
  fun sa => M.reward sa.1 sa.2 + β * ∑ s', M.trans sa.1 sa.2 s' * qMax q s'

/-- The optimality operator for `Q` is the look-ahead value of the row maxima of `q`. -/
theorem qOptimalityOperator_eq_actionValue (M : FiniteMDP S A) (β : ℝ) (q : S × A → ℝ) :
    qOptimalityOperator M β q = fun sa => actionValue M β (qMax q) sa.1 sa.2 := rfl

/-- **The greedy state-action step**: the optic `λ ; π` with `π` the greedy policy of `q`. It
runs policy improvement, then value improvement with the improved policy. The fused step of
Section 5, `(π, q) ↦ (arg max q, λ # π # q)`, closes `λ ; π` with the previous policy `π`
instead. So its values lag one policy update behind this step. -/
noncomputable def greedyQOptic [DecidableEq A] (M : FiniteMDP S A) (β : ℝ) (q : S × A → ℝ) :
    StochOptic (S × A) (S × A) :=
  stateActionOptic M (qGreedyPolicy q) β

/-- **The greedy step closes to the optimality operator for `Q`**:
`λ # π_greedy(q) # q = (s, a) ↦ r + β ∑ P(s' | s, a) max_{a'} q(s', a')`. -/
theorem costate_greedyQOptic [DecidableEq A] (M : FiniteMDP S A) (β : ℝ) (q : S × A → ℝ) :
    (greedyQOptic M β q).costate q = qOptimalityOperator M β q := by
  rw [greedyQOptic, costate_stateActionOptic, qBackup_eq_actionValue,
    policyAverage_qGreedyPolicy]
  rfl

/-- **The optimal Q-table** `Q*(s, a) = r(s, a) + γ ∑ₛ' P(s' | s, a) V*(s')`: the look-ahead
value of the optimal state value. -/
noncomputable def optimalQValue (M : FiniteMDP S A) : S × A → ℝ :=
  fun sa => actionValue M M.discount (optimalValue M) sa.1 sa.2

/-- **The row maxima of `Q*` are `V*`**: `maxₐ Q*(s, a) = V*(s)`. -/
theorem qMax_optimalQValue (M : FiniteMDP S A) : qMax (optimalQValue M) = optimalValue M :=
  optimalityOperator_optimalValue M

/-- **`Q*` is a fixed point of the optimality operator for `Q`**. -/
theorem qOptimalityOperator_optimalQValue (M : FiniteMDP S A) :
    qOptimalityOperator M M.discount (optimalQValue M) = optimalQValue M := by
  rw [qOptimalityOperator_eq_actionValue, qMax_optimalQValue]
  rfl

/-- After one optimality step for `Q`, the next `n` steps track `n` state-value optimality steps
of the row maxima of `q₀`. -/
theorem qOptimalityOperator_iterate_succ (M : FiniteMDP S A) (β : ℝ) (q₀ : S × A → ℝ) (n : ℕ) :
    (qOptimalityOperator M β)^[n + 1] q₀
      = fun sa => actionValue M β ((optimalityOperator M β)^[n] (qMax q₀)) sa.1 sa.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

/-- **The `n`-step greedy state-action composite**, a variant of Section 5's state-action
value iteration without its one-step policy lag (see `greedyQOptic`). The leftmost step uses the
greedy policy of the Q-table after the `n - 1` steps to its right. -/
noncomputable def greedyQChain [DecidableEq A] (M : FiniteMDP S A) (β : ℝ) (q₀ : S × A → ℝ) :
    ℕ → StochOptic (S × A) (S × A)
  | 0 => StochOptic.id
  | n + 1 => (greedyQOptic M β ((qOptimalityOperator M β)^[n] q₀)).comp (greedyQChain M β q₀ n)

/-- **State-action value iteration is optic composition**: closing the greedy composite by `q₀`
gives `n` optimality steps for `Q`. -/
theorem costate_greedyQChain [DecidableEq A] (M : FiniteMDP S A) (β : ℝ) (q₀ : S × A → ℝ)
    (n : ℕ) : (greedyQChain M β q₀ n).costate q₀ = (qOptimalityOperator M β)^[n] q₀ := by
  induction n with
  | zero => exact StochOptic.costate_id q₀
  | succ n ih =>
    rw [greedyQChain, StochOptic.costate_comp, ih, costate_greedyQOptic,
      Function.iterate_succ_apply']

/-- **The greedy state-action composite converges to `Q*`**, from every starting table. -/
theorem tendsto_greedyQChain [DecidableEq A] (M : FiniteMDP S A) (q₀ : S × A → ℝ) (s : S)
    (a : A) :
    Tendsto (fun n => (greedyQChain M M.discount q₀ n).costate q₀ (s, a)) atTop
      (nhds (optimalQValue M (s, a))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [costate_greedyQChain, qOptimalityOperator_iterate_succ]
  have hV := ContractingWith.tendsto_iterate_fixedPoint (contractingWith_optimalityOperator M)
    (qMax q₀)
  exact tendsto_actionValue M M.discount (fun s' => tendsto_pi_nhds.1 hV s') s a

/-! ### The two-state chain -/

/-- On two actions, the row maximum is the larger of the two entries. -/
theorem qMax_fin_two {T : Type} (q : T × Fin 2 → ℝ) (s : T) :
    qMax q s = max (q (s, 0)) (q (s, 1)) := by
  have row : ∀ a : Fin 2, q (s, a) ≤ qMax q s := fun a =>
    le_sup' (fun a : Fin 2 => q (s, a)) (mem_univ a)
  refine le_antisymm (sup'_le _ _ fun a _ => ?_) (max_le (row 0) (row 1))
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **Sanity: the Q-table of `switchPolicy` on the chain.** It is
`Q^π(s, a) = [s = 1] + V^π(a) / 2` with `V^π = (2/3, 4/3)`, so the four entries are
`1/3, 2/3, 4/3, 5/3`. They differ, so the convergence theorem is not about a constant. -/
theorem chain_qValue (s a : Fin 2) :
    chainMDP.qValue switchPolicy s a
      = (if s = 1 then 1 else 0) + (if a = 1 then 2 / 3 else 1 / 3) := by
  rw [FiniteMDP.qValue]
  simp only [chainMDP_value]
  fin_cases s <;> fin_cases a <;> simp [chainMDP] <;> norm_num

/-- **Sanity: state-action value iteration on the chain** converges to the table of
`chain_qValue`, from the zero table. -/
theorem chain_qValueIteration (s a : Fin 2) :
    Tendsto (fun n => (qValueIterationOptic chainMDP switchPolicy n).costate 0 (s, a)) atTop
      (nhds ((if s = 1 then 1 else 0) + (if a = 1 then 2 / 3 else 1 / 3))) := by
  rw [← chain_qValue]
  exact tendsto_qValueIteration chainMDP switchPolicy 0 s a

/-- **The optimal Q-table of the chain, by hand**: `Q*(s, a) = [s = 1] + V*(a) / 2` with
`V* = (1, 2)`, so the four entries are `1/2, 1, 3/2, 2`. -/
noncomputable def chainOptimalQTable : Fin 2 × Fin 2 → ℝ :=
  fun sa => (if sa.1 = 1 then 1 else 0) + (if sa.2 = 1 then 1 else 1 / 2)

/-- **Sanity: the hand-computed table is a fixed point** of the optimality operator for `Q`.
We check the four entries directly, without the general theorem. -/
theorem chain_qOptimalityOperator_fixed :
    qOptimalityOperator chainMDP chainMDP.discount chainOptimalQTable = chainOptimalQTable := by
  funext ⟨s, a⟩
  simp only [qOptimalityOperator, qMax_fin_two]
  fin_cases s <;> fin_cases a <;> simp [chainMDP, chainOptimalQTable] <;> norm_num

/-- **Sanity: the optimal Q-table of the chain is the hand-computed one**, and its row maxima
are `V* = (1, 2)`. -/
theorem chain_optimalQValue :
    optimalQValue chainMDP = chainOptimalQTable ∧
      qMax chainOptimalQTable = fun s => if s = 1 then 2 else 1 := by
  have table : optimalQValue chainMDP = chainOptimalQTable := by
    funext ⟨s, a⟩
    simp only [optimalQValue, actionValue, chain_optimalValue]
    fin_cases s <;> fin_cases a <;> simp [chainMDP, chainOptimalQTable]
  refine ⟨table, ?_⟩
  rw [← table, qMax_optimalQValue]
  exact funext chain_optimalValue

end LeanInterp.ValueIterationOptics
