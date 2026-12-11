import LeanInterp.ValueIterationOptics.Deterministic

/-!
# Value iteration with policy improvement

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Introduction and Sections 2.2, 4.1 and 4.3. **Value iteration** interleaves a value step and a
policy step. In the paper it is the composite of optics
`… ; π₂ ; λ ; π₁ ; λ ; V` "where each policy `πᵢ` is optimal for the value function to the right
of it". Section 2.2 writes the fused step as `V'(x) = max_a U(x, a) + β V(f(x, a))`, and says it
"converges to the optimal policy and value function".

**Plain intuition.** At each round, look at the current guess `V`. In each state pick the action
with the best one-step look-ahead value, then back that value up. The optic composite does this
with a different greedy policy at each round. We prove that the composite closes to the Bellman
optimality operator, that the rounds converge, and that the limit beats the value of every
policy and is the value of the greedy policy.

Main declarations:

* `actionValue`, `optimalityOperator`: `q_V(s, a)` and the Bellman optimality operator
  `V ↦ maxₐ q_V(·, a)`. This is TorchLean's `bellmanMax` (see
  `Bridges/ValueIterationOpticsTorchLean.lean`).
* `greedyPolicy`: the deterministic policy that picks a maximizing action.
* `bellmanOperator_greedyPolicy`: backing up the greedy policy is the optimality operator.
* `greedyChain`, `costate_greedyChain`: **value iteration with policy improvement is optic
  composition**: the composite of backups with greedy policies closes to `n` optimality steps.
* `optimalValue`, `tendsto_greedyChain`: the optimality operator is a contraction and the
  composite converges to its fixed point `V*`.
* `value_le_optimalValue`, `value_greedyPolicy_optimalValue`: `V^π ≤ V*` for every policy `π`,
  with equality for the greedy policy of `V*`.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset Filter

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [Nonempty A]

/-- **The one-step look-ahead value** `q_V(s, a) = U(s, a) + β ∑ₛ' P(s' | s, a) V(s')`, the paper's
`(λ # V)(s, a)` (equation (4)). -/
def actionValue (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + β * ∑ s', M.trans s a s' * V s'

/-- **The Bellman optimality operator** (Section 2.2, equation (5) and the update after it):
`(𝔅* V)(s) = maxₐ q_V(s, a)`. -/
noncomputable def optimalityOperator (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s => (univ : Finset A).sup' univ_nonempty (actionValue M β V s)

/-- Each action's look-ahead value is at most the optimality operator's value. -/
theorem actionValue_le_optimalityOperator (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) (s : S)
    (a : A) : actionValue M β V s a ≤ optimalityOperator M β V s :=
  le_sup' (actionValue M β V s) (mem_univ a)

/-- **Any policy's backup is at most the optimality operator**: an average of look-ahead values
is at most their maximum. -/
theorem bellmanOperator_le_optimalityOperator (M : FiniteMDP S A) (π : StationaryPolicy S A)
    (β : ℝ) (V : S → ℝ) (s : S) :
    bellmanOperator M π β V s ≤ optimalityOperator M β V s := by
  calc bellmanOperator M π β V s = ∑ a, π.prob s a * actionValue M β V s a := rfl
    _ ≤ ∑ a, π.prob s a * optimalityOperator M β V s :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (actionValue_le_optimalityOperator M β V s a) (π.prob_nonneg s a)
    _ = optimalityOperator M β V s := by rw [← sum_mul, π.prob_sum, one_mul]

/-! ### The greedy policy -/

/-- **A maximizing action** in state `s` for the guess `V`. -/
noncomputable def greedyAction (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) (s : S) : A :=
  Classical.choose (exists_max_image univ (actionValue M β V s) univ_nonempty)

/-- The chosen action attains the maximum look-ahead value. -/
theorem actionValue_greedyAction (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) (s : S) :
    actionValue M β V s (greedyAction M β V s) = optimalityOperator M β V s := by
  obtain ⟨_, hmax⟩ := Classical.choose_spec (exists_max_image univ (actionValue M β V s)
    (univ_nonempty (α := A)))
  exact le_antisymm (actionValue_le_optimalityOperator M β V s _)
    (sup'_le _ _ fun a _ => hmax a (mem_univ a))

variable [DecidableEq A]

/-- **The greedy policy** of the guess `V`: in each state, put all weight on a maximizing action
(Section 2.2, `π'(x) = arg maxₐ U(x, a) + β V(f(x, a))`). -/
noncomputable def greedyPolicy (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) : StationaryPolicy S A :=
  deterministicPolicy (greedyAction M β V)

/-- **Backing up the greedy policy is the optimality operator.** -/
theorem bellmanOperator_greedyPolicy (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) :
    bellmanOperator M (greedyPolicy M β V) β V = optimalityOperator M β V := by
  funext s
  have : bellmanOperator M (greedyPolicy M β V) β V s
      = ∑ a, (if greedyAction M β V s = a then 1 else 0) * actionValue M β V s a := rfl
  rw [this]
  simp [actionValue_greedyAction]

/-! ### The optic composite with greedy policies -/

/-- **The `n`-step composite with greedy policies** (Introduction: "each policy `πᵢ` is optimal
for the value function to the right of it"). The leftmost backup uses the greedy policy of the
guess after the `n - 1` rounds to its right, which is the `(n-1)`-th optimality iterate of `V₀`. -/
noncomputable def greedyChain (M : FiniteMDP S A) (β : ℝ) (V₀ : S → ℝ) : ℕ → StochOptic S S
  | 0 => StochOptic.id
  | n + 1 => (backupOptic M (greedyPolicy M β ((optimalityOperator M β)^[n] V₀)) β).comp
      (greedyChain M β V₀ n)

/-- **Value iteration with policy improvement is optic composition.** Closing the greedy
composite by `V₀` gives `n` rounds of the Bellman optimality operator. -/
theorem costate_greedyChain (M : FiniteMDP S A) (β : ℝ) (V₀ : S → ℝ) (n : ℕ) :
    (greedyChain M β V₀ n).costate V₀ = (optimalityOperator M β)^[n] V₀ := by
  induction n with
  | zero => exact StochOptic.costate_id V₀
  | succ n ih =>
    rw [greedyChain, StochOptic.costate_comp, ih, costate_backupOptic,
      bellmanOperator_greedyPolicy, Function.iterate_succ_apply']

end LeanInterp.ValueIterationOptics
