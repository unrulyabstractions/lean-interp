# Status: Value Iteration is Optic Composition

Papers: Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv:2206.04547,
ACT 2022; "HS" below) and *Reinforcement Learning in Categorical Cybernetics* (arXiv:2404.02688,
ACT 2024; "HS2" below). No `sorry`, no new axiom. Everything is built on the shared
`Common.MDP` (`FiniteMDP`, `StationaryPolicy`, `FiniteMDP.value`) and on the Kleisli category
`Common.DStoch`. No MDP is redefined.

**What the encoding is.** An optic is stored as one representative `(M, forward, backward)`,
not as a coend class. Optics are compared through their action on costates (the functor `K`),
which is what the paper uses. The backward objects are the reals, as in every MDP of the paper,
so the backward pass is a function from residuals to affine maps `r ↦ c + w r`. This is the
free-convex-set case of `Conv(∆(M) ⊗ ℝ, ℝ)`.

| Item | Lean name | File | Status |
|---|---|---|---|
| Lenses `(get, put)`, composition (HS Sec. 3.1, Ex. 1) | `Lens`, `Lens.comp` | `Lens.lean` | proved |
| `K` on lenses is functorial; iteration (HS Sec. 3.1) | `Lens.costate_comp`, `Lens.costate_pow` | `Lens.lean` | proved |
| Stochastic optic in `Optic_{Mark,Conv}`, residual in `DStoch` (HS Sec. 4.3) | `StochOptic`, `StochOptic.comp` | `Optic.lean` | defined |
| `K` is functorial on stochastic optics (HS Sec. 3.1; HS2 Prop. 4.2, unparametrised) | `StochOptic.costate_comp`, `costate_id`, `costate_pow` | `Optic.lean` | proved |
| Transition optic `λ` and policy optic `π` (HS Sec. 4, 4.3) | `transitionOptic`, `policyOptic` | `Bellman.lean` | defined |
| `K(λ)(V) = q`, the action value, eq. (4) | `costate_transitionOptic` | `Bellman.lean` | proved |
| **The Bellman backup is an optic**: `K(π ; λ)(V) = 𝔅_π V`, eq. (6); HS2 Sec. 5 `𝔅_π = K(ℓ_π)` | `costate_backupOptic` | `Bellman.lean` | proved |
| The backup is `r_π + β K_π V` of `Common.MDP` | `bellmanOperator_eq_kernel_form` | `Bellman.lean` | proved |
| `V^π` of `Common.MDP` is the backup's fixed point | `bellmanOperator_value` | `Bellman.lean` | proved |
| **Value iteration is iterated optic composition** | `costate_valueIterationOptic` | `ValueIteration.lean` | proved |
| **The composite converges to `FiniteMDP.value`**, geometric rate, any start (HS Intro) | `tendsto_valueIteration`, `abs_iterate_sub_value_le` | `ValueIteration.lean` | proved |
| Finite-horizon value iteration: from `0` the `n`-th guess is `∑_{t<n} βᵗ Kᵗ r_π` | `bellman_iterate_zero` | `ValueIteration.lean` | proved |
| `β = 1`, absorbed chain: composite reaches `FiniteMDP.episodeValue` | `episodeValue_eq_iterate` | `ValueIteration.lean` | proved |
| Deterministic lenses, eq. (2) (HS Sec. 4.1) | `transitionLens`, `policyLens`, `costate_backupLens` | `Deterministic.lean` | proved |
| Stochastic optic extends the lens on point-mass transitions | `costate_backupOptic_deterministic` | `Deterministic.lean` | proved |
| Sanity: two-state chain, `(2/3, 4/3)`, non-constant | `chain_backup_zero`, `chain_valueIteration`, `chain_lens_agrees` | `ValueIteration.lean`, `Deterministic.lean` | proved |
| Optimality operator `V ↦ maxₐ q_V(·, a)`; greedy policy backs up to it (HS Sec. 2.2, eq. (5)) | `optimalityOperator`, `greedyPolicy`, `bellmanOperator_greedyPolicy` | `Optimality.lean` | proved |
| **Value iteration with policy improvement is optic composition**: greedy backups close to `n` optimality steps (HS Intro) | `greedyChain`, `costate_greedyChain` | `Optimality.lean` | proved |
| Optimality operator is a `β`-contraction; `V*` its fixed point | `contractingWith_optimalityOperator`, `optimalValue`, `optimalityOperator_optimalValue` | `OptimalValue.lean` | proved |
| **The greedy composite converges to `V*`** (HS Intro, Sec. 4.3) | `tendsto_greedyChain` | `OptimalValue.lean` | proved |
| `V^π ≤ V*` for every policy; the greedy policy of `V*` attains `V*` | `value_le_optimalValue`, `value_greedyPolicy_optimalValue` | `OptimalValue.lean` | proved |
| Sanity: chain has `V* = (1, 2)`, strictly above `(2/3, 4/3)` | `chain_optimalValue`, `chain_value_lt_optimalValue` | `OptimalValue.lean` | proved |
| Every `K(ℓ)` is affine in `V`; the optimality operator is not (concrete form of HS2 Sec. 5 for the value-valued max operator on one chain; the paper's `argmax` returns a policy, which we do not treat) | `StochOptic.costate_isAffine`, `chain_optimalityOperator_not_affine`, `chain_not_costate` | `Affinity.lean` | proved on the two-state chain; the paper's currying argument is not formalized |
| Example 5 (gridworld), one value-improvement step computed exactly | `gridworld_value_improvement` | `Gridworld.lean` | proved |
| State-action optic `λ ; π : S × A ⟶ S × A`, flipped order (HS Sec. 5); `K(λ ; π)(q) = λ # π # q` | `stateActionOptic`, `qBackup`, `costate_stateActionOptic` | `QLearning.lean` | proved |
| `Q^π` of `Common.MDP` is the fixed point of the Q-backup (`qValue_eq_reward_add_next`) | `qBackup_qValue` | `QLearning.lean` | proved |
| **The `n`-fold state-action composite converges to `FiniteMDP.qValue`**, any start | `qValueIterationOptic`, `costate_qValueIterationOptic`, `tendsto_qValueIteration` | `QLearning.lean` | proved |
| Greedy state-action step (policy improvement, then `λ # π # q`) closes to `r + β ∑ P max_{a'} q`; HS Sec. 5's fused step uses the previous `π`, one update behind | `qGreedyPolicy`, `greedyQOptic`, `qOptimalityOperator`, `costate_greedyQOptic` | `QLearning.lean` | proved |
| `Q* = q_{V*}` is a fixed point; `maxₐ Q*(s, a) = V*(s)`; greedy composite converges to `Q*` | `optimalQValue`, `qOptimalityOperator_optimalQValue`, `qMax_optimalQValue`, `greedyQChain`, `tendsto_greedyQChain` | `QLearning.lean` | proved |
| Sanity: chain `Q^π = (1/3, 2/3, 4/3, 5/3)`, `Q* = (1/2, 1, 3/2, 2)` checked as a fixed point by hand | `chain_qValue`, `chain_qValueIteration`, `chain_qOptimalityOperator_fixed`, `chain_optimalQValue` | `QLearning.lean` | proved |
| **Q-learning is sampled state-action value iteration**: `E_{s'}[r + β max q(s', ·)]` is the greedy optic's costate (HS Sec. 5) | `qLearningTarget`, `expectation_qLearningTarget` | `TDTargets.lean` | proved |
| SARSA and Expected SARSA targets average to `K(λ ; π)(q)` (HS2 Ex. 2.1) | `sarsaTarget`, `expectedSarsaTarget`, `expectation_sarsaTarget`, `expectation_expectedSarsaTarget`, `expectation_expectation_sarsaTarget` | `TDTargets.lean` | proved |
| TD update `q(s, a) ← (1 - α) q(s, a) + α G`; `α = 1` replaces, `α = 0` keeps; exact target at a fixed point keeps the table for every `α` | `tdUpdate`, `tdUpdate_one`, `tdUpdate_zero`, `tdUpdate_fixedPoint`, `tdUpdate_expected_qLearning_optimalQValue`, `tdUpdate_expected_sarsa_qValue` | `TDTargets.lean` | proved |
| SARSA Bellman operator as a parametrised lens, `Υ = S × A × ℝ × S × A`, `K`-image `(s, a, r + γ Q(s', a'))` (HS2 Sec. 5.1) | `ParaLens`, `SarsaSample`, `sarsaLens`, `costate_sarsaLens`, `applyTarget_costate_sarsaLens` | `TDTargets.lean` | proved |
| Q-learning target as a parametrised lens closed by the curried table | `QLearningSample`, `qLearningLens`, `costate_qLearningLens` | `TDTargets.lean` | proved; our encoding, the paper gives a lens only for SARSA |
| Harmonic steps `1 / (n + 1)` meet the step-size hypotheses of Robbins-Siegmund | `harmonicStepSize_robbinsSiegmund`, `ae_tendsto_zero_of_harmonic`, `harmonic_almostSupermartingale_example` | `TDTargets.lean` | proved; step sizes only, no convergence of Q-learning |
| Sanity: one Q-learning target, one TD update and one SARSA lens image on the chain | `chain_qLearningTarget`, `chain_tdUpdate`, `chain_tdUpdate_fixed`, `chain_costate_sarsaLens` | `TDTargets.lean` | proved |

## Findings

Checked against the paper's stated hypotheses. A claim is called wrong only when Lean computes
a different answer from the printed one under the paper's own rules.

* **Example 5 and Figure 1 miss the corner self-loop.** The text says: the transition "prevents
  the agent from moving outside the boundary", the reward is `1` at the top-left corner, the
  value starts as the immediate reward with `V(0,0) = 1`, and the policy moves up. Value
  improvement (equation (2)) then gives `V'(0,0) = U(0,0,↑) + β V(0,0) = 1 + β`, because up
  from the corner stays in the corner. The paper says the step "differs with `V` only at
  `(0,1) ↦ β`" and Figure 1 shows the corner staying at `1`. Lean computes the whole step:
  `gridworld_value_improvement` and `gridworld_corner_changes`. The claim holds if the corner is a
  terminal state whose value is frozen at `1` and never backed up (an absorbing corner with
  reward `0` still gives `β` there), which the text does not say. Adversarial check: the
  coordinates `(i, j)` are read as (column, row), the only reading under which the paper's
  `(0,1) ↦ β` and `(1,0) ↦ ←` are both correct; the corner value `1 + β` does not depend on it.
* **Tie-breaking in Example 5's policy improvement (not an error).** The claim that the improved
  policy differs from `π` only at `(1,0)` needs ties to resolve to `↑`. With "the first
  maximiser" in the listed order `{←, →, ↑, ↓}` the policy would change in many more cells. We
  list this as a tacit assumption.
* **Typographical slip, Section 5.** The Q-learning update is printed
  `q'(x', a) = (1 - α) q(x, a) + α (r + β max q(x', a'))`. The updated entry must be `(x, a)`:
  the right side averages the old value at `(x, a)` with the target. Not a result; no Lean item.

**Q-learning and TD targets: hypotheses and not formalized.**

* HS Section 5 treats a deterministic process. We state it for the stochastic optics of Section
  4.3, which contain it. The TD update changes the entry `(x, a)` the sample visits (see the
  Section 5 slip under Findings).
* Not formalized: convergence of Q-learning or SARSA. That needs every pair visited infinitely
  often, bounded reward noise, and the almost-supermartingale inequality for the error of the
  asynchronous update. We only check the step-size hypotheses of Robbins-Siegmund.
* Not formalized: `n`-SARSA (HS2 Example 2.1 gives its target, which we did not formalize).
* Analogies only: the off-policy behaviour and target policies of HS2 Example 2.2 and Section 6,
  and the cotangent-vector reading of `S × A × ℝ` in HS2 Section 5.1. The papers give them no
  precise statement.

## Shared code and bridges

* Uses `Common.MDP` (`FiniteMDP`, `value`, `stateKernel`) and `Common.DStoch` (the probability
  monad). No MDP is redefined.
* Bridges, all in `LeanInterp/Bridges/`, with their rows in `Bridges/STATUS.md`:
  `ValueIterationOpticsTorchLean` and `...TorchLeanTerminal` (optic composites close to TorchLean's
  Bellman operators), `ValueIterationOpticsLLMPolicy` and `...LLMPolicyChannel` (text MDP and
  Bradley and Vigneaux's Equation 6), `ValueIterationOpticsGradientLens` (concrete lenses are
  `GradientLearning` lenses).
* Analogies, not proved: stochastic optics against `GradientLearning` lenses and against Bayesian
  lenses. Their backward passes differ in kind.
