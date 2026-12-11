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
| Every `K(ℓ)` is affine in `V`; the optimality operator is not (concrete form of HS2 Sec. 5: policy improvement is not `K` of an optic) | `StochOptic.costate_isAffine`, `chain_optimalityOperator_not_affine`, `chain_not_costate` | `Affinity.lean` | proved on the two-state chain; the paper's currying argument is not formalized |
| Example 5 (gridworld), one value-improvement step computed exactly | `gridworld_value_improvement` | `Gridworld.lean` | proved |

## Findings

Checked against the paper's stated hypotheses. A claim is called wrong only when Lean computes
a different answer from the printed one under the paper's own rules.

* **Example 5 and Figure 1 miss the corner self-loop.** The text says: the transition "prevents
  the agent from moving outside the boundary", the reward is `1` at the top-left corner, the
  value starts as the immediate reward with `V(0,0) = 1`, and the policy moves up. Value
  improvement (equation (2)) then gives `V'(0,0) = U(0,0,↑) + β V(0,0) = 1 + β`, because up
  from the corner stays in the corner. The paper says the step "differs with `V` only at
  `(0,1) ↦ β`" and Figure 1 shows the corner staying at `1`. Lean computes the whole step:
  `gridworld_value_improvement` and `gridworld_corner_changes`. The claim holds if the corner is
  made absorbing with no further reward, which the text does not say. Adversarial check: the
  coordinates `(i, j)` are read as (column, row), the only reading under which the paper's
  `(0,1) ↦ β` and `(1,0) ↦ ←` are both correct; the corner value `1 + β` does not depend on it.
* **Tie-breaking in Example 5's policy improvement (not an error).** The claim that the improved
  policy differs from `π` only at `(1,0)` needs ties to resolve to `↑`. With "the first
  maximiser" in the listed order `{←, →, ↑, ↓}` the policy would change in many more cells. We
  list this as a tacit assumption.
* **Typographical slip, Section 5.** The Q-learning update is printed
  `q'(x', a) = (1 - α) q(x, a) + α (r + β max q(x', a'))`. The updated entry must be `(x, a)`:
  the right side averages the old value at `(x, a)` with the target. Not a result; no Lean item.
