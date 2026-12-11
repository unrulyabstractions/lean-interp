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
