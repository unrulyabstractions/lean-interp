# Behavior dynamics: status

This folder is the first formal layer of one program. A **behavior** is a score
`b : Y → [0,1]` on finished texts. Generation reveals a text one token at a time, so the
conditional expectation of `b` given the prefix is a process on a finite tree. We prove five
theorems about that process. They use only `0 ≤ b ≤ 1`, so they apply to every instance of the
object listed in `Bridges/BehaviorDynamics.lean`.

Sources. Forking tokens: Bigelow et al. (arXiv 2412.07961). Spontaneous misalignment: the
Anthropic alignment blog post of 2026-12-09, "Pretraining Data Can Play a Large Role in
Misalignment". The default behavior and the tilt come from the Homogenization paper (Rios-Sialer),
see `Homogenization/` and `Bridges/HomogenizationGeneration.lean`,
`Bridges/HomogenizationTilt.lean`.

Setting. `PrefixFiltration Ω S` gives each finished text its prefix of length `t`. `condExp P f t y`
is the `P`-weighted mean of `f` over the texts that share `y`'s prefix of length `t`. Standing
hypotheses, named in each theorem: `P` is a probability vector with full support, every text has
the same prefix at time `0`, and the prefix of length `N` fixes `b`. No Mathlib measure theory is
used. Mathlib has no finite-tree martingale API and no Pinsker inequality, so we prove both.

All rows are proved (no `sorry`, standard axioms only) unless marked open.

| Result | Lean | Status |
|---|---|---|
| Conditional expectation is the defining projection | `PrefixFiltration.condExp_mul`, `condExp_known` | proved |
| Default behavior along generation is a martingale (tower property for whole texts) | `PrefixFiltration.isMartingale_condExp` | proved |
| Increments are orthogonal: `∑_{t<n} E[(M_{t+1}-M_t)²] = E[(M_n-M_0)²]` | `IsMartingale.sum_sq_increments` | proved |
| **Theorem 1.** Forking mass is `E[(b-p)²] = E[b²]-p²` | `forking_mass_eq` | proved |
| Forking mass `≤ p(1-p)` for `b ∈ [0,1]`, `= p(1-p)` for an indicator | `forking_mass_le`, `forking_mass_indicator` | proved |
| Expected number of forking steps (`|ΔM| ≥ δ`) is `≤ p(1-p)/δ²` | `expected_forkCount_le`, `IsMartingale.expected_forkCount_le_sum_sq` | proved |
| Example: two fair flips, `b` = both heads, forking mass `3/16` | `twoFlips_forking` | proved |
| **Theorem 2.** Maximal inequality for nonnegative martingales, weighted by `h` known at `t₀` | `maximal_inequality` | proved |
| Probability of ever reaching conditional probability `λ` is `≤ p/λ` | `ever_reaches_le` | proved |
| Companion: `λ P(M_{t₀} ≤ a, later M ≥ λ) ≤ a P(M_{t₀} ≤ a)` | `upcrossing_le` | proved |
| Example: the `p/λ` bound is attained (two flips, `λ = 1/2`) | `twoFlips_ever_reaches` | proved |
| **Theorem 3.** `|E_q[b]-E_p[b]| ≤ TV(q,p)` for `b ∈ [0,1]` | `abs_expect_sub_le_tv` | proved |
| Pinsker: `2 TV(q,p)² ≤ KL(q ‖ p)` for finite `p > 0` | `pinsker_finite` | proved (Mathlib has none) |
| `KL(q ‖ p) ≤ ε` gives `|E_q[b]-E_p[b]| ≤ √(ε/2)` | `abs_expect_sub_le_sqrt`, `behaviorShift_le_sqrt_budget` | proved |
| RLHF optimum: `KL(π* ‖ π_ref) ≤ (hi-lo)/β` | `rlhf_klDiv_le` | proved |
| RLHF optimum: behavior shift `≤ √((hi-lo)/(2β))` | `rlhf_behaviorShift_le` | proved |
| Example: a two-response RLHF optimum with a nonzero shift | `rlhf_shift_nondegenerate`, `pinsker_hypotheses_nondegenerate` | proved |
| **Theorem 4.** `V(q) = 1 - q(argmax r)` is non-increasing under iterated tilting | `lyapunov_tilt_le`, `lyapunov_xeno_antitone` | proved, for `t ≥ 0` |
| Geometric decay: `V(q_n)(1-V(q₀)) ≤ exp(-n t Δ) V(q₀)` for reward gap `Δ` | `lyapunov_xeno_le`, `offMass_xeno_mul_le` | proved, needs `q₀(argmax) > 0` |
| Behaviors that vanish on the argmax set vanish: mean `≤ V(q_n)` | `expect_xeno_vanishes` | proved |
| Behaviors constant `c` on the argmax set survive: `|mean - c| ≤ V(q_n)` | `abs_expect_xeno_sub_const_le` | proved |
| Inside the argmax set the iteration only rescales: the conditional law is frozen | `xeno_argmax_conditional` | proved |
| Example: `(1,1,0)` rewards, `V` falls strictly from `1/3` | `xeno_example` | proved |
| **Theorem 5.** If `TV(τ_* q, p) ≤ ε` then `|E_q[b∘τ]-E_p[b]| ≤ ε` for `b ∈ [0,1]` | `alteration_bound` | proved |
| Reachable behavior values of two `ε`-abstracted intervention families agree up to `ε` | `ApproxAbstracts`, `reachable_close` | proved |
| Example: the bound is attained | `alteration_nondegenerate` | proved |

## Retraining on its own samples (`Retraining.lean`, `RetrainingFixation.lean`)

A model is a probability vector `p` on `n` names. One round draws `m` names i.i.d. from `p` and
refits to their empirical frequencies `p̂` (the sampled channel `sampleWeight`, `sampledMessage` of
Homogenization B.9.4). `retrainExpect m k f p` is `E[f(p_k) | p₀ = p]`, the `k`-fold iterate of the
one-round operator `retrainStep`. `GS = giniSimpson = 1 - ∑ pᵢ²`.

| Result | Lean | Status |
|---|---|---|
| One round: `E[p̂ᵢ] = pᵢ`, `E[(p̂ᵢ - pᵢ)²] = pᵢ(1 - pᵢ)/m`, `E[p̂ᵢ²] = pᵢ²(1 - 1/m) + pᵢ/m` | `retrain_mean`, `retrain_variance`, `retrain_second_moment` | proved (`∑ p = 1`, `m > 0`) |
| One round: `E[GS(p̂)] = (1 - 1/m) GS(p)` | `retrain_giniSimpson` | proved |
| `k` rounds: `E[GS(p_k)] = (1 - 1/m)^k GS(p₀)`; `E[GS(p_k)] → 0` | `retrain_giniSimpson_iterate`, `tendsto_retrain_giniSimpson` | proved |
| Shares are a martingale: `E[p_{k+1,i} \| p_k] = p_{k,i}`, `E[p_{k,i}] = p_{0,i}` | `retrainStep_share`, `retrain_share_iterate` | proved |
| Link to Homogenization: `n E[∂²]` under the one-hot name axes decays as `(1 - 1/m)^k` | `nameAxes`, `scaledMeanSqDeviance_eq`, `retrain_meanSqDeviance_iterate` | proved (`n > 0`, `p` a probability vector) |
| Link, binary axis (B.3.1): expected `E[∂] = 2μ(1 - μ)` decays to `(1 - 1/m)^k 2μ₀(1 - μ₀)` | `firstNameAxis`, `binaryExpectedDeviance_eq`, `retrain_expectedDeviance_iterate` | proved |
| A point mass is absorbing | `retrainStep_pointMass`, `retrainExpect_pointMass` | proved |
| Gap: a non-fixed empirical vector of `m` draws has `GS ≥ 2(m - 1)/m²` | `gap_notFixed_le` | proved (stated as `2(m-1)·notFixed ≤ m²·GS`) |
| `P(p_{k+1} not a point mass) ≤ (m/2)(1 - 1/m)^k GS(p₀)` | `retrain_notFixed_le` | proved (`m ≥ 2`); attained at `m = 2`, `k = 0`, fair pair (`retrain_notFixed_fairPair`) |
| `P(p_k not fixed)` is non-increasing and tends to `0` | `retrain_notFixed_antitone`, `tendsto_retrain_notFixed` | proved, finite horizon only (no path-space measure) |
| `\|P(p_{k+1} fixed on i) - p_{0,i}\| ≤ (m/2)(1 - 1/m)^k GS(p₀)`; fixation probability `→ p_{0,i}` | `abs_retrain_fixedAt_sub_le`, `abs_retrain_fixedAt_sub_le_notFixed`, `tendsto_retrain_fixedAt` | proved (`m ≥ 2`) |
| Counterexample: exponent `k` at round `k` (`≤ (m/2)(1-1/m)^k GS` for `P(p_k not fixed)`) fails at `m = 2`, `k = 1`, fair pair (`1/2 > 1/4`) | `retrain_notFixed_exceeds_round_exponent` | counterexample to the stronger form |
| Sanity: `m = 2`, fair pair, `E[GS(p₁)] = 1/4`; hypotheses non-degenerate | `retrain_fairPair`, `retrain_hypotheses`, `retrainFixation_hypotheses` | sanity check |

## Instances and bridges

| Item | Lean | Status |
|---|---|---|
| Axis of a Homogenization behavior characterization; default behavior shift `≤ √(KL/2)` | `axisBehavior`, `defaultBehavior_shift_le` | proved (`Bridges/BehaviorDynamics.lean`) |
| Reward rescaled to `[0,1]`; RLHF shift of the rescaled mean reward | `rescaledReward`, `rlhf_rescaledReward_shift_le` | proved |
| Membership indicator of a `LearningInTheLimit` language; probability shift and forking mass | `membershipBehavior`, `membership_probability_shift_le`, `membership_forking_mass` | proved |
| `V` is a `DiscreteLyapunov` function of the tilt map on the simplex with the `ℓ¹` metric, at the point mass on a unique maximizer | `xeno_discreteLyapunov`, `tiltMap_pointMass`, `dist_pointMass` | proved (`Bridges/BehaviorDynamicsLyapunov.lean`) |
| The point mass is `ε`-`δ` stable in the metric balls of the simplex | `xeno_epsilon_delta_stable` | proved, via the ball lemmas of `FunctorialDynamicsLyapunov` (not the sublevel filter) |
| Kalai et al. "Is-It-Valid" indicator is a `membershipBehavior` of the valid pairs | `iivScore_eq_membershipBehavior` | proved (`Bridges/HomogenizationHallucination.lean`) |
| Homogenization's pull (Appendix B.7) is `condExp` per axis; deviance, entropy and convention budgets (B.9.2, B.9.7) | `pullProcess_isMartingale`, `deviance_budget`, `entropy_budget`, `convention_budget`, `lottery_eq_initial_share` | proved (`Homogenization/PopulationsBudgets.lean`) |
| Theorem 2 given a prefix, applied to the pull: a minority axis with share `p` ever becomes dominant with probability `≤ n p` (`2p` for two axes) | `Bridges.condExp_reaches_le`, `Bridges.dominant_takeover_le` | proved (`Bridges/HomogenizationTakeover.lean`) |

## Open

* `TextDefaultIsCondExp` (`Bridges/BehaviorDynamics.lean`): the Homogenization `textDefault` at
  an unfinished text equals `condExp` on the root's terminating states, with the prefix filtration
  `textFiltration`. The one-step form is `textDefault_tower`. Stated, not proved.
* Theorem 4 for a non-unique argmax set: the equilibrium is then a set, and the pointwise
  `DiscreteLyapunov` of `CategoricalLyapunov/Discrete.lean` does not apply. Not stated.
* Theorem 4 under the whole-simplex reading: only a tilt with `t ≥ 0` is covered.
* Link of Theorem 5 to `CausalAbstraction/Approximate.lean`: Geiger et al. grade an abstraction by
  a similarity score (Definition 41), not by total variation. This is an analogy, not a theorem.
* Next step, functorial dynamics: stability of the point mass is stated for metric balls. The
  full equality of Wang's metric neighbourhood filter with the sublevel filter is not proved
  upstream. The prefix filtration as a functor from the prefix poset is not stated.
* The categorical Lyapunov notion has landed. It is used for the unique-maximizer case above.
