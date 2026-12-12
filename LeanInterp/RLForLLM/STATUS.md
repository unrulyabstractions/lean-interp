# Status: reinforcement learning for language models

This folder is not tied to one paper. It formalizes standard results of RL for LLMs (the
Gibbs variational principle behind RLHF, DPO, policy-gradient estimators and GRPO) on finite
response sets. It reuses `Common.Information` (`klDiv`, `IsProbabilityVector`) and, for the
MDP results, `Common.MDP`. The bridge to Bradley and Vigneaux's language model is
`Bridges/LLMPolicy*.lean` (rows in `Bridges/STATUS.md`).

No `sorry`, no new axiom. Sources: Rafailov et al., *Direct Preference Optimization* (2023) for
DPO; Williams (1992) for the score-function identity; Shao et al., *DeepSeekMath* (2024) for
GRPO. The statements are ours; no code was ported.

| Result | Lean name | Status |
|---|---|---|
| Gibbs variational principle: `J(π) = β ln Z - β KL(π ‖ π*)` | `RLForLLM.klRegularizedObjective_eq` | proved |
| Maximum is `β ln Z`, attained by `π*` | `klRegularizedObjective_le`, `klRegularizedObjective_gibbsPolicy` | proved |
| `π*` is the unique maximizer | `klRegularizedObjective_eq_max_iff`, `gibbs_variational_principle` | proved |
| Sanity: two-response example, `π* ≠ π_ref` | `gibbs_sanity` | proved |
| DPO reparameterization `r = β ln(π*/π_ref) + β ln Z` | `reward_eq_implicitReward` | proved |
| `Z` cancels under Bradley-Terry | `bradleyTerry_gibbs` | proved |
| Cross-entropy of a sigmoid is minimized at its logit | `logisticCrossEntropy_ge`, `logisticCrossEntropy_eq_iff` | proved |
| `π*` minimizes the DPO loss | `dpoLoss_gibbsPolicy_le` | proved |
| `π*` is the only minimizer (full-support pairs, positive policies) | `dpoLoss_eq_min_iff` | proved |
| Sanity: DPO loss strictly lower at `π*` | `dpo_sanity` | proved |
| Score-function identity for a one-parameter family | `hasDerivAt_expectedReward` | proved |
| `E[score] = 0` and constant baselines are unbiased | `expectation_score_eq_zero`, `expectation_baseline_score`, `hasDerivAt_expectedReward_baseline` | proved |
| Softmax policy gradient `π(k) (r(k) - J)` | `hasDerivAt_softmaxReturn_coord`, `softmaxGradient_coord` | proved |
| Sanity: three-response softmax with gradient `19/9` | `softmax_sanity` | proved |
| Expectation over `G` independent samples; coordinate and pair rules | `groupExpectation_coord`, `groupExpectation_pair` | proved |
| Constant baseline: unbiased group estimator | `constantBaseline_unbiased` | proved |
| Leave-one-out baseline: unbiased (`G ≥ 2`) | `loo_unbiased` | proved |
| GRPO group-mean advantage `= (G-1)/G ·` LOO advantage | `meanAdvantage_eq_scaled_loo` | proved |
| GRPO group-mean estimator has expectation exactly `(G-1)/G · g` | `groupMean_expectation`, `groupMean_unbiased_iff` | proved |
| Sanity: group-mean estimate strictly biased, LOO exact | `grpo_sanity` | proved |
| Dividing by the group std biases the gradient, not by a rescaling (`G = 2`, 3 responses) | `stdGrpo_expectation`, `stdGrpo_not_proportional` | proved by counterexample |
| Same example: LOO estimate equals the true gradient | `loo_example`, `example_gradient` | proved |
| Performance-difference lemma `J(π') - J(π) = ∑ ρ^{π'} A^π` (Kakade and Langford 2002) | `FiniteMDP.performance_difference`, `FiniteMDP.value_sub_value_eq_discountedSum` | proved |
| Sanity: two-state chain, switching beats staying by `2/3` | `FiniteMDP.performance_difference_sanity` | proved |
| TRPO/PPO surrogate `L_π(π')`, and its PPO (importance ratio) form | `FiniteMDP.surrogate`, `FiniteMDP.surrogate_eq_ratio_form` | proved (ratio form needs `π > 0`) |
| Exact gap: `J(π') - L_π(π') = ∑ (ρ^{π'} - ρ^π) δ` | `FiniteMDP.value_sub_surrogate` | proved |
| Visit counts of `ℓ¹`-close policies are `α γ / (1-γ)²` close | `FiniteMDP.l1_visitCount_sub_le`, `l1_pow_sub_le` | proved |
| TRPO bound `|J(π') - L_π(π')| ≤ γ ε α² / (1-γ)²` (Schulman et al. 2015, Thm 1; `α = 2 TV`) | `FiniteMDP.trust_region_bound` | proved |
| Sanity: two-state chain, hypotheses hold with `ε = 1`, `α = 2`, returns differ | `FiniteMDP.trust_region_sanity` | proved |

The std result is for groups of size `G = 2` only. For `G = 2` the normalized advantage is the
sign of the reward difference, so the estimator follows reward ranks. We did not prove the
statement for larger `G`; the counterexample shows the claim "std normalization is unbiased up to
scale" is false in general.

Hypotheses added beyond the textbook statements: the reference model has full support
(`ref y > 0`) because `klDiv` takes logarithms of it; the DPO loss is defined only for policies
with `π > 0`.

## Shared code and bridges

`Bridges/KLChainRLForLLM.lean` applies the Gibbs principle to responses written token by token.
The KL penalty splits over tokens (`klRegularizedObjective_seqLaw`), the Gibbs law over whole
responses is built by next-token kernels given by soft values (`seqLaw_gibbsKernel`,
`gibbsKernel_eq_softValue`, `exp_softValue_bellman`), and no next-token policy beats them
(`gibbsKernel_optimal`). See `Bridges/STATUS.md`.
