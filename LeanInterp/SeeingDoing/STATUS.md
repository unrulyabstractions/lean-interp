# Status: seeing and doing in self-conditioning models

This folder asks whether a language model that conditions on its own output performs Pearl's do
intervention. It does not. An autoregressive model conditions on its own tokens, and conditioning
is seeing. The files prove when seeing and doing agree, what goes wrong when a model sees its own
actions, and what each does to the modes of the model. The root module
`LeanInterp/SeeingDoing.lean` is imported from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`. Everything is finite and
exact. As in `BehaviorDynamics.Retraining`, a random loop is encoded by its expectation operator,
not by a measure on paths.

## Summary

**Seeing and doing.** A hidden latent `θ` (author, persona, mode) writes text `x` and then an
outcome `y`. Seeing `x` gives `∑_θ p(θ | x) p(y | x, θ)`. Doing `x` gives `∑_θ p(θ) p(y | x, θ)`.
They agree when `x` says nothing about `θ`. That condition is sufficient and not necessary: they
also agree when the outcome ignores `θ`, however informative `x` is. In Ortega's prize model they
differ, `1` against `1/2`. Doing is exactly the library's hard intervention in a causal model with
noise.

**Delusion.** A model that conditions on its own random action as if an expert chose it moves its
belief over `θ`. In the process that actually runs, its action is independent of `θ`, so the right
conditional is doing.

**Seeing commits, doing redraws.** Over finitely many modes, the token law under seeing is "draw
one mode from the prior, then write every token from it". Under doing it redraws the mode at every
token. Under seeing the belief is a martingale, so each mode keeps its prior weight in
expectation. With distinguishable modes the belief locks onto mode `θ` with probability tending to
`p(θ)`, at a geometric rate. This is the same law as the retraining lottery. Sampling at
temperature below 1 breaks the martingale and lowers the faint mode's share.

**The urn does not lock in.** A linear Pólya urn keeps every token's probability at its prior in
expectation, and its spread never collapses. So lock-in holds for the belief over modes, not for
token frequencies.

**Environment text (interlocutor stream).** Seeing environment text is the library tilt at
strength `1` by the log-likelihood. It wakes faint modes and cannot raise a mode of prior weight
zero. This rests on one modeling assumption: the interlocutor stream and the model's own tokens
share one latent mode. The model reads the environment's text as if one of its own modes wrote it.
Under that assumption, the model's own tokens move the same belief that the interlocutor stream
moves, as in Ortega et al.'s self-delusion (2021).

## Items

Tags: **Known** means a published result; **Ours** means our synthesis or our exact finite form.

### One step: seeing against doing (`Basic.lean`, `Backdoor.lean`)

| Statement | Lean | Tag | Status |
|---|---|---|---|
| Bayes' rule on a finite set; support; uninformative and rescaled likelihoods | `bayes`, `bayes_nonneg`, `sum_bayes`, `bayes_eq_zero_of_eq_zero`, `bayes_const`, `bayes_const_mul` | Known | proved |
| The confounded generator, seeing, doing, and probability-vector validity (`M.evidence x ≠ 0` required for `seeing`; `0/0 = 0` gives the zero vector on zero-evidence `x`) | `Confounded`, `Confounded.posterior`, `Confounded.seeing`, `Confounded.doing`, `Confounded.IsKernel`, `Confounded.doing_isProbabilityVector`, `Confounded.seeing_isProbabilityVector` | Known (Ortega et al. 2021, Eq. 4) | definition, proved |
| Seeing is the joint divided by the evidence | `Confounded.seeing_eq_joint_div` | Known | proved |
| Exact condition: seeing equals doing iff the weighted posterior shift is zero | `Confounded.seeing_eq_doing_iff`, `Confounded.seeing_sub_doing` | Ours (finite form) | proved |
| Posterior equal to prior gives seeing equal to doing | `Confounded.seeing_eq_doing_of_posterior_eq_prior` | Known | proved |
| `x` independent of `θ` gives seeing equal to doing | `Confounded.posterior_eq_prior_of_act_const`, `Confounded.seeing_eq_doing_of_act_const` | Known | proved |
| An outcome that ignores `θ` gives seeing equal to doing | `Confounded.seeing_eq_doing_of_out_const` | Known | proved |
| Counterexample to "iff": informative `x`, yet seeing equals doing | `Confounded.coincide_without_independence` | Ours | proved |
| Prize model: seeing `1`, doing `1/2` | `Confounded.prize`, `prize_isKernel`, `prize_seeing`, `prize_doing`, `prize_seeing_ne_doing` | Known (Ortega et al. 2021, Sec. 2) | proved |
| Three-variable causal model with noise; unique solution | `Var`, `Val`, `NoiseModel`, `NoiseModel.model`, `NoiseModel.mem_solutions_iff` | Known (Pearl 2009) | proved |
| The hard intervention `x := x₀` has a unique solution | `NoiseModel.mem_solutions_hard_iff` (via `CausalAbstraction.mem_solutions_hard`) | Known (Pearl 2009) | proved |
| The outcome law under the hard intervention is doing | `NoiseModel.doLaw_eq_doing` | Known (backdoor formula; Pearl 2009) | proved |
| The observational joint is the generator's joint; seeing is its conditional | `NoiseModel.jointLaw_eq_joint`, `NoiseModel.seeing_eq_jointLaw_div` | Known | proved |
| Prize model as a causal model: hard intervention `1/2`, observation `1` | `prizeNoise`, `prizeNoise_doLaw`, `prizeNoise_seeing` | Known (Ortega et al. 2021; Pearl 2009) | proved |

### Delusion (`Delusion.lean`)

| Statement | Lean | Tag | Status |
|---|---|---|---|
| Doing leaves the belief at the prior | `Confounded.doBelief`, `Confounded.doBelief_eq_prior` | Known (Ortega et al. 2021) | proved |
| After an action and its effect, doing keeps only the outcome likelihood | `Confounded.seeAfter`, `Confounded.doAfter`, `Confounded.doBelief_after_eq` | Known (Ortega et al. 2021, Eq. 2) | proved |
| In the self-generated process the posterior is the prior and seeing is doing | `Confounded.selfGenerated`, `Confounded.selfGenerated_posterior`, `Confounded.selfGenerated_seeing` | Ours (finite form) | proved |
| The delusion in the prize model | `prize_marginalAction`, `prize_delusion` | Known (Ortega et al. 2021) | proved |

### Environment text (interlocutor stream) as a tilt (`Tilt.lean`)

| Statement | Lean | Tag | Status |
|---|---|---|---|
| Bayes' rule is the tilt at strength `1` by the log-likelihood | `bayes_eq_tilt`, `Confounded.posterior_eq_tilt` | Ours (identity with `Bridges.tilt`) | proved |
| A latent of prior zero keeps posterior zero, through the tilt | `Confounded.posterior_eq_zero_of_prior_eq_zero` | Known | proved |
| Two interlocutor-stream tokens raise the faint mode from `1/10` to `16/25` | `surroundLik`, `surround_wakes_faint_mode` | Ours (research check) | proved |

### Self-conditioning over modes (`SelfChain.lean`, `ModeChain.lean`)

| Statement | Lean | Tag | Status |
|---|---|---|---|
| Self-conditioning chains; expectation operator; sequence probability | `SelfChain`, `SelfChain.step`, `SelfChain.expect`, `SelfChain.seqProb`, `SelfChain.IsValid` | Ours (machinery) | definition |
| Linearity, monotonicity, constants, martingales, geometric contraction, frozen loops | `SelfChain.expect_add`, `expect_const_mul`, `expect_sub`, `step_sum`, `IsValid.expect_mono`, `IsValid.expect_congr`, `IsValid.expect_const`, `IsValid.expect_eq_of_martingale`, `IsValid.expect_le_of_contract`, `expect_of_update_eq_self` | Known | proved |
| Seeing and doing loops over modes | `mixturePred`, `modeChain`, `doModeChain`, `modeChain_isValid` | Known (Ortega et al. 2021) | definition |
| The belief is a martingale under seeing | `modeChain_step_share` | Known | proved |
| Each mode keeps its prior weight in expectation at every step | `modeChain_expect_share` | Known | proved |
| Seeing commits: token law is `∑_θ p(θ) ∏ q(θ, yᵢ)` | `modeChain_seqProb` | Known (de Finetti 1937; finite form) | proved |
| Doing redraws: token law is `∏ ∑_θ p(θ) q(θ, yᵢ)` | `doModeChain_seqProb` | Ours (finite form) | proved |
| Doing keeps the belief at the prior surely | `doModeChain_expect` | Known | proved |
| The two token laws differ (`29/50` against `1369/2500`) | `twoModes`, `faintPrior`, `twoModes_isLaw`, `faintPrior_isLaw`, `seeing_commits_doing_redraws` | Ours | proved |

### Lock-in and the lottery (`LockIn.lean`, `Lottery.lean`)

| Statement | Lean | Tag | Status |
|---|---|---|---|
| Bhattacharyya coefficient, affinity, locked indicator | `bhattacharyya`, `bhattacharyya_comm`, `affinity`, `lockedAt` | Known (Bhattacharyya 1943) | definition |
| One token multiplies `√(w(a) w(b))` by exactly `BC(a, b)` in expectation | `mixturePred_mul_sqrt_bayes`, `modeChain_step_sqrt` | Ours (exact identity) | proved |
| The affinity decays as `ρ^t` | `modeChain_step_affinity_le`, `modeChain_expect_affinity_le` | Ours | proved |
| A mode's weight is within `A(w) / (ε (1 - ε))` of its locked indicator | `abs_share_sub_lockedAt_le`, `le_affinity_of_unlocked`, `mul_share_le_sqrt` | Ours | proved |
| `|P(locked on θ at t) - p(θ)| ≤ ρ^t A(p) / (ε (1 - ε))` | `abs_lockedAt_sub_le` | Ours (finite bound) | proved |
| Lock-in probability tends to the prior weight | `tendsto_lockedAt` | Known (posterior consistency; Doob 1949) | proved |
| Sanity: `BC = 4/5`; the faint mode wins one run in ten | `bhattacharyya_twoModes`, `twoModes_lockIn` | Ours (research check) | proved |
| Same law as the retraining lottery | `lockIn_same_law_as_retrain` (with `tendsto_retrain_fixedAt`, `retrain_share_iterate`) | Ours (side by side) | proved |
| Temperature `1/2` lowers the faint weight from `1/10` to `89/1538` after one token | `sharpenedChain`, `faint_weight_one_step`, `sharpened_faint_weight`, `sharpened_breaks_martingale` | Ours | proved |

### The Pólya urn (`PolyaUrn.lean`)

| Statement | Lean | Tag | Status |
|---|---|---|---|
| The urn as a self-conditioning chain; the intervened urn | `urnWeight`, `urnTotal`, `urnPred`, `urnAdd`, `urnChain`, `doUrnChain`, `urnChain_isValid` | Known (Eggenberger and Pólya 1923) | definition |
| The predictive is a martingale; it keeps the prior weight at every step | `urn_step_pred`, `urn_expect_pred` | Known | proved |
| The spread martingale `a(S - a) / (S (S + 1))` | `urnSpread`, `urn_step_spread` | Known (finite form ours) | proved |
| The expected spread never falls below its start | `urnSpread_le`, `urn_expect_spread_ge` | Ours (finite bound) | proved |
| The urn stays away from the vertices with probability at least `4 (c - ε)` | `urnFar`, `spread_le_far`, `urn_far_from_vertex_ge` | Ours (finite bound) | proved |
| The intervened urn keeps the predictive at the prior surely | `doUrn_expect` | Known | proved |
| Sanity: the uniform urn stays in `(1/10, 9/10)` with probability at least `4/15`; mean `1/2` | `uniformUrn_far_ge`, `uniformUrn_expect_pred` | Ours | proved |
| The uniform urn's count is uniform on `{0, …, t}` | `UniformUrnCountIsUniform` (checked at `t = 1` by `uniformUrnCount_one`) | Known | **open** |

## Open and not formalized

* `UniformUrnCountIsUniform`: the exact law of the uniform urn. Known; we prove only the
  no-lock-in bound.
* The Dirichlet limit of the urn needs a measure on infinite paths, which the library does not
  build.
* The split of the latent into facts fixed outside the model and choices the model makes, and the
  claim that doing should apply only to the first, is interpretation. No Lean statement captures it.
* Self-reinforcement stronger than Bayes (superlinear urns) and martingale violations of real
  models are not formalized. The temperature counterexample is the one non-Bayesian loop here.
* The split of pooled diversity into within and between trajectories, through
  `meanSqDeviance_bind_eq`, is not formalized for these loops.

## Shared code and bridges

* `CausalAbstraction`: `Backdoor.lean` builds its models with `CausalModel`, intervenes with
  `hard` and `PartialSetting.single`, and solves through `mem_solutions_hard`.
* `Bridges.HomogenizationTilt`: `Tilt.lean` identifies Bayes' rule with `Bridges.tilt` and uses
  `tilt_eq`, `tiltNorm` and `tilt_eq_zero_of_eq_zero`.
* `BehaviorDynamics.Retraining` and `RetrainingFixation`: `Lottery.lean` sets the lock-in lottery
  beside `tendsto_retrain_fixedAt` and `retrain_share_iterate`. `SelfChain` follows the encoding of
  `retrainExpect`.
* Patching as a hard intervention and steering as a shift are already in the library
  (`WhichCircuit` bridges, `steer`, `steer_mul_self_ne`, `solve_interchange_of_inputInvariant`,
  `knob_steer_changes_output`, `steer_last_odds`). This folder does not restate them.
