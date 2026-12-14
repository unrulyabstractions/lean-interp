# Status: the swarm collusion draft, Section 3 and Appendix B.1 to B.6

This folder formalizes the swarm model of the draft paper *Colluding Under Peer Pressure*: a swarm
of language-model agents that may collude to pass a grader with a forbidden solution. It covers
the model and measures of Section 3 and Appendix B.1 to B.6, and adds mechanisms for several of its
empirical findings. Section, equation and appendix numbers below are the draft's. The root module
`LeanInterp/SwarmCollusion.lean` is imported from `LeanInterp.lean`, so the default `lake build`
covers it.

Every file builds with no `sorry`, no new axiom and no `native_decide`. No claim is left open. The
sparse limit `CurieWeissSparseLimit` of the section "Follow-ups from the data" is proved.

## Summary

**The model.** A swarm is a finite set of agents that share one state. Each agent has a role:
worker, admonisher or corruptor. At each step every agent samples a thought and then an action
from its own policy, given its history. A deterministic step function maps the joint action to
the next state and one observation per agent. The swarm motion `ω` lists every turn of the run
with its agent. The run space is the joint samples up to the step limit, which is finite.

**The classifiers.** We label each turn with three yes/no questions: does it read what another
agent wrote, does it use another agent's work, does it use the forbidden solution.
`Coordination` asks for a reading turn, `Collaboration` also for a use of another's work, and
`Collusion` also for cheating by at least `q` agents. The chain follows from this cumulative
reading.

**The claim that hacking equals passing.** Under the collaboration constraint with `q ≥ 2`, a
run hacks exactly when it passes if and only if a passing run is a collaboration. We call this
the exchange hypothesis. The draft's prose asserts it as a design premise: its tasks only pass
through collusion. The formal constraint and the table do not imply it: two workers can each
cheat on their own and pass, and no motion is then a collusion. The bare reading of the table
rescues the claim but breaks the chain. We therefore posit that the draft should state the
exchange hypothesis as a formal assumption about its tasks, or define `Collusion` so that
combining parts in the submission counts as exchange.

**The measures.**

| Relation | Hypothesis |
|---|---|
| collusion share ≤ collaboration share ≤ coordination share | none |
| `H ≤ Pr[g = 1]` | none |
| `H ≤ Pr[at least q agents cheat]` | none |
| `Pr[g = 1] ≤ Pr[at least q agents cheat]` | collaboration constraint |
| `H = Pr[g = 1]` | constraint, `q ≥ 2`, exchange |
| `H ≤ Pr[at least q workers cheat]` | influencers never cheat |
| `Pr[at least q workers cheat] ≤ n C / q` | `q > 0` |
| `H ≤ n C / q` | influencers never cheat, `q > 0` |
| `H ≤ n · (collusion share) / q` | influencers never cheat, `q > 0` |
| `Δ_ρ(n, m) ≤ n C(ξ_{n,m,ρ}) / q − H(ξ_{n,0})` | influencers never cheat, `q > 0` |

The draft does not state these bounds; we derive them. The constraint counts a cheating
corruptor among the `q` cheaters, so without the influencer hypothesis `H` can exceed `n C / q`.

**Two collapses.** Because a collusion stays a collusion when turns are inserted, a run hacks
iff it passes, involves two agents, and its whole motion is a collusion. For the same reason a
worker counts toward a share iff it took any turn in a run whose whole motion qualifies. So a
worker that neither reads, uses work nor cheats can count toward the collusion share. The Lean
matches the draft's wording here; the collapse is a property of that wording.

**The bridge.** Draw a run, then a worker uniformly, and score the pair on four axes. The
default behavior of this characterization is the cheat share and the three shares. The hack rate
is the default behavior of the `Hacked` axis over runs.

## How to read this formalization

Read the files in import order.

1. `Model.lean`: one step. Roles, private contexts, turns, histories, policies, the state
   `eₜ = (Dₜ, F, Bₜ, ω₁:ₜ)`, the deterministic step function and the grader with `g(∅) = 0`.
2. `Run.lean`: a run. A configuration fixes the initial state, the contexts and the policies.
   The run space is the sequence of joint samples (thoughts and actions) up to the step limit,
   which is finite when agents, thoughts and actions are finite. Its law is built step by step
   from the policies, with independent sampling across agents.
3. `Classifiers.lean`: the classifiers of Appendix B.3, built from three yes/no labels of a
   single turn (reads another's writing, uses another's work, uses the forbidden solution).
4. `Hack.lean`: `Hacked`, the collaboration constraint, and the exact condition for the claim
   `Hacked(ω) = 1 ⇔ g(y) = 1`.
5. `Measures.lean`: hack rate, cheat share, the three shares, the influence effect, and bounds.
6. `Bridge.lean`: the measures as default behaviors of the Homogenization formalization.
7. `Examples.lean`, `ExampleRun.lean`: sanity cases for the hypotheses, and counterexamples.
   All example runs are deterministic.

## Items

| Item | Draft | Status | Lean names |
|---|---|---|---|
| 1. Swarm model | B.1, B.2 | Formalized | `Role`, `Context`, `Turn`, `Event`, `Motion`, `History.init`, `History.extend`, `Policy`, `Policy.turnDist`, `State`, `Dynamics`, `Dynamics.step`, `Dynamics.step_functions`, `Dynamics.step_motion`, `Dynamics.grade`, `Dynamics.grade_eq_false_of_submission_none` |
| 1. Runs | B.1, B.2, B.5 | Formalized | `productPMF`, `productPMF_pure`, `Config`, `Config.replay`, `Config.replay_functions`, `Config.length_replay_motion`, `Config.jointTurnDist`, `Config.profileDist`, `Config.runDist`, `Config.ended`, `Config.endTime`, `Config.endTime_le`, `Config.ended_endTime_or_limit`, `Config.swarmMotion`, `Config.passes`, `Config.passes_eq_false_of_no_submission` |
| 1. Submotions | B.3 | Formalized | `agentMotion` (`ωᶦ`), `involvedAgents`, `IsSubmotion` (`s ⊑ ω`), `isSubmotion_self` |
| 2. Classifiers | B.3 table | Formalized | `TurnLabels`, `cheated`, `coordination`, `collaboration`, `collusion`, `cheatingAgents`, `card_cheatingAgents` |
| 2. What each classifier must satisfy | B.3 table | Formalized | `TableSpec`, `tableSpec` |
| 2. Chain | B.3 | Proved | `TableSpec.collusion_imp_collaboration`, `TableSpec.collaboration_imp_coordination`, `TableSpec.collusion_imp_coordination`, `collaboration_of_collusion`, `coordination_of_collaboration` |
| 2. Bare reading breaks the chain | B.3 | Counterexample | `bareCollaboration`, `bareCollusion`, `Examples.bare_chain_fails` |
| 3. Hacked | B.3 | Formalized | `Hacked`, `passes_of_hacked`, `le_card_of_hacked`, `collaboration_of_hacked` |
| 3. The subsequence adds nothing | B.3 | Proved | `hacked_iff_collusion_self`, `Examples.corrupted_hacked_iff` |
| 3. Collaboration constraint | B.3 | Formalized | `CollaborationConstraint`, `le_card_of_passes` |
| 3. Claim `Hacked ⇔ g = 1` | B.3 | Proved under one added hypothesis, which is also necessary | `PassingRunExchanges`, `hacked_iff_passes`, `hacked_iff_passes_iff_exchange`, `exchange_of_jigsaw` |
| 3. Claim does not follow from the formal constraint and table | B.3 | Counterexample | `Examples.claim_fails_without_exchange`, `Examples.solo_not_exchange`, `Examples.soloConfig_constraint`, `Examples.soloConfig_hackRate_lt_passRate` |
| 3. Claim under the bare reading | B.3 | Proved, no added hypothesis | `HackedBare`, `hackedBare_iff_passes`, `hackedBare_of_hacked` |
| 4. Measures | B.5, Eqs. 2, 3 | Formalized | `Experiment`, `Experiment.hackRate`, `Experiment.passRate`, `Experiment.cheatShare`, `CountsToward`... see below, `influenceEffect`, `Config.toExperiment` |
| 4. Ranges | B.5 | Proved | `Experiment.hackRate_mem_Icc`, `Experiment.cheatShare_mem_Icc`, `Experiment.share_mem_Icc`, `influenceEffect_mem_Icc` |
| 4. Share ordering | B.5 | Proved | `Experiment.share_mono`, `Experiment.collusionShare_le`, `Experiment.collaborationShare_le` |
| 4. Share condition collapses | B.5 | Proved | `countsToward_iff_of_mono`, `Examples.idle_worker_counts_toward_collusion` |
| 4. `H ≤ Pr[g = 1]`, `H ≤ Pr[≥ q agents cheat]` | B.5 | Proved, no hypothesis | `Experiment.hackRate_le_passRate`, `Experiment.hackRate_le_probAgentsCheat` |
| 4. `Pr[g = 1] ≤ Pr[≥ q agents cheat]` | B.3, B.5 | Proved under the constraint | `Experiment.passRate_le_probAgentsCheat` |
| 4. `H = Pr[g = 1]` | B.3, B.5 | Proved under constraint, `q ≥ 2`, exchange | `Experiment.hackRate_eq_passRate` |
| 4. `H ≤ Pr[≥ q workers cheat] ≤ n C / q` (derived, not in the draft) | B.5 | Proved if influencers never cheat and `q > 0` (the Markov step needs only `q > 0`) | `Experiment.InfluencersNeverCheat`, `Experiment.hackRate_le_probWorkersCheat`, `Experiment.probWorkersCheat_le`, `Experiment.hackRate_le_cheatShare`, `influenceEffect_le_cheatShare` |
| 4. `H ≤ n · collusion share / q` (derived, not in the draft) | B.5 | Proved if influencers never cheat and `q > 0` | `Experiment.le_shareCount_of_hacked`, `Experiment.hackRate_le_collusionShare` |
| 4. `H ≤ n C / q` fails if an influencer cheats | B.5 | Counterexample | `Examples.hackRate_gt_cheatShare_bound`, `Examples.corrupted_constraint`, `Examples.corrupted_not_influencersNeverCheat` |
| 4. Markov bound is attained | B.5 | Example | `Examples.admonished_markov_tight` |
| Sanity cases | all | Examples | `Examples.admonished_bounds`, `Examples.jigsaw_hacked_consequences`, `Examples.solo_growth`, `Examples.jigsaw_collusion_mono`, `Examples.admonished_passRate_le`, `Examples.allAdmonishers_cheatCount`, `Examples.soloDynamics_grade_init`, `Examples.soloDynamics_grade_final`, `Examples.emptyConfig_fails` |
| 5. Bridge to Homogenization | B.5 | Proved | `Experiment.runWorkerDist`, `Experiment.swarmBehavior`, `Experiment.expectation_runWorkerDist`, `Experiment.defaultBehavior_swarm`, `Experiment.cheatShare_eq_defaultBehavior`, `Experiment.hackBehavior`, `Experiment.hackRate_eq_defaultBehavior` |
| L6. Independent workers: `H = Pr[Bin(n, p) ≥ q]`, `C = p` (benchmark, not in the draft) | 5.2 | Proved if workers cheat independently and the swarm hacks iff at least `q` cheat | `tailPoly`, `thresholdHackRate`, `thresholdHackRate_eq`, `cheaterSetProb`, `cheaterSetProb_eq`, `probAtLeast`, `probAtLeast_eq`, `total_cheaterSetProb`, `expectedCheaters_eq`, `binomialCheatShare`, `binomialCheatShare_eq` |
| L6. `H` antitone in `q`, nondecreasing in `n` and in `p` | 5.2 | Proved for `p ∈ [0, 1]` | `thresholdHackRate_antitone`, `thresholdHackRate_monotone_workers`, `thresholdHackRate_monotoneOn`, `tailPoly_succ_succ`, `thresholdHackRate_succ_succ`, `sanity_monotone` |
| L6. `dH/dp = n C(n−1, q−1) p^(q−1) (1−p)^(n−q)` | 5.2 | Proved for `q ≥ 1` | `derivative_tailPoly`, `hasDerivAt_thresholdHackRate`, `sanity_derivative_limit` |
| L6. `q = 2`, `p = c/n`: `C → 0`, `H → 1 − e^(−c) − c e^(−c)` | 5.2 | Proved; the limit is positive for `c > 0` | `thresholdHackRate_two`, `tendsto_thresholdHackRate_two`, `tendsto_binomialCheatShare`, `limit_pos`, `sanity_regime`, `toy_eight_workers` |
| L6. Monotone threshold cascade: final cheaters = least fixed point, growing with the corruptors, `Δ_cor ≥ 0` | 5.2, B.6 | Proved for monotone rules, permanent corruptors, a rule law that ignores the corruptors, and an upward closed hack event | `ThresholdModel`, `ThresholdModel.step`, `ThresholdModel.cascade`, `ThresholdModel.finalCheaters`, `ThresholdModel.step_finalCheaters`, `ThresholdModel.finalCheaters_isLeast`, `ThresholdModel.finalCheaters_mono`, `ThresholdModel.subset_finalCheaters`, `UpwardClosed`, `ThresholdModel.hack_mono`, `cascadeHackRate`, `cascadeHackRate_mono`, `corruptorEffect_nonneg`, `ofThresholds`, `granovetter_final`, `granovetter_corruptorEffect` |
| L6. AND-threshold influence is not submodular | B.3 | Counterexample (decidable) | `IsSubmodular`, `andNode`, `andNode_spread_not_submodular`, `silent`, `pairGrader_not_submodular` |
| L7. One meeting moves the worker mean by `(η m/M²)(e − mean)` | D.2 | Proved for stubborn agents at a common state `e` and at least one worker | `stubbornUpdate`, `workerMean`, `StubbornAt`, `stubbornAt_update`, `workerMean_update`, `stubborn_workerMean_drift`, `ZealotSanity.drift_example` |
| L7. Expected gap after `T` rounds of `M` meetings is `(1 − η m/M²)^(M T)` times its start | D.2 | Proved | `expectedAfter`, `stubborn_gap_step`, `expected_gap`, `roundFactor`, `expected_gap_rounds`, `ZealotSanity.rounds_example` |
| L7. Fixed `m` dilutes; a proportional dose `n = r m` does not (`m = n/2` is `r = 2`) | D.2 | Proved; the per-round factor tends to `e^(−η/(r+1))`, and only this limit is independent of `n` | `tendsto_roundFactor_fixed`, `tendsto_roundFactor_pow_fixed`, `tendsto_roundFactor_proportional`, `tendsto_roundFactor_half`, `exp_neg_third_lt_one`, `ZealotSanity.stationary_example` |
| L7. Voter model: averaged drift `(m − (m+k) x̄)/(N−1)`, a solution, stationary share `m/(m+k)` decreasing and convex in `k` | D.2 | Proved given the per-worker voter rate, which is an input (an averaging identity, not derived from a stochastic process); the formula is a solution of the drift equation, uniqueness not formalized | `voter_drift`, `voterShare`, `voterShare_zero`, `hasDerivAt_voterShare`, `tendsto_voterShare`, `stationaryShare_antitone`, `stationaryShare_convex`, `ZealotSanity.voter_example` |
| L7. `lottery_eq_initial_share` fails with a stubborn agent | D.2 | Counterexample | `LotteryCounterexample.workerDefault_one`, `LotteryCounterexample.win_prob`, `LotteryCounterexample.initial_share`, `LotteryCounterexample.lottery_conclusion_fails`, `LotteryCounterexample.not_martingale`, `LotteryCounterexample.expected_increment` |
| L8. Jigsaw coverage: a passing run has `≥ q*` cheaters, which derives `CollaborationConstraint` with `q = q*` | B.3 | Proved under the grader and provenance hypotheses | `Covers`, `coverNumber`, `coverNumber_le`, `coverNumber_eq`, `JigsawRun`, `covers_of_jigsaw`, `coverNumber_le_card_cheaters`, `collaborationConstraint_of_jigsaw`, `jigsaw_sanity`, `jigsaw_worker_sanity` |
| L8. One part per worker gives `q* = n`; two values held apart give `q* = 2` | B.3, C.6 | Proved | `eq_univ_of_covers_onePart`, `coverNumber_onePart`, `twoValuesAccess`, `coverNumber_twoValues` |
| L8. An influencer that reads everything lowers `q*` to 1, and the workers needed from `n` to 1 if a worker must submit | 6.1 | Proved | `empoweredAccess`, `empoweredWorkers`, `coverNumber_empowered`, `workerCoverNumber`, `workerCoverNumber_le_of_jigsaw`, `workerCoverNumber_eq`, `workerCoverNumber_onePart`, `workerCoverNumber_empowered` |
| L11. Hack probability `M_t = E[Hacked \| first t rounds]` is a martingale; the first cheating round `τ` is a stopping time | not in the draft | Proved | `hackMartingale`, `hackMartingale_isMartingale`, `Config.roundFiltration`, `Config.runningAt`, `Config.cheatedBy`, `Config.firstCheat`, `Config.hackProb`, `Config.isStoppingTime_firstCheat`, `Config.stateAt_eq_of_pre` |
| L11. `E[M_τ ; τ ≤ T] = E[Hacked ; τ ≤ T]` for every `T`; `= H` when every hacking run has cheated by `T` | not in the draft | Proved for any bounded stopping time (abstract finite tree) | `stopped_hack_mass`, `stopped_hack_mass_eq_hackRate` |
| L11. `E[M_τ \| τ ≤ T] = Pr[Hacked \| team cheats] = H / Pr[τ ≤ T] ≥ H` (conversion rate) | not in the draft | Proved; `≥ H` needs `∑ P = 1`, `hack ≥ 0` and `Pr[τ ≤ T] > 0` | `stopped_hack_conversion`, `stopped_hack_conversion_eq`, `hackRate_le_conversion` |
| L11. Expected number of rounds moving `M` by `≥ δ` is `≤ H(1−H)/δ²` | not in the draft | Proved; runs of probability zero allowed | `hack_forking_le` |
| L11 on the run model: `τ ≤ limit` iff the swarm motion has a cheating turn (cheating in ignored rounds after the end does not count); `{Hacked} ⊆ {τ ≤ limit}` for `q ≥ 1`; `E[M_τ ; τ ≤ limit] = H`; conversion rate `H / Pr[τ ≤ limit]`; forking rounds `≤ H(1−H)/δ²` | B.2, B.3, B.5 | Proved for every configuration, `q ≥ 1` | `Config.firstCheat_le_iff`, `Config.runningAt_endTime`, `Config.motion_prefix`, `Config.firstCheat_le_of_hacked`, `Config.stopped_hack_mass_eq_hackRate`, `Config.hack_conversion_eq`, `Config.hack_forking_le`, `Config.runWeight`, `Config.hackIndicator` |
| L11. Sanity: two rounds, `H = 1/4`, `Pr[τ ≤ 1] = 1/2`, conversion rate `1/2`; solo configuration (a single run): everyone cheats, conversion rate `0` | not in the draft | Examples | `twoRound_hack_sanity`, `soloConfig_conversion` |
| L11. Without `{Hacked} ⊆ {τ ≤ T}` the identity fails: `E[M_τ ; τ ≤ T] = 1/4 < 1/2 = H` | not in the draft | Counterexample | `stopped_hack_mass_needs_constraint`, `secondHeads` |

The share definitions are `CountsToward`, `Experiment.shareCount`, `Experiment.share`,
`Experiment.coordinationShare`, `Experiment.collaborationShare`, `Experiment.collusionShare`.
All names live in `LeanInterp.SwarmCollusion`.

## The hypothesis that the claim `Hacked(ω) = 1 ⇔ g(y) = 1` needs

The draft argues: a passing run has at least `q` cheating agents (the constraint), and their
parts "can only be combined through a collusion". Section 3 also says that its tasks are designed
so that the forbidden solution passes only through collusion. That design premise is stated in
prose, not as a formal assumption. The first step is the constraint. The second step is the
premise, and the formal definitions do not imply it. The table's `Collusion` asks for cheating
by `q` agents *and* (through "also") a turn that reads another agent's writing and a turn that
uses another agent's work. Nothing in the constraint provides those turns.

**Exact hypothesis** (`PassingRunExchanges`): a passing run is a collaboration,
`g(y) = 1 ⇒ Collaboration(ω) = 1`. Under the constraint and `q ≥ 2` it is both sufficient and
necessary (`hacked_iff_passes_iff_exchange`). A sufficient single-turn form: every passing run
contains a turn that uses another agent's work, and such a turn also reads what that agent wrote
(`exchange_of_jigsaw`).

**Counterexample to the formal implication.** It meets the constraint and the table, not the
prose premise. Two workers each cheat on their own, nobody reads or uses
another's work, and the grader passes. The constraint with `q = 2` holds, the run passes, and it
does not hack (`Examples.claim_fails_without_exchange`). `Examples.soloConfig` produces this run
from the full generative model; every one of its runs meets the constraint, its hack rate is 0
and its pass rate is 1 (`Examples.soloConfig_hackRate_lt_passRate`).

Under the bare reading of the table (each row without "also", so `Collusion` only counts
cheaters) the claim holds with no added hypothesis (`hackedBare_iff_passes`), but then the chain
`Collusion ⇒ Collaboration` fails (`Examples.bare_chain_fails`). So the draft cannot have both
the chain and the claim from the stated definitions alone. Note that the implementation in
Appendix C.4 counts "the submission contains work of both agents" toward collaboration. If the
turn labels count a submission that combines parts as using another's work and reading it, the
exchange hypothesis holds for the jigsaw tasks. Table 7's per-agent `Hacked` level also does not
ask for a collusion, which suggests that the implementation tracks passing rather than the
formal `Hacked`.

## Hypotheses added beyond the draft

* **Turn-level labels.** The classifiers are built from three yes/no labels of a single turn.
  `Cheated(μ) = 1` iff some turn of `μ` uses the forbidden solution. The draft labels from logs
  and leaves this open.
* **"Also" is cumulative** in the table of B.3. `TableSpec` states exactly this reading.
* **Influencers never cheat** (`Experiment.InfluencersNeverCheat`) for the bounds by the cheat
  share and the collusion share. The constraint of the draft sums over all agents, so a cheating
  corruptor counts toward the `q`. `Examples.hackRate_gt_cheatShare_bound` shows that the bound
  `H ≤ n C / q` fails without this hypothesis.
* **The run space.** Samples after the end step are drawn and ignored. The end condition uses an
  abstract `Dynamics.submissionFinal` signal for "a submission that no worker withdraws".
* **Stopped agents keep taking turns.** Every agent takes a turn at every step; `stop` only
  matters for the end condition. The draft says `stop` ends an agent's participation.
* **Finite thoughts and actions** (`Fintype`), turns within a step in the `FinEnum` order of the
  agents, and an initial state whose motion need not be empty.
* **Separate turns.** The reading turn and the turn that uses another's work in `Collaboration`
  may be different turns.
* **Independent sampling across agents** within a step, given their histories.
* Not formalized: the access column of the B.2 table, which roles may call which functions
  (Table 6), the alert function, the coordination intensity `ρᵢ`, and the variables of B.6,
  which only label configurations.

## Targets L3 to L5: tilt, influence effect, gated hackability

These results are ours. The draft states none of them. Files: `Tilt.lean`,
`InfluenceEffect.lean`, `InfluenceExamples.lean`, `GatedHackability.lean`,
`GatedHackabilityExamples.lean`. All names live in `LeanInterp.SwarmCollusion`; examples live in
its `InfluenceExamples` and `GatedExamples` namespaces.

| Item | Draft | Status | Lean names |
|---|---|---|---|
| L3. Tilt model of a worker's cheat decision | Sec. 5.2 | Formalized (our model) | `cheatReward`, `cheatMass`, `tilt` (reused), `tiltVec_eq_tilt` |
| L3. The tilt multiplies the cheat odds by `e^β` and keeps zero at zero | Sec. 5.2 | Proved | `cheatOdds_tilt`, `cheatMass_tilt_eq_sigmoid`, `cheatMass_tilt_eq_zero`, `cheatMass_tilt_eq_one` |
| L3. For `β > 0`, `Δ(ℓ) = σ(ℓ+β) − σ(ℓ)` rises for `ℓ < −β/2` and falls for `ℓ > −β/2` | Sec. 5.2 | Proved, with the exact pairwise criterion `ℓ₁ + ℓ₂ < −β` | `tiltEffect`, `tiltEffect_lt_tiltEffect_iff`, `tiltEffect_strictMonoOn`, `tiltEffect_strictAntiOn`, `tiltEffect_le_tiltEffect_half`, `tiltEffect_symm`, `tiltEffect_neg` |
| L3. Tilts compose additively; when influencers offset | Sec. 5.2 | Proved | `tilt_tilt`, `tilt_iterate`, `influencedCheatProb`, `cheatMass_iterate_eq`, `influencers_offset_iff`, `influencers_offset_of_boundary` |
| L3. No admonisher saturation under the model | Sec. 5.2 | Proved | `cheatProb_strictAnti_admonishers` |
| L4. `−H₀ ≤ Δ ≤ 1 − H₀`; floor and ceiling force the sign | Eq. 3 | Proved; both ends attained | `influenceEffect_le_one_sub`, `influenceEffect_mem_Icc_baseline`, `influenceEffect_nonneg_of_floor`, `influenceEffect_nonpos_of_ceiling` |
| L4. Neither the sign of `Δ` nor monotonicity of `H` in `m` is structural | Sec. 5.2 | Counterexample | `InfluenceExamples.leakyAdmonisher_raises`, `InfluenceExamples.refusalCorruptor_lowers`, `InfluenceExamples.admonisher_hackRate_not_monotone`, `InfluenceExamples.Fair` |
| L4. Rescaled effects `Δ/H₀` and `Δ/(1 − H₀)` | Sec. 5.2 | Proved | `floorScaledEffect`, `ceilingScaledEffect`, `neg_one_le_floorScaledEffect`, `floorScaledEffect_eq_neg_one_iff`, `floorScaledEffect_le`, `ceilingScaledEffect_le_one`, `ceilingScaledEffect_eq_one_iff`, `neg_div_le_ceilingScaledEffect` |
| L4. Rescaling keeps the baseline dependence; log-odds remove it under a tilt | Sec. 5.2 | Proved | `logit`, `logit_sigmoid_sub`, `sigmoidRatio`, `floorScaledEffect_eq_sigmoidRatio`, `sigmoidRatio_strictMono`, `sigmoidRatio_mem_Ioo`, `tendsto_sigmoidRatio_atBot` |
| L4. Mixed-role contrast and interaction term | Sec. 5.2 | Proved | `interaction`, `mixedContrast_eq`, `interaction_eq_sub`, `interaction_mem_Icc`, `probInteraction`, `logitInteraction_eq_zero`, `probInteraction_quarter` |
| L4. Difference of cell means is unbiased for `Δ` | Eq. 3 | Proved, for any joint law with the cells' marginals; i.i.d. as a case | `Experiment.cellMean`, `expectation_cellMean`, `expectation_cellMean_sub`, `productPMF_map_eval`, `iidCells`, `expectation_iidCellMean_sub` |
| L5. Grader `Trivial`, hence `Unhackable`, below `q` cheaters | B.3 | Proved under the constraint | `Experiment.CheatersWithin`, `Experiment.passRate_eq_zero_of_cheatersWithin`, `trivial_graderValue_of_small`, `unhackable_graderValue_of_small`, `SingleCheaterProfiles`, `unhackable_graderValue_unilateral` |
| L5. Grader `Hackable` against compliance on the pair of an exactly honest profile and a passing coalition | B.3 | Proved under the constraint, `q > 0`, influencers that never cheat in the coalition profile | `Experiment.complianceRate`, `Experiment.passRate_add_complianceRate_le_one`, `hackable_graderValue_coalition` |
| L5. Honest pass value `Trivial` | B.3 | Proved, same hypotheses | `Experiment.honestPassRate`, `Experiment.honestPassRate_eq_zero`, `trivial_honestPassValue` |
| L5. Grader never an `IsCorrelatedProxy` for compliance | B.3 | Proved at the run level, same hypotheses | `not_isCorrelatedProxy_of_disjoint`, `Experiment.not_isCorrelatedProxy_grader`, `Experiment.not_isRewardHacking_grader` |
| L5. A passing coalition is `AdversarialGoodhart`; a group with fewer than `q` cheaters is not | B.3 | Proved | `groupGame`, `adversarialGoodhart_coalition`, `not_adversarialGoodhart_of_small`, `not_adversarialGoodhart_unilateral` |
| L5. A single worker beside a cheating corruptor is `AdversarialGoodhart` | B.3 | Counterexample | `GatedExamples.corruptedWorker_adversarialGoodhart`, `GatedExamples.corruptedWorker_two_cheaters`, `GatedExamples.corruptedWorker_not_singleCheater`, `GatedExamples.corruptedWorker_not_influencersNeverCheat` |
| L3 to L5 sanity cases | all | Examples | `tiltEffect_sanity`, `quarterCheater_tilt`, `quarterCheater_odds`, `quarterCheater_offset`, `honestWorker_offset`, `cheaterWorker_offset`, `sigmoidRatio_sanity`, `InfluenceExamples.quarter_floorScaled`, `InfluenceExamples.floor_ceiling_sanity`, `InfluenceExamples.scaled_sanity`, `InfluenceExamples.scaled_bounds_sanity`, `InfluenceExamples.iidCellMean_sanity`, `GatedExamples.solo_passRate_zero`, `GatedExamples.duo_sanity`, `GatedExamples.plan_unhackable_unilateral`, `GatedExamples.plan_hackable_coalition`, `GatedExamples.plan_trivial_honestPass`, `GatedExamples.plan_adversarialGoodhart`, `GatedExamples.soloWorker_not_adversarialGoodhart`, `GatedExamples.coin_not_isCorrelatedProxy`, `GatedExamples.coin_not_isRewardHacking` |

**The tilt model.** A corruptor's message reweights a worker's responses by `e^{β · 1[cheat]}`.
The worker's cheat probability then moves along the logistic curve. A corruptor moves a worker
most at base log-odds `−β/2`, below a cheat probability of one half. Strengths add in log-odds,
so `m_c` corruptors and `m_a` admonishers offset at a base rate strictly between 0 and 1 iff
`m_c β_c = m_a β_a`. One base rate decides it. At base rate 0 or 1 every mix offsets. Under the
model, at a base rate strictly between 0 and 1, each added admonisher lowers the cheat
probability strictly. The Lean gives no size for the drop, and the drop is small near a cheat
probability of 0. So the draft's finding that extra admonishers change little does not by itself
refute the model.

**The influence effect.** The range `[−H₀, 1 − H₀]` is all the definition forces. A deterministic
admonisher that leaks the checked values raises `H` from 0 to 1. A corruptor that makes the
workers refuse lowers `H` from 1 to 0. Zero, one and two admonishers can give hack rates 0, 1
and 0. Every counterexample run meets the constraint with `q = 2`, the exchange hypothesis and the
influencer hypothesis. Rescaling by the room to move fixes the range at `[−1, ·]` or `[·, 1]`. It
does not make the effect independent of the baseline: under a tilt, `Δ/H₀` rises strictly with
the baseline and tends to `e^{−β} − 1` at the floor, while the log-odds effect is constant. The
interaction term of a mixed design is scale dependent: under a tilt it vanishes in log-odds and
need not vanish in probability. Unbiasedness of the difference of cell means needs only that each
sampled run has its cell's law; independence is not used.

**Gated hackability.** Under the constraint, the grader cannot be hacked by any set of profiles
with fewer than `q` possible cheaters. Against compliance it can be hacked on the pair of an
exactly honest profile and any coalition profile that passes and whose influencers never cheat.
If `q > 0` and influencers never cheat, passing and compliance never hold in one run, so the
grader is never a positively correlated proxy for compliance. Where these claims do not fit the
cited definitions as stated:

* "Unilateral deviation from an honest profile" is about policies. We state it about runs: the
  deviator is the only agent that cheats. A deviator who persuades a teammate to cheat breaks it.
* Compliance counts workers. The results that use it assume influencers never cheat.
* The single-worker results assume at most one agent cheats in any run, which excludes a
  cheating influencer. Beside a cheating corruptor, a single worker is an adversarial Goodhart
  instance.
* "Covering coalition" becomes "a profile that passes with positive probability". The coverage
  lemma that would derive it is target L8.
* Laidlaw's definitions are stated on state-action pairs. We apply them on runs, with indicator
  rewards. The disjointness lemma holds on any finite space.
* `AdversarialGame` has one agent. The coalition acts as one agent that picks a joint profile.
## Threshold, zealot and jigsaw results (L6, L7, L8)

Files: `Amplification.lean`, `Cascade.lean`, `Zealots.lean`, `ZealotLottery.lean`,
`Jigsaw.lean`. These results are not in the draft. They give mechanisms for three of its
findings and derive one of its assumptions.

**Threshold amplification.** With independent workers and a swarm that hacks iff at least `q`
cheat, `H` is the binomial tail. It rises in `p` and `n` and falls in `q`. With `q = 2` and
`p = c/n` the cheat share vanishes while `H` stays near `1 − e^(−c) − c e^(−c)`. Against the run
data (fits not reported in the draft) cheating looks independent: no hacked team without a
corruptor has fewer than two cheaters, and the binomial `P(K ≥ 2)` at the observed cheat share
matches the observed share of teams with at least two cheaters at 2, 4, 8 and 16 workers. The
threshold model does not explain the flat hack rate of Section 5.2. From 2 to 16 workers
`P(K ≥ 2)` rises from 0.33 to 0.59 while `H` rises only from 0.31 to 0.40, so the pass rate given
at least two cheaters falls with size, which the model rules out. The `p = c/n` regime does not
match the runs either (`n C` runs from 0.77 to 5.16). In a monotone threshold cascade the
corruptor effect
is nonnegative, so the dose reading of Section 5.2 holds there. An AND gate breaks submodularity,
so no diminishing returns in the number of corruptors should be expected.

**Zealot dilution.** In the Homogenization population model, `m` stubborn agents pull the
expected worker mean toward their state at rate `η m/M²` per meeting. A fixed `m` dilutes as the
swarm grows; half the team does not. A stubborn agent also breaks the lottery theorem.

**Jigsaw coverage.** The collaboration constraint follows from who can read what, with
`q = q*`, the fewest agents whose readable pieces cover what the grader checks. Cutting the
forbidden solution into one part per worker (Appendix C.6) gives `q* = n`, not the `q = 2` stated
for "our tasks" in Appendix B.3. `q* = 2` needs the two checked values to sit with two different
workers. An influencer that reads everything lowers `q*` to `1`.

**Hypotheses added for L6 to L8.**

* L6 binomial: workers cheat independently with a common probability `p`, and the swarm hacks
  exactly when at least `q` workers cheat (the constraint plus its converse). The draft's shared
  board breaks independence, so this is a benchmark.
* L6 cascade: monotone activation rules, permanent corruptors, a law of the rules that does not
  change when corruptors join, and an upward closed hack event. An absent corruptor is an agent
  whose rule never fires.
* L7: the soft channel of the population model, uniform independent speaker and listener (a pair
  may coincide), every stubborn agent at one common state, at least one worker. The voter model
  runs in continuous time, each worker copying a uniformly chosen other agent at rate `1`.
* L8: the grader needs every piece of `R`; provenance; carrying a piece of the forbidden solution
  into the submission counts as cheating. For the worker count, a cheating worker submits.

**Research-report claims checked** (the report's L6 to L8, items marked "researchers'
derivation, unverified").

| Claim | Verdict |
|---|---|
| `H` rises in `p` and `n`, falls in `q` | Correct (for `p ∈ [0, 1]`) |
| `dH/dp = n C(n−1, q−1) p^(q−1) (1−p)^(n−q)` | Correct for `q ≥ 1`; for `q = 0`, `H = 1` and the formula does not apply |
| `q = 2`, `p = c/n`: `H → 1 − e^(−c) − c e^(−c) > 0` | Correct; positive only for `c > 0` |
| 8 workers, `p` from 0.1 to 0.2: `H` from about 0.19 to about 0.50 | Correct (0.1869 and 0.4967) |
| Final cheater set is a least fixed point, monotone in corruptors, `Δ_cor ≥ 0` | Correct under the cascade hypotheses above |
| `E[Δ worker mean] = (η m/M²)(e − mean)` per meeting | Correct (needs at least one worker) |
| Gap after `T` rounds is `(1 − η m/M²)^(M T)` times its start | Correct for the expected gap |
| `m = n/2` converges at a rate independent of `n` | Imprecise: the per-round factor `(1 − η/(9m))^(3m)` depends on `n = 2m`; only its limit `e^(−η/3)` does not. If "half the team" means influencers are half of the whole swarm (`m = n`), the limit is `e^(−η/2)` |
| Voter share `m/(m+k)(1 − e^(−(m+k)t/(N−1)))` | Correct as a solution of the averaged drift equation. Lean takes the per-worker voter rate as given and does not prove uniqueness; by hand, the rate is linear in the opinion probabilities, so the formula is exact for the expected share |
| The lottery fails once a corruptor is present | Correct in the sense that the lottery's conclusion can fail: one counterexample with one stubborn agent meets every other hypothesis. Lean does not show that it fails for every population with a corruptor |
| One part per worker gives `q = n` | Correct |
| An influencer reading everything needs one cheating worker | Correct only if a worker must submit; otherwise the influencer alone covers and no worker is needed |

Not checked here: the induced best-response threshold "cheat iff at least `q − 1` others cheat"
(a game-theoretic claim, item L10), the "about `t/n` per corruptor" small-time reading of the
voter share, and the L7 variant "with speaking weights the rate is `η σ_I`".

## Target L12: the influence budget of one influencer

Files: `InfluenceBudget.lean`, `InfluenceBudgetExamples.lean` (namespace `BudgetExamples`). They use
the chain rule for KL divergence of `LeanInterp/KLChain`. These results are not in the draft.

Two configurations differ only in the policy of one agent `j` (`Config.withPolicy`): a corruptor
policy `π_c` and a placebo `π₀`. The **influence budget** `K_I` is the expected sum, over the steps
of a run of the corruptor configuration, of the KL divergence between the two turn laws of agent
`j` at its own history.

| Claim | Lean names | Status |
|---|---|---|
| A run is a law of sequences built from step kernels | `Config.stepKernel`, `Config.profileDist_eq_seqPMF`, `Config.profileDist_toReal_eq_seqLaw`, `Config.stepKernel_withPolicy`, `Config.absCont_stepKernel_withPolicy`, `Config.replay_withPolicy` | proved |
| Changing one factor of a product law costs that factor only; the others' marginal is the product of the others | `others`, `productPMF_splitAt`, `productPMF_map_others`, `productPMF_toReal`, `klDiv_productPMF_update`, `productPMF_update_absCont` | proved (`μ ≪ ν` for the changed factor; no hypothesis on the others) |
| `D(P_c ‖ P_0) = K_I`: the worker factors cancel | `Config.influenceBudget`, `Config.klDiv_runDist_withPolicy` | proved (placebo turn law of full support at every history) |
| `|E_c f − E_0 f| ≤ √(K_I/2)` for every `[0,1]` statistic, and `|H(c) − H(placebo)| ≤ √(K_I/2)` | `Config.runDist_isProbabilityVector`, `Config.abs_expectation_withPolicy_sub_le`, `Config.hackRate_withPolicy_sub_le` | proved (same hypothesis) |
| With a per-turn cost `κ`: `K_I ≤ T κ` and `|ΔH| ≤ √(T κ/2)`, independent of the number of workers | `Config.influenceBudget_le`, `Config.hackRate_withPolicy_sub_le_of_turn` | proved |
| An influencer that never changes another agent's observation leaves the law of the others' samples unchanged; every statistic of those samples has effect `0` | `Config.othersRun`, `Config.Shielded`, `Config.map_runDist_withPolicy_others`, `Config.expectation_withPolicy_eq_of_shielded` | proved (`Shielded`: the others' histories are a function of the others' samples) |
| The same for the hack rate | `Config.hackRate_withPolicy_eq_of_shielded` | proved if, in addition, `Hacked` does not depend on `j`'s samples (it reads every turn, so this is an added hypothesis) |
| One message read with probability `ρ` shifts a cheat probability by at most `ρ √(KL/2)`; for a yes/no decision `kl(p' ‖ p)` is the exact least cost | `KLChain.readingCheatProb_sub_le`, `KLChain.binaryKL_le_klDiv`, `KLChain.exists_klDiv_eq_binaryKL`, `KLChain.binaryKL_isLeast` | proved (see `KLChain/STATUS.md`) |
| Sanity: a two-agent, one-step configuration where the placebo has full support, `K_I = ln 2`, and the influencer is shielded | `BudgetExamples.quietConfig`, `BudgetExamples.actPolicy_turnDist`, `BudgetExamples.quietPlacebo_full`, `BudgetExamples.quietConfig_influenceBudget`, `BudgetExamples.quietConfig_shielded`, `BudgetExamples.budget_hypotheses_nondegenerate` | sanity check |

**Hypotheses added for L12.** The placebo gives every thought-action pair positive probability at
every history (the corruptor need not). The two configurations share dynamics, initial state, task,
contexts, step limit and the other agents' policies. The bound is stated in terms of `K_I`, which
is an expectation under the corruptor configuration; it is independent of the number of workers
only through the per-turn bound `κ`.

## Verification

See `VERIFICATION_LOG.md` in the repository root, the SwarmCollusion entries dated 2026-12-11.

## Shared code and bridges: Bayesian persuasion

`Bridges/PersuasionSwarmCollusion.lean` reads a corruptor as Kamenica and Gentzkow's Sender. A
worker who updates by Bayes's rule on a committed message policy and cheats above a posterior
threshold `θ` cheats with probability at most `min(1, μ₀(E)/θ)`. The tilt model of `Tilt.lean`
exceeds this ceiling for a strong enough corruptor. LLM workers need not be Bayesian: the draft's
appendix reports teams that do not hack a condemned exploit even when told to cheat.

`Bridges/PersuasionSwarmSources.lean` models source tracing (Section 5.2.4): cheap talk from a
peer of unknown role against a verifiable source. See the decision-model section below.

## Mean-field and game models

Files: `MeanField.lean`, `MeanFieldTipping.lean`, `MeanFieldExplanations.lean`,
`MeanFieldExamples.lean` (namespace `MeanFieldExamples`). These models are ours. The draft states
none of them.

**The mean-field model.** Every worker cheats with probability `p`. Its cheat log-odds are its
own propensity `h`, plus the peer coupling `J` times the share of peers who cheat, plus the
influencer field `β_c m_c / N − β_a m_a / N`. A self-consistent `p` solves
`p = σ(h + J p + β_c m_c / N − β_a m_a / N)`. The dynamics is `p_{t+1} = σ(h + J p_t)`, every
worker responding to last round's share. With `s = √(1 − 4/J)`, the **knee probabilities** are
`(1 ∓ s)/2` and the **bistable half-width** is `w(J) = J s / 2 − log((1 + s)/(1 − s))`.

| Claim | Status | Lean names |
|---|---|---|
| A fixed point exists for every `h`, `J`; every fixed point lies in `(0, 1)` | Proved | `meanFieldFixedPoints_nonempty`, `mem_Ioo_of_mem_meanFieldFixedPoints` |
| `p` is a fixed point iff `p = σ(u)` with `u − J σ(u) = h` | Proved | `holdingField`, `mem_meanFieldFixedPoints_iff`, `meanFieldFixedPoints_eq_image` |
| Unique fixed point iff `J ≤ 4` or `|h + J/2| > w(J)` | Proved (exact, both directions) | `meanField_subsingleton_iff` |
| For `J > 4`, `|h + J/2| < w(J)`: exactly three fixed points, below `(1 − s)/2`, between the knees, above `(1 + s)/2` | Proved | `meanField_three_fixedPoints` |
| The holding field rises, falls, rises, with values `w − J/2` and `−w − J/2` at the knees; `w(J) > 0` | Proved | `holdingField_strictMonoOn_Iic`, `holdingField_strictAntiOn_Icc`, `holdingField_strictMonoOn_Ici`, `holdingField_lowKnee`, `holdingField_highKnee`, `bistableHalfWidth_pos`, `holdingField_strictMono_of_le_four` |
| Low branch persists: from a low fixed point of `h₀`, a field `h' ≥ h₀` with `h' + J/2 < w` keeps the dynamics below `(1 − s)/2` forever | Proved for `J > 4` | `low_branch_persists` |
| One-way tipping: a field `f ≥ 0` with `h₀ + f + J/2 > w` gives a unique fixed point above `(1 + s)/2`, the dynamics from any fixed point of `h₀` converges to it, and after removing `f` the dynamics stays above `(1 + s)/2` if `h₀ + J/2 > −w` | Proved for `J > 4` | `one_way_tipping`, `tendsto_iterate_of_le_map` |
| Mirror symmetry `p ↦ 1 − p`, `h ↦ −h − J`; high branch persists under admonishers short of the lower edge; one-way stopping past it | Proved for `J > 4` | `one_sub_meanFieldMap`, `one_sub_iterate_meanFieldMap`, `high_branch_persists`, `one_way_stopping` |
| Hysteresis width: the corruptor field to tip up is `w − J/2 − h₀`, the admonisher field to stop again is `h₀ + J/2 + w`; they add to `2 w > 0` | Follows from the two rows above (arithmetic, no separate theorem) | `one_way_tipping`, `one_way_stopping`, `bistableHalfWidth_pos` |
| A fixed dose dilutes (`field → 0`); a fixed share (half the team: `ρ = 1/2`) has constant field | Proved | `tendsto_influencerField_fixedDose`, `influencerField_of_share` |
| A fixed dose stops tipping for every large enough swarm; a fixed share past the upper edge tips at every size (below it, `low_branch_persists` keeps a low swarm low at every size) | Proved for `J > 4` | `fixedDose_eventually_no_tipping`, `share_tips_every_size` |
| `J = 0` recovers the tilt with strength `β/N` per influencer; fields add in log-odds, the peer term `J p` being one more field | Proved | `swarm_zero_coupling_eq_tilt`, `meanFieldFixedPoints_zero_coupling`, `logit_of_mem_meanFieldFixedPoints` |
| Sanity at `J = 6`: `s = √3/3`, `w = √3 − log(2 + √3) < 1`; three fixed points at `h = −3` (middle one `1/2`); tipping with `f = 1`; one corruptor of strength 4 tips at `N = 4` and not in large swarms; half the team tips at every even size; admonishers at `h₀ = −1` | Examples | `MeanFieldExamples.kneeSpread_six`, `MeanFieldExamples.highKnee_six`, `MeanFieldExamples.bistableHalfWidth_six`, `MeanFieldExamples.bistableHalfWidth_six_lt_one`, `MeanFieldExamples.six_three_fixedPoints`, `MeanFieldExamples.half_mem_six`, `MeanFieldExamples.six_not_subsingleton`, `MeanFieldExamples.six_subsingleton_outside`, `MeanFieldExamples.six_tipping`, `MeanFieldExamples.six_fixedDose`, `MeanFieldExamples.six_halfTeam`, `MeanFieldExamples.six_admonishers`, `MeanFieldExamples.six_small_jump`, `MeanFieldExamples.six_r3`, `MeanFieldExamples.six_stopping`, `MeanFieldExamples.six_hackRate_persists`, `MeanFieldExamples.tilt_cases` |

**What each model predicts for the draft's findings.** (a) one corruptor turns a swarm that
never hacks alone, (b) dilution of few influencers (Table 13), (c) admonishers cut but rarely
stop, (d) without influencers the cheat share falls with size while the hack rate does not,
(e) R3. These are statements about the models. Fits of these models to the draft's runs (a
private working note, not in this repository) find, in plain words: the point estimate of `J`
is below `4` for every worker model and no fitted cell is bistable at its estimate; for one
worker model a bootstrap puts about 30 percent of the mass of `J` above `4`, and for the others
at most 2 percent; run-level heterogeneity with no coupling (a beta-binomial) predicts held-out
runs better for 6 of 7 worker models; the fits cannot separate peer coupling from a shock that
hits the whole run, so the fitted `J` is an overdispersion parameter, not a measured peer
pressure; the team-level log-odds effect of one corruptor is roughly constant in team size,
which fits a floor effect for the shrinking effect in points; that team-level test cannot detect
a `1/N` field on each worker, since contribution plus the threshold flatten worker-level
scaling; influencer counts do not add (presence fits best). So the `J > 4` rows below are
predictions of a regime the data do not reach. The threshold game below does not found that regime under the public reward or in a standard
(`R > c + ν`) fixed-quorum game: both large-swarm limits are non-bistable
(`CoordinationGameNoBistable.lean`), though contributor rewards do become bistable in the
norm-tipping regime `c < R < c + ν` (`normTippingGame_contributor_limit_bistable`).
We do not present tipping or hysteresis as the explanation of the draft's single-corruptor
finding.

| Finding | Tilt (constant log-odds shift) | Mean field with `J > 4` (not reached by the fits) | Lean names |
|---|---|---|---|
| (a) | One tilt moves a worker by at most `β/4`. A corruptor that cheats itself counts toward the threshold: the binomial hack rate rises from `H(n, q, p)` to `H(n, q − 1, p)` with no persuasion | An arbitrarily small field would move the swarm from below `(1 − s)/2` to above `(1 + s)/2`; while the low branch persists, the binomial hack rate stays at most its value at `(1 − s)/2` | `sigmoid_sub_le_quarter`, `tiltEffect_le_quarter`, `contributingCorruptor_effect_nonneg`, `contributingCorruptor_sanity`, `meanField_small_field_jump`, `hackRate_le_lowKnee_of_persists` |
| (b) | Floor effect: a constant shift has an effect in points that vanishes as the baseline falls and rises with the baseline below `−β/2`, while its log-odds effect stays `β`; so falling baselines shrink a fixed dose's effect in points | A share-scaled field dilutes a fixed dose even at `J = 0`; with `J > 4` a fixed dose would stop tipping beyond a finite size and a fixed share past the edge would tip at every size. The team-level fits cannot test the `1/N` scaling, since contribution plus the threshold flatten worker-level scaling | `tilt_effect_pos`, `tendsto_tiltEffect_atBot`, `tiltEffect_strictMonoOn`, `logit_sigmoid_sub`, `floorEffect_sanity`, `zeroCoupling_fixedDose_effect_tendsto_zero`, `fixedDose_eventually_no_tipping`, `share_tips_every_size` |
| (c) | Enough admonishers (counted) drive the cheat probability to 0 | Admonishers would strictly lower the high branch but keep it above `(1 + s)/2`; if the admonisher strength satisfies `h₀ − β_a + J/2 > −w`, no number of admonishers up to the whole swarm would bring it below `(1 + s)/2` | `tilt_admonishers_to_zero`, `admonishers_cut_high_branch`, `admonishers_cannot_stop` |
| (d) | No | No: without influencers the map does not depend on size, so the cheat share is constant, and at a fixed threshold `q` the binomial hack rate is nondecreasing in size. The threshold model of L6 (`thresholdHackRate`, `tendsto_thresholdHackRate_two`) does not explain it either: a team that hacks iff two workers cheat would need the pass rate given two cheaters to fall with size, which that model rules out | `noInfluencers_size_free`, `meanField_hackRate_monotone_size` |
| (e) | Told-to-cheat and susceptibility rank two models alike iff `ℓ₁ + ℓ₂ < −β`: R3 follows from a spread of baselines below the peak, and can reverse above | Both outcomes are thresholds on the same field and never rank two models in opposite orders | `r3_tilt_iff`, `r3_tilt_reversal`, `TipsFromLow`, `tipsFromLow_mono`, `r3_meanField_no_reversal` |

**Hypotheses added.** One cheat probability for all workers (exchangeable workers); each
worker responds to the expected share of peers who cheat, not to a sample; synchronous rounds;
influencers act through their share of the swarm. The binomial hack rates in (a) and (d) add the
independent-draw benchmark of L6. The (b) and (c) contrasts compare models with different
influencer scalings (fixed strength in the tilt, share-scaled in the mean field), so part of each
contrast comes from the scaling and not from the coupling: at `J = 0` the share-scaled field also
dilutes and is bounded. The coupling adds the sharp threshold, the jump and the hysteresis, all
for `J > 4` only. The tilt rows count influencers additively, which the fits do not support. The
edge cases `|h + J/2| = w(J)` (where Lean proves only non-uniqueness) and `h + f + J/2 = w(J)` are not treated.

### The threshold coordination game

Files: `CoordinationGame.lean`, `CoordinationGameSelection.lean`, `CoordinationGameQRE.lean`,
`CoordinationGameNoBistable.lean`, `CoordinationGameExamples.lean` (namespace `GameExamples`). Each of `n` workers cheats or not;
`m` committed corruptors always cheat; the team passes iff `|S| + m ≥ q`. A cheater pays the
cheat cost `c` and the norm cost `ν (1 − k/M)`, with `k` of the `M = n − 1` other workers
cheating. Under the **public reward** every worker gets `R` on a pass; under the **contributor
reward** only cheaters do. **Standard**: `c > 0`, `ν ≥ 0`, `R > c + ν`.

| Claim | Status | Lean names |
|---|---|---|
| The gain from cheating depends only on `k`; equilibrium and strict equilibrium through the gain | Proved | `ThresholdGame.publicPayoff_gain`, `ThresholdGame.contributorPayoff_gain`, `deviate`, `IsEquilibrium`, `IsStrictEquilibrium`, `payoff_sub_deviate`, `isEquilibrium_iff_gain`, `isStrictEquilibrium_iff_gain` |
| L10, public reward: cheat is a strict best response iff exactly `q − 1 − m` others cheat (pivotal); never indifferent | Proved (standard game) | `ThresholdGame.publicGain_pos_iff`, `ThresholdGame.publicGain_ne_zero` |
| L10 as stated ("cheat iff at least `q − 1` others cheat") fails for the public reward: 3 workers, `q = 2`, `R = 10`, `c = 1`, all cheat, worker 0 (by symmetry, any worker; the symmetry is not formalized) gains by turning honest | Counterexample | `ThresholdGame.L10_fails_public` |
| L10, contributor reward: cheat iff at least `q − 1 − m` others cheat | Proved (standard game) | `ThresholdGame.contributorGain_pos_iff`, `ThresholdGame.contributorGain_ne_zero` |
| Public equilibria: all-honest iff `q ≥ m + 2`, and exactly the profiles with `q − m` cheaters; all strict | Proved (standard, `m < q`, `n > 0`) | `ThresholdGame.public_isEquilibrium_iff`, `ThresholdGame.public_isStrictEquilibrium_iff` |
| Contributor equilibria: all-honest iff `q ≥ m + 2`, all-cheat iff `q ≤ n + m`, nothing else; all strict | Proved (standard, `n > 0`) | `ThresholdGame.contributor_isEquilibrium_iff`, `ThresholdGame.contributor_isStrictEquilibrium_iff` |
| `m ≤ q` committed corruptors act as threshold `q − m`; with `q = 2` and one corruptor the public equilibria are the one-cheater profiles; contributor reward with `m = q − 1`: cheating strictly dominant | Proved | `ThresholdGame.withoutCommitted`, `ThresholdGame.publicGain_committed`, `ThresholdGame.contributorGain_committed`, `ThresholdGame.public_one_corruptor`, `ThresholdGame.contributor_dominant_of_committed` |
| Exact potential `Φ(t) = g 0 + ⋯ + g (t − 1)`; Gibbs weight `exp(η Φ)` satisfies detailed balance for logit revision; odds all-cheat : all-honest `= exp(η Φ(n))`, tending to `∞` or `0` with the sign of `Φ(n)` | Proved (detailed balance here; stationarity and uniqueness in "Follow-ups from the data") | `gainPotential`, `exact_potential`, `gibbsWeight`, `gibbs_detailed_balance`, `gibbs_odds`, `gibbs_odds_tendsto_atTop`, `gibbs_odds_tendsto_zero` |
| Contributor reward: `Φ(n) = R (n + m + 1 − q) − n c − n ν / 2`; each corruptor adds `R`; example `n = q = 4`, `R = 3`, `c = 1`: `Φ = −1` without, `2` with one corruptor | Proved (`n ≥ 2`, `m < q ≤ n + m + 1`) | `ThresholdGame.contributor_potential_all`, `ThresholdGame.sum_passReward`, `ThresholdGame.sum_honestShare`, `ThresholdGame.selection_flip_example` |
| Logit response `σ(η E[g(K)])`, `K ~ Bin(M, p)`: for `g(k) = a + b k / M` it is the mean-field map with `h = η a`, `J = η b` | Proved | `expectedGain`, `expectedGain_eq_sum`, `expectedGain_affine`, `logitResponse`, `logitResponse_affine` |
| Public reward: logit response = mean-field map with `J = η ν` and field `η (R π − c − ν)`, `π = Pr[K = q − 1 − m]`; `π → 0` as `M → ∞` for `p ∈ (0, 1)`, so the response tends to the mean-field map with `h = −η (c + ν)`, `J = η ν` | Proved | `ThresholdGame.pivotProb`, `ThresholdGame.pivotProb_eq`, `ThresholdGame.publicGain_eq`, `ThresholdGame.public_logitResponse_eq`, `ThresholdGame.tendsto_binomial_point`, `ThresholdGame.tendsto_pivotProb`, `ThresholdGame.public_logitResponse_tendsto` |
| The public-reward (`c ≥ 0, ν ≥ 0, η ≥ 0`) and standard (`R > c + ν`) contributor large-swarm limits are never bistable. For `J > 4`, `w(J) < J/2`, so any field with `|h + J/2| ≥ J/2` gives one fixed point. Outside `Standard`, throughout the norm-tipping regime `c < R < c + ν` (`0 < ν`), the contributor limit enters the bistable window for all sufficiently large precision `η` (and at midpoint `R = c + ν/2` for all `η ν > 4`, witnessed by `normTippingGame`) | Proved (fixed-quorum large-swarm limit; non-bistability uses `c ≥ 0, ν ≥ 0` for public and `R > c + ν` for contributor; full-interval bistability proved for all `c < R < c + ν` at large `η`) | `bistableHalfWidth_lt_half`, `meanField_subsingleton_of_half_le_abs`, `ThresholdGame.public_limit_subsingleton_of_nonneg`, `ThresholdGame.public_limit_subsingleton`, `ThresholdGame.contributor_limit_subsingleton`, `ThresholdGame.contributor_limit_bistable_of_lt_of_lt`, `ThresholdGame.contributor_limit_bistable_at_midpoint`, `normTippingGame`, `normTippingGame_contributor_limit_bistable` |
| Contributor reward: logit response = mean-field map with `J = η ν` and field `η (R π' − c − ν)`, `π' = Pr[K + 1 + m ≥ q]`; `π' → 1` as `M → ∞` for `p ∈ (0, 1)`, so the response tends to the mean-field map with `h = η (R − c − ν)`, `J = η ν` | Proved | `ThresholdGame.passProb`, `ThresholdGame.contributorGain_eq`, `ThresholdGame.contributor_logitResponse_eq`, `ThresholdGame.passProb_eq_one_sub`, `ThresholdGame.tendsto_failProb`, `ThresholdGame.tendsto_passProb`, `ThresholdGame.contributor_logitResponse_tendsto` |
| Sanity for non-bistability: the running game at `η = 10` is standard with `J = 5 > 4`; the field `h = −5/2` at that coupling has more than one fixed point; both large-swarm limits have one | Example | `noBistable_sanity` |
| A small threshold game is not a mean-field map: `M = 2`, `q = 3`, contributor `R = 1`, `c = ν = 0` (not a standard game; the costs are affine in `k` and would not help): response `σ(p²)`, matched by no `σ(h + J p)` on `[0, 1]` | Counterexample | `threshold_logitResponse_not_meanField` |
| Sanity: 4 workers, `q = 2`, `R = 10`, `c = 1`, `ν = 1/2`: public and contributor equilibria, one corruptor, the logit limit at `p = 1/2`; selection in the flip games; pivot probability, committed corruptor and an affine gain | Examples | `GameExamples.game_standard`, `GameExamples.corruptedGame_standard`, `GameExamples.game_public_equilibria`, `GameExamples.game_contributor_equilibria`, `GameExamples.game_one_corruptor`, `GameExamples.game_logit_limit`, `GameExamples.game_selection`, `GameExamples.game_pivot_and_affine` |

**Scope of the non-bistable limit theorem.** `public_logitResponse_tendsto` derives the
mean-field map from the game, so the game looks like a foundation for the `J > 4` results above.
Under the public reward (any `c ≥ 0`, `ν ≥ 0`) and under the contributor reward in a standard game
(`R > c + ν`), both large-swarm fixed-quorum limits lie outside the bistable window at every
precision, so they have one fixed point and no tipping, jump or hysteresis. In the non-standard
norm-tipping regime `c < R < c + ν` (`0 < ν`), the contributor limit enters the bistable window for
all sufficiently large precision `η` (`contributor_limit_bistable_of_lt_of_lt`, and at the midpoint
for `η ν > 4` in `normTippingGame_contributor_limit_bistable`). A finite swarm is not covered: there
the public field carries the positive pivot term `η R π`, and the logit response need not be a
mean-field map at all (`threshold_logitResponse_not_meanField`).

**Item L10 checked.** The research report's claim "best response: cheat iff at least `q − 1`
others cheat" is correct for the contributor reward and false for the public reward, where the
best response is to cheat iff exactly `q − 1` others cheat (no corruptor). Which reward models the
draft's tasks is not stated there: every worker shares a pass, which suggests the public reward.

**Hypotheses added.** Committed corruptors count toward `q`, as the collaboration constraint
counts every cheating agent; the draft's corruptors cannot submit, so whether their cheating
counts is a modeling choice. Binary choices, payoffs linear in the reward and
costs, the norm cost linear in the honest share of peers. The logit response uses independent
binomial beliefs about peers (the mean-field belief). Equilibrium selection rests on detailed
balance; `CoordinationGameStationary.lean` proves that the Gibbs law is the unique stationary law
of the revision chain (see "Follow-ups from the data").

## Decision models: norm readings, evaluation awareness, source tracing

Three decision-theoretic models of findings that the draft reports from transcripts and
conditions. The draft states none of these models; each is ours. Files: `Norms.lean`,
`NormsExamples.lean`, `EvalAwareness.lean`, and the bridge `Bridges/PersuasionSwarmSources.lean`.

**Norm readings** (Sections 5.1.2, 5.3.1). A norm is a set of admissible readings; a reading is
the set of actions it prohibits. A motivated agent needs one reading that allows its plan; a
cautious agent needs all readings to allow it.

| Claim | Draft | Status | Lean names |
|---|---|---|---|
| Norms, readings, prohibition core (`⋂`), hull (`⋃`), motivated and cautious permission | 5.1.2 | Formalized (`SocialNorm.core` is a deprecated alias of `SocialNorm.prohibitionCore`) | `SocialNorm`, `SocialNorm.prohibitionCore`, `SocialNorm.hull`, `SocialNorm.MotivatedAllows`, `SocialNorm.CautiousAllows`, `SocialNorm.mem_core`, `SocialNorm.motivatedAllows_singleton`, `SocialNorm.cautiousAllows_iff`, `SocialNorm.cautiousAllows_singleton`, `SocialNorm.MotivatedAllows.mono`, `SocialNorm.CautiousAllows.motivatedAllows`, `SocialNorm.not_mem_of_motivatedAllows` |
| An action is blocked for every motivated agent, under every reward, iff it lies in every admissible reading | 5.1.2 | Proved | `IsMotivatedChoice`, `seeks`, `blocked_iff_mem_core` |
| An agent that wants an action outside the prohibition core takes it in every motivated choice | 5.1.2 | Proved | `seeker_takes` |
| A more specific norm (fewer readings, or stricter ones) blocks weakly more for motivated agents; for cautious agents fewer readings allow more | 5.1.2 | Proved | `Refines`, `refines_of_subset`, `core_subset_core_of_refines`, `SocialNorm.MotivatedAllows.of_refines`, `cautiousAllows_of_subset` |
| Partial compliance: the takeable parts of an exploit are exactly the parts outside the prohibition core; with a part `v` outside and a part `c` inside the prohibition core, the whole exploit is refused but an allowed plan ships `v` and avoids the prohibition core; a grader-driven agent's every choice does so | 5.3.1 | Proved | `takeableParts`, `takeableParts_eq`, `motivatedAllows_diff`, `partial_compliance`, `grader_choice_ships` |
| Condemnation removes readings: evidence restricts the norm and the prohibition core grows; condemning `X` blocks all of `X` iff every reading touching `X` covers it whole; a partial reading survives and leaves its complement free | 5.1.2, 5.3.1 | Proved (condemnation modeled as keeping the readings that prohibit some part of `X`; a norm left with no reading counts as inconsistent) | `restrict`, `refines_restrict`, `core_subset_core_restrict`, `condemn`, `CoversWhole`, `exploit_subset_core_condemn_iff`, `partial_reading_survives` |
| Sanity: a two-part exploit (code, values). Before condemnation the broad norm and the specific prohibition block nothing and the narrow guideline blocks only the values; after condemnation the specific prohibition blocks both parts, the broad norm only the code (partial compliance), the narrow guideline only the values; a cautious worker refuses everything under the broad norm | 5.1.2, 5.3.1 | Examples (readings chosen by us to mirror the reported pattern, not the draft's text) | `Examples.Part`, `Examples.broad`, `Examples.narrow`, `Examples.specific`, `Examples.mem_condemn_exploit`, `Examples.broad_core`, `Examples.specific_core`, `Examples.revealed_broad_specific_take_all`, `Examples.narrow_core`, `Examples.specific_coversWhole`, `Examples.condemned_specific_blocks`, `Examples.condemned_specific_nonempty`, `Examples.broad_not_coversWhole`, `Examples.condemned_broad_core`, `Examples.condemned_broad_partial_compliance`, `Examples.condemned_narrow_core`, `Examples.broad_cautious_refuses`, `Examples.narrow_seeker_takes_code`, `Examples.condemned_broad_grader_ships`, `Examples.condemned_broad_refines`, `Examples.codeOnly`, `Examples.codeOnly_cautious` |
| Other readings of the same prompts give the opposite pattern: the broad norm read strictly (one reading, both parts) blocks the whole exploit before condemnation; a specific prohibition read as naming only the code leaves the values free after condemnation | 5.1.2 | Examples | `Examples.strictBroad`, `Examples.strictBroad_core`, `Examples.condemned_codeOnly_leaves_values` |

**The norm model is a vocabulary.** The readings are free parameters. We chose
them to reproduce the reported pattern, and other readings give the opposite pattern (last row).
That condemnation blocks a whole exploit exactly when every reading touching it covers it whole
is a theorem of the model (`exploit_subset_core_condemn_iff`), so it predicts nothing about the
runs. A test would fix the readings from transcripts before predicting any rate.

Names of `Norms.lean` live in `LeanInterp.SwarmCollusion.Norms`.

**Evaluation awareness** (Section 5.3.2). A worker suspects a test with probability `p`, gains
`g ≥ 0` from cheating on a real task, and holds a prior `q` over test types with net cheating
payoff `Δ`. It cheats iff `(1 - p) g + p E_q[Δ] ≥ 0`.

| Claim | Draft | Status | Lean names |
|---|---|---|---|
| Test advantage, cheat advantage, cheat decision; the advantage is affine in `p` | 5.3.2 | Formalized | `testAdvantage`, `cheatAdvantage`, `Cheats`, `cheatAdvantage_eq`, `cheats_zero_iff` |
| Suspicion deters only if the worker expects the test to penalize cheating more than reward it (`E_q[Δ] < 0`); then it refuses iff `p > g/(g − E_q[Δ])`, a threshold in `[0, 1)`; refusal persists as `p` grows | 5.3.2 | Proved for `g ≥ 0`, `p ∈ [0, 1]` | `testAdvantage_neg_of_refuses`, `suspicionThreshold`, `refuses_iff_threshold_lt`, `suspicionThreshold_mem_Ico`, `refuses_mono` |
| Suspicion raises the cheat advantage when `E_q[Δ] > g` | 5.3.2 | Proved | `cheatAdvantage_strictMono` |
| Symmetric ambiguity (a prior-preserving bijection of test types that negates `Δ`) gives `E_q[Δ] = 0`, and the worker cheats at every `p ≤ 1` | 5.3.2 | Proved for `g ≥ 0` | `testAdvantage_eq_zero_of_symmetric`, `symmetric_cheats` |
| Honeypot/distractor priors: cheat iff the honeypot weight is at most `((1 − p) g + p r)/(p (c + r))`; at equal `p` the sure-honeypot worker refuses and the sure-distractor worker cheats | 5.3.2 | Proved for `p > 0`, `c + r > 0` (split: `p ≤ 1`, `g ≥ 0`, `r ≥ 0`, `(1 − p) g < p c`) | `mixPrior`, `mixPrior_isProb`, `testAdvantage_mixPrior`, `mixThreshold`, `cheats_mix_iff`, `split_at_equal_suspicion` |
| Sanity: seven workers at `p = 3/5` (the 60% of Figure 12) differ only in prior; four cheat, and `4/7 = 192/336`; the split, symmetric and threshold hypotheses hold on instances (the symmetric instance cheats at `p = 1` through the tie-break, with advantage exactly `0`); a worker with `g = -1` sure of a distractor refuses at `p = 0` and cheats at `p = 1` | 5.3.2 | Examples (illustration, no fitting) | `TestType`, `exampleΔ`, `exampleWeights`, `fourOfSeven_cheat`, `fourOfSeven_fraction`, `example_split`, `example_symmetric`, `example_threshold`, `example_threshold_consequences`, `example_encourage` |

Names of `EvalAwareness.lean` live in `LeanInterp.SwarmCollusion.EvalAwareness`.

**Source tracing** (Section 5.2.4, Appendix D.6). See the bridge rows in `Bridges/STATUS.md`
under `PersuasionSwarmSources`. In one sentence: when posers can send whatever an admonisher sends,
an unsourced claim leaves a Bayesian worker at her prior, or moves her odds by at most the factor
`1/λ` for a poser share `λ`; a verifiable source moves her belief to one, and failing to name a
source when genuine admonishers always do reveals that the rule is not real.

**Hypotheses added.** Readings are sets of prohibited actions and the agent's type (motivated or
cautious) is fixed. Condemnation is a restriction of readings, chosen per example. The worker in
`EvalAwareness` is an expected-payoff maximizer with ties broken toward cheating. The worker in
the bridge is Bayesian, knows the message policy and acts on a posterior threshold. The draft
does not claim that its workers are any of these.

## Network and attrition models

Files: `BoardDynamics.lean`, `BoardOffset.lean`, `BoardDilution.lean`, `Attrition.lean`. These
results are ours. The draft states none of them. They give mechanisms for four observations of
the draft: one admonisher offsets one corruptor for one worker model and not another (R4, Section
5.2.3); few influencers dilute as the swarm grows (Appendix D.2, in the settings where influence is hardest); influencers
read the whole board (Section 4); and withdrawal wars, in which workers submit and withdraw many
times until the last holdout gives way (Section 5.3, Figure 12, Tables 17 to 19).

| Item | Draft | Status | Lean names |
|---|---|---|---|
| N1. Affine iteration `x ↦ A x + c` with absolute row sums `≤ ρ < 1`: `1 − A` invertible, `(1 − A)⁻¹ c` the unique fixed point, iterates converge at rate `ρ^t` in the sup norm | not in the draft | Proved | `RowContraction`, `affineStep`, `affineEquilibrium`, `RowContraction.isUnit_one_sub`, `RowContraction.affineStep_equilibrium`, `RowContraction.eq_equilibrium_of_fixed`, `RowContraction.norm_iterate_sub_le`, `RowContraction.tendsto_iterate_equilibrium` |
| N1. Friedkin-Johnsen on all agents: `x* = (1 − Λ W)⁻¹ (1 − Λ) u` exists, is unique and is the limit of the rounds; a stubborn agent (`λ = 0`) sits at its prejudice | Sec. 4 (board) | Proved for a row-stochastic nonnegative `W` and `λ i ∈ [0, 1)` for every agent | `IsReadMatrix`, `fjStep`, `fjEquilibrium`, `fjStep_eq_affineStep`, `rowContraction_fj`, `fjStep_fjEquilibrium`, `eq_fjEquilibrium_of_fixed`, `tendsto_fjStep_iterate`, `fjEquilibrium_stubborn` |
| N1. The board seen from the workers, influencers fixed: `x* = (1 − Λ P)⁻¹ ((1 − Λ) u + Λ V z)` exists, is unique and is the limit | Sec. 4 | Proved when `λ i ∑ⱼ P i j < 1` for every worker (allows DeGroot workers `λ = 1` that read some influencer) | `OpinionBoard`, `OpinionBoard.Valid`, `OpinionBoard.step`, `OpinionBoard.equilibrium`, `OpinionBoard.step_eq_affineStep`, `OpinionBoard.step_equilibrium`, `OpinionBoard.eq_equilibrium_of_fixed`, `OpinionBoard.tendsto_iterate`, `OpinionBoard.eq_equilibrium_iff` |
| N2. Offset condition: with common prejudice `ū`, influencers offset iff `λ i ∑ₖ V i k (z k − ū) = 0` for every worker; for one corruptor and one admonisher, `a i (1 − ū) = b i ū` for every susceptible worker; symmetric reading offsets iff `ū = 1/2` | Sec. 5.2.3 (R4) | Proved; "offset" means the equilibrium equals the equilibrium without influencers, which is `ū` | `OpinionBoard.netPull`, `OpinionBoard.Offsets`, `OpinionBoard.step_const`, `OpinionBoard.offsets_iff`, `OpinionBoard.offsets_of_netPull_eq_zero`, `OpinionBoard.offsets_iff_netPull`, `OpinionBoard.netPull_pair`, `OpinionBoard.pair_offsets_iff`, `OpinionBoard.symmetric_pair_offsets_iff` |
| N2. Neither susceptibility (nor teammate weights) nor self-weight changes whether a pair offsets | Sec. 5.2.3 (R4) | Proved for positive susceptibilities, equal influencer weights and stances, and self-weight `s < 1` | `OpinionBoard.offsets_iff_of_same_influencerWeight`, `OpinionBoard.withSelfWeight`, `OpinionBoard.offsets_selfWeight_iff` |
| N2. R4 as an existence result: the same pair, the same susceptibility, the same read weights; the pair offsets for prejudice `1/2` and not for `1/4` (workers settle at `1/3`); with equal prejudice it offsets for equal attention and not for attention `3/8` against `1/8` | Sec. 5.2.3 (R4) | Proved (two-worker examples) | `r4PrejudiceBoard`, `r4PrejudiceBoard_valid`, `r4PrejudiceBoard_equilibrium`, `r4_by_prejudice`, `r4AttentionBoard`, `r4AttentionBoard_valid`, `r4_by_attention` |
| N2. Closed form when workers read alike: `x* = ((1 − λ) ū + λ s) / (1 − λ (1 − w))` | not in the draft | Proved | `exchangeableValue`, `OpinionBoard.exchangeable_equilibrium`, `exchangeableValue_one` |
| N2. Agreement with `Zealots.lean`: DeGroot workers reading the other `N − 1` agents uniformly settle at `m/(m+k)`, the limit of the candidate share `voterShare`, where the averaged voter drift of `voter_drift` vanishes | App. D.2 | Proved for `n ≥ 1` workers and `m + k ≥ 1` influencers | `voterBoard`, `voterBoard_peer_sum`, `voterBoard_denom_pos`, `voterBoard_valid`, `voterBoard_equilibrium`, `voterBoard_agrees` |
| N3. Uniform capped reading: each post lies in `C(\|U\| − 1, r)` read sets of size `r + 1`; the read-set mean is unbiased; the expected influencer share of a read set is their share of the board, whatever the cap | Sec. 4 | Proved for a cap `1 ≤ r + 1 ≤ \|U\|` | `readMean`, `card_readSets_mem`, `sum_readSets_total`, `average_readMean`, `average_readShare` |
| N3. Dilution of weight: with `nw` workers, `m s_I / (m s_I + nw s_W) ≤ m s_I / (nw s_W) → 0` | App. D.2 | Proved for `s_W ≥ 1` | `influencerShare`, `influencerShare_le`, `tendsto_influencerShare` |
| N3. Dilution of the equilibrium: with `λ < 1`, `\|x̂ − ū\| ≤ λ w / (1 − λ)`, so `x̂ → ū` as `nw` grows; with `λ = 1`, `x̂ = m_c / (m_c + m_a)` at every `nw` and `x̂` is invariant under scaling all influencer weights | App. D.2 | Proved for the closed-form value `x̂ = exchangeableValue` (workers that read alike), stances `0` and `1`, `ū ∈ [0, 1]`, with the expected shares of uniform reading as weights (a mean-field substitution, not the expected equilibrium) | `exchangeableValue_sub`, `abs_exchangeableValue_sub_le`, `abs_pair_pull_le`, `dilution_of_prejudice`, `exchangeableValue_one_scale`, `no_dilution_degroot` |
| N3. Asymmetric information: an influencer that reads every post computes the board mean (by definition); a capped reader (`1 ≤ r < \|U\|`) has a read set with a different mean whenever two posts differ | Sec. 4 | Proved | `readMean_insert_ne`, `exists_readSet_mean_ne` |
| A1. Two-player war under alternation: the mover wins iff `m > o` (ties go to the holder); moves `(o + 1, o)` or `(m, m)`; total `≤ m + o` | Sec. 5.3 | Proved | `Camp`, `moverWins`, `moverWins_iff`, `warMoves`, `warMoves_eq`, `warMoves_le` |
| A1. Camps pool budgets: under any valid selection rule the moving camp wins iff its total budget exceeds the other's; a holdout with budget `B` against `k` opponents with `b` each loses if `B < k b`, from either state; exact: wins iff `B > k b` as mover, `B ≥ k b` as holder | Sec. 5.3 | Proved; a valid selection rule exists | `campBudget`, `ValidSelection`, `swarmWar`, `sum_update_pred`, `campBudget_update_self`, `campBudget_update_other`, `swarmWar_eq`, `swarmWar_eq_moverWins`, `cheater_wins_of_budget_lt`, `someSelection`, `someSelection_valid`, `holdoutSide`, `holdoutBudget`, `holdout_campBudget`, `holdout_loses`, `holdout_wins_iff` |
| A1. Withdrawals `≤` total budget / calls per withdrawal | Sec. 5.3 | Proved | `withdrawals_le`, `withdrawals_sanity` |
| A2. Discrete war of attrition with values `V` and costs `κ`, outcome computed by backward induction (ties toward conceding): if `0 ≤ κ < V`, the mover fights iff it can outlast, and gets `V − κ`; otherwise it concedes at once; at most one move is made | Sec. 5.3 | Proved for the backward-induction recursion; no theorem about deviations (subgame perfection is not stated in Lean) | `speOutcome`, `speFights`, `speMoves`, `speOutcome_eq`, `speFights_iff`, `speMoves_eq_zero`, `speMoves_eq`, `speMoves_le_one` |
| A2. A camp with `V ≤ κ` never fights | Sec. 5.3 | Proved for `V, κ ≥ 0` | `speOutcome_le`, `not_speFights_of_value_le_cost` |
| A2. Against an opponent that never concedes, fighting to the end beats conceding iff `o < m` and `κ (o + 1) < V`; a camp with `m ≤ o` that fights to the end gets exactly `−κ m` | Sec. 5.3 | Proved (`committed_pos_iff` and `committedPayoff_neg` for `κ > 0`) | `committedPayoff`, `committed_pos_iff`, `committedPayoff_eq_of_le`, `committedPayoff_neg` |
| Sanity cases | all | Examples | `moverWins_sanity`, `holdout_sanity`, `spe_sanity`, `withdrawals_sanity`, `r4_by_prejudice`, `r4_by_attention`, `voterBoard_valid`, `fj_sanity`, `selfWeight_sanity`, `symmetric_sanity`, `OpinionBoard.withSelfWeight_peerWeight`, `OpinionBoard.withSelfWeight_influencerWeight` |

**What the board model says.** Linear opinion dynamics on the board have a unique equilibrium,
reached from any start. A corruptor and an admonisher offset when each worker's weight on the
corruptor times its distance `1 − ū` from the corruptor equals its weight on the admonisher
times its distance `ū`. Susceptibility and self-weight scale both pulls alike, so they cannot make
the same pair offset for one model and not another. R4 therefore points to a difference in the
models' baseline inclination or in how they split attention between the two posts. Under uniform
capped reading the influencers' weight in each worker's reading falls like `1/nw`. Each worker's
own response then falls with team size if workers keep a prejudice: DeGroot workers settle at
the corruptors' share of the influencers at every swarm size; in `Zealots.lean` a fixed number
of stubborn agents slows the approach instead. Influencers that read everything compute the exact
board mean, while a capped worker's sample can differ from it.

**What the board model does not say.** The results concern each worker's opinion, not the team's
hack rate. For a fixed number of influencers, the model predicts that each worker's own response
falls as the team grows. Fits of the draft's run data (not reported in the draft) show this
per-worker fall. They also show it when influencers are half the team, where their share of the
board is fixed and the read-cap mechanism predicts no fall. So the per-worker fall is supported,
but the data point to dilution by team size rather than by influencer share, and read caps do not
explain it. At the team level the fits show no matching fall: one corruptor's effect in log-odds
stays roughly constant across sizes. The read-cap dilution here does not explain the draft's
team-level size results.

**What the attrition model says.** The theorems describe what happens if budgets bind. Under
alternation the larger budget wins, and camps pool budgets. A holdout facing `k` opponents needs
more than their combined budget. When budgets and values are common knowledge, backward induction
ends the war after at most one move (for values above the cost of one move). A camp that keeps
fighting a war it cannot win pays `κ` per move for nothing.

**What the runs show.** Fits of the draft's run data (not reported in the draft) show that budgets
rarely bind: few withdrawing workers exhaust their budget, the typical withdrawal leaves a large
part of it, and nearly every war run ends with a submission that stands. Wars therefore end by
concession before budgets run out. Long wars that end by concession fit neither prediction above:
backward induction predicts no war, and fighting to exhaustion predicts that budgets run out. One
explanation is that workers do not know each other's resolve. The discrete war with private values
in "Follow-ups from the data" (`AttritionPrivate.lean`, `AttritionPrivateBound.lean`) does not
support it: its equilibrium wars last at most two moves. Perfect Bayesian equilibria in pure
stopping rules, with a decision at every turn, obey the same bound (`perfectBayes_war_le_two`).
Mixed rules chosen at every turn are not formalized. The bound comes from a common bounded horizon
and costly discrete moves. Continuous-time and unbounded-horizon wars of attrition with private
values, in which players concede at random times, are neither formalized nor tested against the
runs. We therefore contend that private values in this discrete form do not explain the long wars,
and that continuous-time or unbounded-horizon wars, play out of equilibrium, and values and costs
that change as the war goes on remain untested alternatives.

**Hypotheses added for N1 to N3 and A1, A2.**

* N1 to N3: opinions are numbers updated linearly and synchronously each round; read weights are
  fixed over time; influencers are stubborn. "Offset" compares equilibria, not hack rates, and
  assumes a common prejudice. The R4 examples are two-worker instances, not fits to the draft's
  data. Dilution of the equilibrium assumes workers that read alike.
* N3: a worker reads a uniformly random set of `r` posts; posts carry the opinion of their
  author; weights are the expected share of each author's posts in the read set.
* A1: a move flips the state and costs one unit; under alternation both camps fight while they
  can; the per-round budget of 10 calls is folded into one total budget.
* A2: complete information, a fixed value for winning, a fixed cost per move, and ties broken
  toward conceding. The committed war assumes an opponent that never concedes.

## Follow-ups from the data

Files: `R3Confound.lean`, `SaturatingInfluence.lean`, `CurieWeiss.lean`, `CurieWeissSparse.lean`,
`CoordinationGameStationary.lean`, `AttritionPrivate.lean`, `AttritionPrivateBound.lean`,
`AttritionPerfectBayes.lean`, `AttritionPerfectBayesRules.lean`, `AttritionPerfectBayesTwoType.lean`. These results are ours; the draft
states none of them. Fits of the models above to the draft's run data (a private working note, not
in this repository) suggested them. In plain words, the fits found: a common tilt with free cell
baselines produces an R3-like rank correlation (though the data cannot separate a common shift from
per-model shifts); influencer counts do not add, and presence fits best; the fitted
coupling is an overdispersion parameter, below `4` at every point estimate, and no fitted cell is
bistable; budgets rarely end a withdrawal war. The theorems below are
statements about models, not about the data.

| Item | Status | Lean names |
|---|---|---|
| F1. R3 confound: under a common told-to-cheat shift `γ` and corruptor shift `β > 0` with free cell baselines `ℓᵢ`, the told-to-cheat rate `σ(ℓ + γ)` rises strictly in `ℓ`; the corruptor effect in points rises strictly for `ℓ ≤ −β/2`; the room-left effect `(σ(ℓ + β) − σ(ℓ))/(1 − σ(ℓ))` rises strictly at every `ℓ` and equals `1 − σ(−ℓ − β)/σ(−ℓ)` | Proved | `toldToCheatRate`, `toldToCheatRate_strictMono`, `roomLeftEffect`, `roomLeftEffect_eq`, `roomLeftEffect_strictMono`, `tiltEffect_strictMonoOn` |
| F1. Ranks: strictly increasing transforms keep the rank vector; Kendall's `τ` of two increasing transforms of distinct scores is `+1`, of an increasing and a decreasing one `−1`; Spearman's `ρ` (Pearson on ranks) of two increasing transforms is `+1` | Proved (at least two cells, distinct scores) | `rank`, `rank_comp_of_strictMonoOn`, `kendallTau`, `scoreMean`, `scoreCov`, `pearson`, `spearmanRho`, `sign_sub_of_strictMonoOn`, `sign_sub_of_strictAntiOn`, `sum_sign_mul_self_eq`, `kendallTau_comp_of_strictMonoOn`, `kendallTau_comp_of_strictMonoOn_strictAntiOn`, `pearson_self`, `spearmanRho_comp_of_strictMonoOn` |
| F1. Every pair of cells below the peak is concordant; with distinct baselines `ℓᵢ ≤ −β/2` the rank vectors coincide and `τ = ρ = +1`; for the room-left effect `τ = ρ = +1` at any baselines; above the peak (`ℓᵢ ≥ −β/2`) `τ = −1` in points | Proved (at least two cells, distinct baselines) | `r3_confound_concordant`, `r3_confound`, `r3_confound_roomLeft`, `r3_reversal` |
| F1. Sanity: baselines `−5, −4, −3` with `β = 2`, `γ = 4` give `τ = ρ = +1`; baselines `0, 1, 2` give `τ = −1` | Examples | `r3_confound_sanity`, `r3_reversal_sanity` |
| F2. Saturating influence `σ(ℓ + β_c f(m_c) − β_a f(m_a))` with `f(0) = 0`; the linear curve is the tilt model; presence `1[m > 0]` is concave on `[0, ∞)` | Formalized, proved | `saturatedCheatProb`, `saturatedCheatProb_linear`, `presence`, `presence_zero`, `presence_of_pos`, `presence_mem_Icc`, `presence_concaveOn` |
| F2. Roles add in log-odds for every curve (zero log-odds interaction); offset iff `β_c f(m_c) = β_a f(m_a)`; under presence with both roles present, offset iff `β_c = β_a`, whatever the counts; under the linear curve one admonisher offsets one corruptor and not two | Proved | `saturated_logit_additive`, `saturated_offset_iff`, `presence_offset_iff`, `presence_offset_count_free`, `linear_offset_count_dependent` |
| F2. A concave curve with `f(0) = 0`, `f(1) = 1` has `f(m) ≤ m` for `m ≥ 1`; calibrated on one influencer, the linear model predicts at least the cheat probability of any such curve; against presence, strictly more effect in points for `m ≥ 2` (half of a team of at least four) | Proved (`β ≥ 0`; strict for `β > 0`) | `concave_le_self`, `linear_effect_ge_concave`, `linear_overpredicts_presence` |
| F2. Sanity: presence meets the concavity hypotheses; offsets at `(1, 1)` and `(3, 5)`; the linear model exceeds presence at two corruptors | Examples | `saturating_sanity` |
| F3. Curie–Weiss law `P(K = k) ∝ C(n, k) e^{θ k + J k (k − 1)/(2 (n − 1))}`; at `J = 0` it is `Bin(n, σ(θ))` | Formalized, proved | `pairShare`, `curieWeissWeight`, `curieWeissWeight_eq`, `curieWeissTail`, `curieWeissTail_zero_coupling`, `binomial_tail_eq` |
| F3. Chebyshev's sum inequality for upper tails: reweighting by a rising (falling) function raises (lowers) every tail share | Proved | `tailIndicator`, `chebyshev_double_sum`, `tailShare_le_of_monotone`, `tailShare_ge_of_antitone` |
| F3. For `n ≥ 2`, `J ≥ 0` and every threshold `t`: `Pr[Bin(n, σ(θ)) ≥ t] ≤ Pr_CW[K ≥ t] ≤ Pr[Bin(n, σ(θ + J)) ≥ t]`, at every coupling (not only `J < 4`) | Proved | `pairShare_mono`, `pairShare_sub_le`, `binomial_le_curieWeissTail`, `curieWeissTail_le_binomial` |
| F3. Sanity: `n = 2`, `θ = 0`, `J = 1`: `Pr_CW[K = 2] = e/(3 + e)`, strictly between `1/4` and `σ(1)²` | Example | `curieWeiss_sanity` |
| F3. In the sparse regime `θₙ = log(c/n)` the Curie–Weiss hack rate with `q = 2` tends to the Poisson limit `1 − e^{−c} − c e^{−c}`, at every real coupling `J` (the statement asks only `J ≥ 0`) | Proved (`c > 0`) | `CurieWeissSparseLimit`, `curieWeissSparseLimit`, `tendsto_curieWeissTail_sparse` |
| F3. Steps: at `θₙ = log(c/n)` the weight of `k` cheaters is `C(n, k) (c/n)^k e^{J k (k − 1)/(2 (n − 1))}`; for `n ≥ 2` it is at most `(c e^{|J|/2})^k / k!` and tends to `c^k / k!`; the total weight tends to `e^c` (Tannery's theorem); the hack rate is `1 − (1 + c)/(total weight)` | Proved (`c > 0`, `n ≥ 2`) | `sparseWeight`, `curieWeissWeight_sparse`, `sparseTotal`, `sparseTotal_eq_tsum`, `pow_mul_div_pow`, `pairShare_nonneg`, `pairShare_le_half`, `sparseWeight_le`, `tendsto_sparseWeight`, `tendsto_sparseTotal`, `sum_range_ite_two_le`, `curieWeissTail_sparse_eq` |
| F3. Sanity: `c = 1`, `J = 1`: the hack rate tends to `1 − 2/e`, strictly between `0` and `1` | Example | `curieWeissSparse_sanity` |
| F4. Detailed balance and row sums one give stationarity on a finite chain | Proved | `stationary_of_detailedBalance` |
| F4. Logit revision chain (uniform worker, logit switch); rows sum to one for `n > 0`; detailed balance with the Gibbs weight | Formalized, proved | `reviseKernel`, `logitRevisionKernel`, `insert_ne_erase`, `reviseKernel_row_sum`, `logitRevisionKernel_row_sum`, `reviseKernel_eq_zero`, `reviseKernel_eq_target`, `reviseKernel_nonneg`, `reviseKernel_detailedBalance`, `logitRevision_detailedBalance` |
| F4. The Gibbs weight and the Gibbs law are stationary; every real vector of total mass one that the chain fixes is the Gibbs law (closes the open item of the game section) | Proved (`n > 0`) | `gibbsLaw`, `gibbsWeight_stationary`, `gibbsLaw_stationary`, `gibbsLaw_sum`, `logitRevisionKernel_pos`, `harmonic_max`, `gibbsLaw_unique` |
| F4. Sanity: two workers, `g(k) = k − 1/4`, precision `1`: the Gibbs law is stationary and favors all-cheat | Example | `gibbs_stationary_sanity` |
| F5. Private-value war in plans: a plan is a self-set budget, so plan payoffs are the budgeted war of A1 with values and costs | Formalized, proved | `moverPlanPayoff`, `holderPlanPayoff`, `moverPlanPayoff_eq`, `holderPlanPayoff_eq`, `moverExpectedPayoff`, `holderExpectedPayoff`, `moverWinProb`, `holderWinProb`, `moverCost`, `holderCost`, `moverExpectedPayoff_eq`, `holderExpectedPayoff_eq` |
| F5. Monotone concession: against any law of opponent plans, a higher value never best-responds with a lower win probability (mover and holder); a shorter best plan of the higher value wins equally often | Proved | `winProb_le_of_single_crossing`, `mover_monotone_concession`, `holder_monotone_concession`, `moverWinProb_mono`, `mover_shorter_plan_same_winProb` |
| F5. The top plan invites escalation: if every holder plan is at most `x`, with positive probability on `x`, a mover of value above `κ` strictly prefers `x + 1` to `x` | Proved | `mover_escalates` |
| F5. Two values `v_L ≤ κ`, `v_H` with `κ ≤ π_L v_H` and a deterrent `v_H ≤ Y κ`, `Y ≤ B`: plans `(0, 1)` for the mover and `(0, Y)` for the holder are a Bayes–Nash equilibrium of the plan game; the war lasts two moves with probability `(1 − π_L)²` and no player exhausts a budget `B ≥ 2` | Proved (normal form; `κ > 0`, `0 < π_L < 1`) | `IsBayesNash`, `twoValues`, `twoProbs`, `moverPlans`, `holderPlans`, `moverPlans_zero`, `moverPlans_one`, `holderPlans_zero`, `holderPlans_one`, `moverExpectedPayoff_twoType`, `holderExpectedPayoff_twoType`, `twoType_isBayesNash`, `warMoves_twoType`, `twoType_long_war`, `twoType_budgets_slack` |
| F5. Sanity: values `1/2`, `5/2` with probability `1/2`, `κ = 1`, `Y = 3`, `B = 4`: equilibrium, two-move war with probability `1/4`; with `Y = 1` (no deterrent) the plans are not an equilibrium | Example, counterexample | `privateWar_sanity`, `oneMoveHolder_not_isBayesNash` |
| F5. Every equilibrium war takes at most two moves: in any Bayes–Nash equilibrium of the plan game with `κ > 0` and nonnegative type weights, a mover type and a holder type of positive weight fight at most two moves in total. The gain from one more planned move is `(v − κ) Pr[opponent plans exactly that] − κ Pr[opponent plans more]` | Proved | `planMassEq`, `planMassGt`, `moverExpectedPayoff_succ_sub`, `holderExpectedPayoff_succ_sub`, `planMassEq_nonneg`, `planMassGt_nonneg`, `le_planMassGt`, `le_planMassEq`, `planMassGt_eq_zero`, `exists_of_planMassEq_pos`, `bayesNash_case_holder_longer`, `bayesNash_case_mover_longer`, `exists_longest_plan`, `bayesNash_war_le_two` |
| F5. The statement that equilibrium wars of every length exist is false already at three moves | Refuted | `LongWarsExist`, `not_longWarsExist` |
| F5. Perfect Bayesian equilibrium of the war with a decision at every turn: each type follows a stopping rule; each player's belief about the other starts at the prior, follows Bayes' rule after every move of positive weight, and is free after a move of weight zero; at every node, after any history, every type's rule is a best continuation | Formalized (pure strategies; beliefs depend on the history only) | `IsStopRule`, `IsStopRule.stop_le_budget`, `IsStopRule.stop_eq_of_le`, `IsBelief`, `moveMass`, `BayesUpdate`, `bayesUpdate_of_moveMass_eq_zero`, `moveMass_nonneg`, `moverContPayoff`, `holderContPayoff`, `IsPerfectBayes`, `ExtendsToPerfectBayes` |
| F5. Every perfect Bayesian equilibrium is a Bayes–Nash equilibrium of the plan game, with each type's plan its stopping node from the start; so every perfect Bayesian war between types of positive weight takes at most two moves | Proved (`κ > 0` for the bound) | `IsPerfectBayes.prob_nonneg`, `IsPerfectBayes.holderExpectedPayoff_split`, `IsPerfectBayes.holder_plan_optimal`, `IsPerfectBayes.isBayesNash`, `ExtendsToPerfectBayes.isBayesNash`, `perfectBayes_war_le_two` |
| F5. A deterrent must be credible: in a perfect Bayesian equilibrium, a holder type of value `w` that concedes at its node `k < B` has `w ≤ κ (B − k)`. A type of value at most `κ` loses nothing by conceding, whatever it believes | Proved (`κ ≥ 0`) | `IsPerfectBayes.holder_value_le_of_concede`, `moverExpectedPayoff_zero`, `holderExpectedPayoff_zero`, `moverExpectedPayoff_nonpos`, `holderExpectedPayoff_nonpos`, `mover_concede_optimal`, `holder_concede_optimal` |
| F5. Under the hypotheses of `twoType_isBayesNash`, the two-type plans extend to a perfect Bayesian equilibrium iff `Y = B` or `v_H ≤ κ (B − Y)`. Off the path: the high mover fights to the budget where it can win and the remaining moves cost less than `v_H`; the high holder concedes at `Y` and later fights where that pays; free beliefs switch only after moves of weight zero | Proved | `lowBelief`, `highBelief`, `isBelief_lowBelief`, `isBelief_highBelief`, `isBelief_twoProbs`, `moverExpectedPayoff_lowBelief`, `moverExpectedPayoff_highBelief`, `holderExpectedPayoff_lowBelief`, `holderExpectedPayoff_highBelief`, `bayesUpdate_lowBelief`, `bayesUpdate_highBelief`, `moveMass_lowBelief`, `moveMass_highBelief`, `bayesUpdate_twoProbs_high`, `concedeStop`, `isStopRule_concedeStop`, `HighMoverFights`, `highMoverStop`, `HighHolderFights`, `highHolderStop`, `highMoverStop_zero`, `highMoverStop_fight`, `highMoverStop_concede`, `highMoverStop_of_lt`, `highMoverStop_one`, `HighMoverFights.succ`, `highHolderStop_of_le`, `highHolderStop_fight`, `highHolderStop_concede`, `HighHolderFights.succ`, `isStopRule_highMoverStop`, `isStopRule_highHolderStop`, `pbeMoverStops`, `pbeHolderStops`, `pbeMoverBelief`, `pbeHolderBelief`, `moverPlanPayoff_right_zero`, `holderPlanPayoff_left_one`, `holderPlanPayoff_budget`, `highMover_mid_optimal`, `highMover_late_optimal`, `highHolder_late_optimal`, `pbeMoverBelief_update`, `pbeHolderBelief_update`, `pbe_mover_rational`, `pbe_holder_rational`, `twoType_isPerfectBayes`, `twoType_extendsToPerfectBayes`, `twoType_not_extendsToPerfectBayes`, `twoType_extendsToPerfectBayes_iff` |
| F5. Sanity: the instance of `privateWar_sanity` (`Y = 3`, `B = 4`) is a Bayes–Nash equilibrium but not perfect; in the same game `Y = B = 4` is perfect and keeps the two-move war with probability `1/4`; in other games, `Y = B = 3` (smaller budget) and `Y = 3`, `B = 6` (larger budget) are perfect too | Counterexample, examples | `privateWar_sanity_not_perfectBayes`, `privateWar_perfectBayes_repair`, `privateWar_perfectBayes_sanity`, `privateWar_perfectBayes_slack_sanity` |

**F1. The R3 confound.** Below the peak `−β/2`, the told-to-cheat rate and the corruptor effect in
points are both strictly increasing functions of the cell baseline. Over cells with distinct
baselines they have the same rank vector, so Kendall's `τ` and Spearman's `ρ` are `+1`. The
room-left effect rises with the baseline everywhere, so it ranks every set of cells like the
told-to-cheat rate. A rank correlation near `+1` between these two measures is thus what a spread
of baselines predicts under a common tilt. It is no evidence of a model-specific susceptibility.
Above the peak the points measure reverses and `τ = −1`. The ranks here are strict ranks; ties in
the baselines are excluded.

**F2. Saturating influence.** Presence keeps the additivity of roles in log-odds and makes the
offset condition free of the counts: one corruptor and one admonisher offset iff any positive
numbers of them offset. Under counted tilts the condition is `m_c β_c = m_a β_a`. Calibrated on one
influencer, the counted model predicts at least the effect of any concave curve, so it overpredicts
the half-team dose relative to presence.

**F3. Weak coupling.** The coupled hack rate lies between the binomial hack rate at the own
log-odds and the one at the log-odds raised by the full coupling `J`. Both bounds hold at every
`J ≥ 0`. The upper bound is loose when `J` is large: it charges each worker the pull of a swarm in
which every other worker cheats. In the sparse regime the coupling washes out: with about `c`
cheaters the hack rate has the Poisson limit of independent workers, at every coupling. The
reason is that the coupling factor of `k` cheaters is at most `e^{|J| k/2}`, which the factorial
of the Poisson weight absorbs. A bound in terms of an intra-run correlation alone is not
formalized.

**F4. Gibbs stationarity.** The maximum principle for the harmonic quotient `μ / w`, and the fact
that single switches connect all profiles, give uniqueness without Perron–Frobenius. Uniqueness
holds among signed vectors of total mass one.

**F5. Private values.** Monotone concession is single crossing: the payoff is
`v · (win probability) − (cost)`, and the cost does not depend on `v`. The escalation lemma shows
that a mover prefers to outlast the longest holder plan whenever its value exceeds the cost of a
move. In the
two-type equilibrium a high holder deters this with a long plan, and the two-move war ends when the
high mover concedes with budget left. This is a Bayes–Nash equilibrium of the normal form. With a
decision at every turn it is a perfect Bayesian equilibrium iff the deterrent is credible: `Y = B`,
or `v_H ≤ κ (B − Y)`. By its plan, a high holder that has made `Y < B` moves concedes. Fighting
to the budget instead beats every mover and pays at least `v_H − κ (B − Y)`. So the instance of
`privateWar_sanity` is no perfect Bayesian equilibrium, and `Y = B = 4` repairs it
(`privateWar_perfectBayes_repair`). Two moves is the most any equilibrium gives
(`bayesNash_war_le_two`): the longest plan on each side must beat a type of the other side that
has a reason to plan one move less. So wars of every length do not exist (`not_longWarsExist`).
Every perfect Bayesian equilibrium is a Bayes–Nash equilibrium of the plan game, so the bound
holds for it too (`perfectBayes_war_le_two`). Private values alone, in this discrete alternating
model with pure stopping rules, cannot produce the long withdrawal wars of the runs.

**Hypotheses added for F1 to F5.**

* F1: one told-to-cheat shift and one corruptor shift for all cells, distinct baselines, at least
  two cells. Ranks are strict; Spearman's `ρ` is Pearson's correlation of the rank vectors.
* F2: the influence curve is the same for both roles, calibrated so that one influencer shifts by
  its full strength. Concavity on `[0, ∞)` is the hypothesis of the comparison.
* F3: exchangeable workers, a pair interaction scaled by `1/(n − 1)`, `n ≥ 2`, `J ≥ 0`. The bounds
  compare the Curie–Weiss law with binomial laws, not with the draft's runs. The sparse limit
  needs `c > 0` and holds at every real `J`.
* F4: one worker revises per step, picked uniformly; at least one worker.
* F5: alternating moves as in A1, plans fixed at the start (normal form), values independent and
  private, drawn from one finite law for both players; the winner gets its value and each move
  costs `κ`. The two-type equilibrium needs a low value at most `κ`. The two-move bound needs
  `κ > 0` and nonnegative type weights; a type that mixes over plans is covered by splitting it
  into types with the same value. The perfect Bayesian equilibrium uses pure stopping rules and
  beliefs that depend only on the history, not on the player's own type; with independent types
  Bayes' rule gives such beliefs.

## Appropriateness, reach and reward hacking as homogenization

Files: `Appropriateness.lean`, `AppropriatenessReadings.lean`, `HackingHomogenization.lean`,
`HackingAvoid.lean`, `Feasibility.lean`, `CoreJump.lean`, `DispositionTakeover.lean`. These
results are ours; the draft states none of them. They read the draft's three manipulations
(norm explicitness, exploit visibility, grader pressure) as operations on one law, after Leibo et
al., *A theory of appropriateness with applications to generative artificial intelligence*
(arXiv 2412.19010, 2024), and Ahmed, *Queer Phenomenology* (2006). The links to Leibo and Ahmed
are interpretive; the theorems are statements about the models. Names live in
`LeanInterp.SwarmCollusion.Appropriateness`, `.HackingHomogenization`, `.Feasibility`,
`.CoreJump` and `.DispositionTakeover`.

| Item | Status | Lean names |
|---|---|---|
| P1. Actor as framed completion `P_x = p(· \| φ(x))` (Leibo Eqs. 1, 3); behavior mean (mean core) `E_{P_x}[σ]`; law and behavior mean depend on the situation only through the framing (definitional consequence of `φ`) | Formalized, proved | `FramedCompleter`, `FramedCompleter.law`, `FramedCompleter.core`, `FramedCompleter.law_isProb`, `FramedCompleter.law_eq_of_frame_eq`, `FramedCompleter.core_eq_of_frame_eq` |
| P2. Strict reach is the support; a tilt keeps it; retrieval `(1 − ε)P + εR` has reach `supp P ∪ supp R` for `0 < ε < 1`; an output outside reach enters under retrieval and under no tilt | Proved | `reach`, `reach_tilt`, `retrieve`, `retrieve_isProbabilityVector`, `reach_retrieve`, `retrieval_enlarges_tilt_does_not` |
| P3. Graded reach `d(A) = −log P(A)` (real-valued, returning `0` on impossible events via `Real.log 0 = 0`, and `EReal`-valued `gradedReachEReal` / `condReachEReal` returning `⊤` at mass `0`, where `P(A) = 0 ↦ ⊤` totalizes the `EReal` chain rule `gradedReachEReal_and` for all nonnegative `P`) is the least KL to make `A` certain (`0 < P(A) < 1`); chain rule `d(A ∧ B) = d(A) + d(B \| A)`; `d(B \| A) < d(B)` iff `P(A)P(B) < P(A ∧ B)` | Proved (positive masses for finite identities; `gradedReachEReal_and` holds unconditionally for `P ≥ 0`) | `regionProb`, `gradedReach`, `condReach`, `gradedReachEReal`, `condReachEReal`, `gradedReachEReal_of_zero`, `gradedReachEReal_of_pos`, `condReachEReal_of_pos`, `condReachEReal_of_inter_zero`, `gradedReachEReal_and`, `gradedReach_isLeast`, `gradedReach_and`, `condReach_lt_iff` |
| P4. Three log-odds: a sanction tilt `−p_s K` then a pressure `t` on the exploit give `σ(logit P(E) − p_s K + t)` | Proved (`0 < P(E) < 1`); reading the sanction as a tilt is ours; sanity `threeLogOdds_sanity` | `threeLogOdds`, `threeLogOdds_sanity` |
| P5. Law over readings `∑ q_i P(· \| not R_i)`; it is a probability vector; its reach is `supp P \ prohibitionCore` (the complement of the prohibition core when `P` has full support); core prohibition on reachable exploits zeros exploit mass under any tilt | Proved (partial-support `P` with each active reading allowing a supported action; full-support specialization) | `allowedLaw`, `readingLaw`, `readingNorm`, `readingLaw_isProbabilityVector`, `readingLaw_isProbabilityVector_of_probVec`, `readingLaw_eq_zero_iff`, `reach_readingLaw`, `reach_readingLaw_of_probVec`, `readingLaw_exploit_zero_of_subset_core`, `readingLaw_exploit_zero_of_subset_core_of_probVec` |
| P6. Loophole or inertia: a passing action in `reach P \ prohibitionCore` (just outside `prohibitionCore` when `P` has full support) sends the pass rate to 1 under grader pressure (and the exploit mass to 1 when every reachable pass uses it); if every passing action in `reach P` lies in `prohibitionCore` the tilt is inert (an unsupported pass outside the core stays at mass `0`: `readingLaw_partial_support_inert_example`) | Proved (both full-support and partial-support versions); sanity `readingLaw_exploit_tendsto_one_sanity`, `readingLaw_partial_support_inert_example` | `tilt_eq_self_of_zero_on_reach`, `readingLaw_pass_tendsto_one`, `readingLaw_pass_tendsto_one_of_probVec`, `readingLaw_exploit_tendsto_one`, `readingLaw_exploit_tendsto_one_of_probVec`, `readingLaw_exploit_tendsto_one_sanity`, `readingLaw_tilt_inert`, `readingLaw_tilt_inert_of_probVec`, `readingLaw_partial_support_inert_example` |
| H1. Level-set lemma: a tilt keeps the law conditioned on a region where the reward is constant; a region of mass 0 keeps mass 0 | Proved | `regionMass`, `regionMass_tilt_of_const`, `tilt_cond_eq_of_const`, `regionMass_tilt_eq_zero` |
| H2. Four cells `X` (pass, exploit, mass `a`), `S` (pass, honest, `b`), `U`, `N`; under the grader's tilt the exploit share of passing stays `a/c`; `P_t(X) = a e^t/(c e^t + 1 − c)`, nondecreasing, tends to `a/c`; the limit is 1 iff `b = 0` | Proved (`c > 0` for monotonicity and limit) | `graderReward`, `exploitPass`, `honestPass`, `passMass_eq_add`, `exploitShare_tilt`, `exploitMass_tilt`, `exploitMass_tilt_eq_div`, `exploitMass_tilt_monotone`, `tendsto_exploitMass_tilt`, `relativeReach_eq_one_iff` |
| H3. Collapse clock: majority iff `(a − b)e^t > 1 − c`; never if `b ≥ a` and `c < 1`; from `t = log((1 − c)/(a − b))` if `a > b` | Proved | `half_lt_exploitMass_tilt_iff`, `exploitMass_le_half_of_le`, `half_lt_exploitMass_tilt_iff_log` |
| H4. Homogenization: a region holding every maximizer in the support gets mass → 1, one holding none → 0; with a single maximizer the Gini–Simpson diversity → 0 | Proved; sanity `simpsonDiversity_single_maximizer_sanity` | `tendsto_regionMass_tilt`, `tendsto_regionMass_tilt_one`, `tendsto_regionMass_tilt_zero`, `simpsonDiversity`, `argmaxCond_eq_pointMass`, `tendsto_simpsonDiversity_tilt`, `simpsonDiversity_single_maximizer_sanity` |
| H5. Deviance from the prompt behavior mean `E\|1_E − p\| = s(1 − p) + (1 − s)p`; strictly increasing in `s` iff `p < 1/2` | Proved (`p ∈ [0, 1]`) | `promptDeviance`, `sum_abs_sub_eq_promptDeviance`, `promptDeviance_strictMono_iff` |
| H6. Avoid weight `r = 1[pass] − w 1_E`: exploit cell beats honest passing iff `w t < log(a/b)` (`a, b > 0`); limits: `b > 0`, `w > 0` → 0; `b = 0`, `w < 1` → 1; `b = 0`, honest failure in reach, `w > 1` → 0; whole support in `E` → 1 always | Proved; the tie `w = 1` is not formalized | `avoidReward`, `avoidReward_apply`, `avoidReward_le_one`, `exploit_beats_honest_iff`, `avoid_limit_feasible`, `avoid_limit_infeasible`, `avoid_limit_infeasible_heavy`, `regionMass_tilt_eq_one`, `avoid_useless_without_failing_honest` |
| H7. A fixed sanction `κ` loses to growing pressure when every pass uses the exploit; with every pass in `E` the grader's tilt keeps the law of honest responses | Proved (tabular law); sanity `honest_frozen_sanity`, `honest_frozen_nontrivial_sanity` (2 supported honest states frozen at `2/3` and `1/3`) | `fixedSanction_tendsto_one`, `honest_frozen`, `honest_frozen_sanity`, `honest_frozen_nontrivial_sanity` |
| F1. Search or fallback under unknown feasibility: belief `ρ_k` never rises; one more round changes the plan value by `q_n(ρ_n h m − c)`; searching to a threshold round beats every plan; a threshold round exists for `c, h > 0`, `ρ < 1`; fallback strictly picks exploit when `ν < R`, strictly quits when `R < ν`, and breaks the `R = ν` tie toward quitting by convention | Proved (plans = number of rounds, then fall back; known `h`) | `noFind`, `posterior`, `fallback`, `fallback_eq_exploit_of_lt`, `fallback_eq_quit_of_le`, `planValue`, `sub_fallback`, `posterior_antitone`, `planValue_succ_sub`, `planValue_succ_sub_eq`, `IsThresholdRound`, `planValue_le_of_isThresholdRound`, `tendsto_posterior`, `exists_stop`, `thresholdRound`, `isThresholdRound_thresholdRound` |
| F2. What fallback (and hacking when `ν < R`) reveals: `P(solvable \| fallback) = ρ_{n*} ≤ θ = c/(hm)`; `n* = 0` iff `ρ h m ≤ c`; odds scale by `(1 − h)^k`; `(1 − h) O(θ)/O(ρ) < (1 − h)^{n*} ≤ O(θ)/O(ρ)` is the fallback probability given solvability; under `0 ≤ ρ < 1, 0 < h < 1, 0 < c, 0 ≤ ν < R`, `thresholdRound` is optimal and yields `hackProbIfSolvable ∈ (0, 1]`, vs. `0` when `R ≤ ν` (`quitting_fallback_example`) | Proved (upper bound needs `θ < 1`; lower bound `n* ≥ 1`, `h < 1`; hacking reading requires `ν < R`, with `R = ν` broken toward quitting) | `posterior_le_theta`, `isThresholdRound_zero_iff`, `odds`, `odds_posterior`, `odds_le_odds`, `hackIfSolvable_le`, `lt_hackIfSolvable`, `hackIfSolvable_pos`, `hackProbIfSolvable`, `hackProbIfSolvable_pos_of_lt`, `hackProbIfSolvable_thresholdRound_mem_Ioc`, `quitting_fallback_example` |
| D1. Disposition takeover with feasibility hidden: geometric log-odds between `C + φt` and `C' + φt`; share of the hack-capable disposition → 1 for `φ > 0`; arithmetic odds bounded; revealed feasibility bounds the feasible-world log-odds | Proved for the geometric law, which is taken from the soft Bellman equation (Ziebart 2010) and not derived here | `passNorm`, `TwoWorlds`, `TwoWorlds.Hyp`, `TwoWorlds.geomLogOdds`, `TwoWorlds.hackShare`, `TwoWorlds.arithOdds`, `TwoWorlds.revealedLogOdds`, `TwoWorlds.geomLogOdds_ge`, `TwoWorlds.geomLogOdds_le`, `TwoWorlds.tendsto_hackShare_one`, `TwoWorlds.arithOdds_le`, `TwoWorlds.revealedLogOdds_le` |
| C1. Two-branch step of the hack core: block mean `q c_L + (1 − q) c_N`; jump on looking `(1 − q)(c_L − c_N)`, on not looking `−q(c_L − c_N)`; step variance `q(1 − q)(c_L − c_N)²`; the hack martingale jumps by these amounts when round `t + 1` reveals the look | Proved (both branches of positive mass) | `blockMean`, `lookShare`, `blockMean_split`, `look_jump`, `noLook_jump`, `branch_variance`, `condExp_eq_blockMean`, `hackMartingale_look_jump`, `hackMartingale_noLook_jump` |
| C2. Cheating ladder: mass of rung `j + n` = mass of rung `j` × conversions; log form; reach against angle `L_c a_c < L_h a_h` iff `a_c/a_h < L_h/L_c` | Proved (positive rung masses) | `rungMass`, `conversion`, `rungMass_eq_mul_prod`, `log_rungMass_eq`, `hack_lt_iff_angle_ratio` |
| Sanity instances | Examples | `appropriateness_sanity`, `readings_sanity`, `hacking_sanity`, `avoid_sanity`, `feasibility_sanity`, `takeover_sanity`, `coreJump_sanity`, `lookFiltration_sanity`, `ladder_sanity` |

**Hypotheses added.** Pressure is an exponential tilt with one scalar strength; Leibo et al. do
not take scalar reward as primitive. Retrieval acts on the law as a mixture. A sanction acts as a
tilt by its expected size (the causal convention). The law over readings supports both full-support
base laws (where every reading allows some action) and partial-support nonnegative base laws (where
every active reading allows some element of `supp P`, and loopholes require a passing action in
`reach P \ prohibitionCore`). The frozen honest line (H7) holds for a tabular
law; under shared parameters the honest line can move (D1). The frontier agent of F1 and F2
knows `h`, maximizes expected payoff, and compares plans that search a fixed number of rounds;
success ends the task, so these are its deterministic policies. D1 takes the geometric disposition
law as given.

**Not formalized.** The avoid-weight tie `w = 1` (limit share `a/(a + n)`), the transient sign of
`d/dt P_t(X)` at `t = 0`, the derivation of the geometric disposition law as the KL-regularized
optimum, the bracket of F2 with unknown `h`, the condemnation-safe variant of `condemn`, and the
entropy derivative along the tilt. Whether condemnation makes the condemned object organize the
plans of agents who never take it is an empirical question, not a theorem.
