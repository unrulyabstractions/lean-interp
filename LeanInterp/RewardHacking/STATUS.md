# Status: reward hacking and Goodhart's law

This folder formalizes seven papers on reward hacking. Every file builds with no placeholder
proofs and no new axioms. Status words: **proved** (a theorem that typechecks), **defined** (a
definition with no claim attached), **stated, open** (a named `Prop`, not proved), **out of
scope** (with the reason), **sanity check** (a concrete instance showing the hypotheses of a
theorem hold, or the claim is not vacuous).

Where a paper is informal or empirical, the Lean statement is our precise reading, and the
docstring says so.

Shared code: MDPs and occupancy measures come from `LeanInterp/Common/MDP.lean`.

## 1. Skalse, Howe, Krasheninnikov and Krueger (2022), *Defining and Characterizing Reward Hacking* (arXiv 2209.13085)

Files: `Hackability`, `Impossibility`, `FinitePolicySets`, `Skalse`, `SkalseSanity`, `SkalseMDPSanity`.

| Paper | Lean name | Status |
|---|---|---|
| Definition 1, hackable and unhackable | `Hackable`, `Unhackable` | defined |
| Trivial, equivalent | `Trivial`, `Equivalent` | defined |
| Definition 2, simplification `R₂ ⊴ R₁` | `IsSimplification`, `Refines` | defined |
| Unhackability is symmetric | `unhackable_symm` | proved |
| Trivial or equivalent pairs are unhackable | `unhackable_of_trivial`, `unhackable_of_equivalent` | proved |
| Simplification is a special case of unhackability | `IsSimplification.unhackable` | proved |
| Equivalent means unhackable plus equal ties (Theorem 1's last step) | `equivalent_iff_unhackable_and_eq` | proved |
| Footnote 4, `R₁ ⊴ R₂ ⊵ R₃` gives `R₁`, `R₃` unhackable | `unhackable_of_simplifications` | proved |
| Footnote 5, `R₁ ⊵ R₂ ⊴ R₃` need not | `not_unhackable_of_refinements_flip` | proved |
| `J_R(π) = ⟨R, F(π)⟩` (Section 4.1) | `policyValue_eq_functional` | proved |
| Theorem 1, in occupancy space (any real normed space, any affine hull) | `unhackable_nontrivial_equivalent`, strong form `unhackable_nontrivial_affine` | proved |
| Theorem 1 for a finite MDP | `theorem1_mdp` | proved, hypothesis: the occupancies contain a relatively open piece of their affine hull |
| Lemma 1, open policy sets have open occupancy sets (invariance of domain) | `AllPoliciesFillOpenPiece` | stated, open |
| Corollary 1, all stationary policies | `corollary1_mdp` | proved from `AllPoliciesFillOpenPiece` |
| Corollary 2, `ε`-suboptimal and `δ`-deterministic policies | none | out of scope: it applies Theorem 1 to two sets, each needing its own open-piece claim |
| Theorem 2, finite policy sets | `exists_unhackable_not_equivalent` | proved with a corrected hypothesis (see below) |
| Corollary 3, distinct values give a non-trivial simplification | `exists_simplification` | proved with a corrected hypothesis |
| Theorem 3, iff on `dim(Z₁ ∪ … ∪ Z_m)` | none | not formalized, and the printed dimension count is off by one (see below) |
| Section 5.3, Figure 5, infinite sets without open pieces | none | out of scope: two pictures with no stated claim |
| Sanity: hypotheses of Theorems 1 and 2 and Corollary 3 hold | `sanity_theorem1`, `hackable_on_ball`, `triangle_not_collinear`, `sanity_theorem2`, `sanity_corollary3` | sanity check |
| Sanity: the hypotheses of `theorem1_mdp` hold in a finite MDP (open piece, unhackable, non-trivial) | `oneStateMDP_allPoliciesFillOpenPiece`, `sanity_theorem1_mdp` | sanity check, in `SkalseMDPSanity` |

### Two corrections to the printed statements

**Theorem 2 and Corollary 3 are false for two policies (adversarial check: the claim stands).**
The paper's Theorem 2 reads: "For any MDP\R, any finite set of policies Π̂ containing at least
two π, π′ such that F(π) ≠ F(π′), and any reward function R₁, there is a non-trivial reward
function R₂ such that R₁ and R₂ are unhackable but not equivalent." The standing assumptions are
finite `S` and `A`, `|A| > 1`, all states reachable, and finite-mean rewards. We read the full
statement, Definition 1, the definitions of "equivalent" and "trivial", and the proof in
Appendix B.2. "At least two" allows a set of exactly two policies, and the paper says that
finite sets include the set of all deterministic policies, which has exactly two elements in
`oneStateMDP`. No hypothesis excludes the counterexample, so we keep the claim.

Take two such policies and `R₁` with `J₁(π) < J₁(π')`. A non-trivial `R₂` that is unhackable
with `R₁` must have `J₂(π) < J₂(π')`, so it is equivalent to `R₁`. No non-equivalent `R₂`
exists. The same happens for any finite set whose occupancies lie on a line. The proof counts
the trivial rewards as a subspace of dimension at most `|S||A| - 2`. The constant `c` in
"`F(π)·R = c` for all `π`" is free, so the rewards that are trivial on a finite set `X` form a
subspace of codimension `dim(affine hull of X)`, which is one for two points, and the path from
`R₁` to `-R₁` can cross it. The correct hypothesis is that `X` is not collinear.

Corollary 3 fails in the same MDP: `printed_corollary3_fails_in_mdp`. We read its hypothesis
"`J(π) ≠ J(π′)` for all `π, π′`" for distinct policies. Read for all pairs it is never met and
the corollary holds vacuously. The paper's proof reduces to Theorem 3, whose dimension count is
off by one (below).

* `equivalent_of_two_policies`: the general two-policy fact.
* `two_policies_counterexample`: occupancy space.
* `not_isSimplification_of_two`, `printed_corollary3_fails_in_mdp`: the same MDP and policy set,
  with a reward that separates the two policies: no non-trivial simplification exists.
* `printed_theorem2_fails_in_mdp`: a genuine finite MDP (`oneStateMDP`, one state, two
  actions, `γ = 1/2`) with `|A| = 2`, all states reachable, and the policy set
  `{always 0, always 1}`, whose occupancy vectors are `(2, 0)` and `(0, 2)`. It meets every
  printed hypothesis, and every non-trivial unhackable `R₂` is equivalent to `R₁`.

The Lean theorems `exists_unhackable_not_equivalent` and `exists_simplification` carry the
extra hypothesis `¬ Collinear ℝ X`, and our proof is a direct tilt argument rather than the
paper's path argument.

**Theorem 3.** The paper's `dim` counts linearly independent vectors of `F(Π̂)`. The occupancy
vectors lie in an affine hyperplane that misses the origin, so this exceeds the affine
dimension by one. With the printed convention, two policies give `0 ≤ 2 - 2`, so the theorem
promises a non-trivial simplification, but there is none. The criterion is right when `dim`
means the dimension of the span of differences of occupancy vectors. We have not formalized
Theorem 3.

## 2. Karwowski, Hayman, Bogdanov and Hjalmarsson (2023), *Goodhart's Law in Reinforcement Learning* (arXiv 2310.09144)

Files: `KarwowskiGeometry`, `KarwowskiAngle`, `KarwowskiStopping`, `KarwowskiRegularizer`, `KarwowskiPolytope`, `KarwowskiSanity`, `PolytopeSanity`, `KarwowskiMDPCounterexample`.

| Paper | Lean name | Status |
|---|---|---|
| Proposition 1, occupancy vectors form the polytope of deterministic ones | `OccupancyPolytopeClaim` | stated, open (rests on Puterman's flow theorem) |
| Optimal policies can be deterministic, given Proposition 1 | `exists_deterministic_optimal` | proved from `OccupancyPolytopeClaim` |
| Proposition 1 in a real MDP | `oneStateMDP_polytopeClaim`, `sanity_deterministic_optimal` | sanity check |
| Proposition 2, projected angle `0` iff the rewards order `X` alike | `projectedAngle`, `equivalent_of_projectedAngle_eq_zero`, `projectedAngle_eq_zero_of_equivalent` | proved, with corrections (see below) |
| Theorem 1, a loser exists iff the step lies in the angle cone | `exists_reward_decreasing_iff` | proved for `θ ≤ π/2` |
| Theorem 1 for `θ > π/2` | `karwowski_theorem1_fails_in_mdp` (finite MDP, every `θ ∈ (π/2, π]`), `theorem1_fails_above_half_pi` (line `ℝ`) | counterexample in an actual MDP |
| Slope criterion for a safe step | `exists_losing_reward_iff`, `no_loser_of_slope_ge` | proved |
| Early stopping rule: return rises before the stop index, Goodhart is possible from it | `return_mono_before_stop`, `goodhart_possible_from_stop` | proved |
| Corollary 1, the stop index maximizes the worst case | `StopMaximizesWorstCase` | stated, open (over `normalizedRewards`; an earlier version without the norm was vacuous and was fixed) |
| Proposition 3, slopes of steepest ascent decrease | `steepest_slope_antitone`, `steepest_slope_antitone_needs_ascent` | proved with an added hypothesis `0 ≤ ⟪t₀, R⟫`; the hypothesis is needed (counterexample on the segment `[0, 1]`) |
| Proposition 4, worst-case value of a step is the regularized objective | `worstCase_eq_objective`, `isLeast_inner_rewardCone` | proved for `θ < π/2`; the closed form per step, not the paper's iff between worst-case and objective maximizers |
| Proposition 4, local maximum claim | none | not formalized |
| Proposition 5 | none | not formalized, the paper's proof is informal |
| Definitions 3 and 4, MCE and Boltzmann policies | none | out of scope |
| Sanity: Theorem 1, Proposition 2, Proposition 4, stopping | `sanity_karwowski_theorem1`, `sanity_prop2`, `sanity_prop4`, `sanity_stopping` | sanity check |

### Corrections to the printed statements

* Theorem 1 is false for `θ > π/2` (adversarial check: claim stands). The paper states it for `θ ∈ [0, π]`, with `Mτ` the projection onto `span Ω`. `karwowski_theorem1_fails_in_mdp` builds the counterexample in `oneStateMDP` with `Ω` its occupancy set, `Mτ` the projection onto `span Ω` (which is the identity there, `occupancyProjection_eq_self`), policies `always 0`, `always 1`, the unit proxy along their occupancy difference, and any `θ ∈ (π/2, π]`: a losing reward exists and the printed inequality `1 < sin θ` is false. The line example `theorem1_fails_above_half_pi` stays as the minimal case. Not formalized: if `Mτ` projects onto the direction space of the affine hull, this example applies at `θ = π` only.
* Proposition 1 needs an affine subspace, not a linear one.
* Proposition 2 projects onto the direction space (span of differences) and needs non-constant rewards.
* Proposition 3 needs `0 ≤ ⟪t₀, R⟫`: without it, steepest ascent from the maximum of the segment `[0, 1]` first descends and then ascends (`steepest_slope_antitone_needs_ascent`). The paper does not say steps must ascend, so the printed statement is false if steepest ascent may step downhill from an optimum. The method it cites (Denel et al.) would stop there, and the paper's proof silently assumes the first step ascends. We read the hypothesis as that unstated assumption made explicit, not as a paper error.
* Proposition 4's formula needs `α + θ ≤ π`.
* Corollary 1's worst-case claim is unproved and depends on the origin. We did not check a planar counterexample inside an MDP, so we leave it open.

## 3. Zhuang and Hadfield-Menell (2020), *Consequences of Misaligned AI* (arXiv 2102.03896)

File: `Zhuang`.

| Paper | Lean name | Status |
|---|---|---|
| Model: state space `{C s ≤ 0, s_k ≥ b_k}`, proxy on `J < L` attributes, complete optimization | `State`, `StrictIncr`, `feasible`, `Proxy`, `LimsupComplete`, `LimComplete` | defined |
| `u`-costly optimization | `UCostlyLiminf`, `UCostlyLim`, `UCostly` | defined |
| Theorem 1, a limit point has every unmentioned attribute at its lower bound | `theorem1_unmentioned_at_bound` | proved |
| Theorem 2, forward direction: compact upper-level sets make optimization `u`-costly once `b_k` is low enough | `theorem2_forward` | proved |
| Theorem 2, converse | `Theorem2Converse` | stated, open |
| Section 2.2 recommender example | `exampleC`, `exampleU`, `example_theorem2`, `example_theorem1` | sanity check, with an exponential constraint |
| Section 2.2 constraint `Σ sᵢ² - 100` is not strictly increasing | `sumSquares_not_strictIncr` | proved |

Notes on the paper. The recommender example's constraint is not increasing in each attribute, so
it breaks the paper's own standing assumption. The paper's proof of the forward direction picks
`ε, δ` from a maximizer that itself depends on `b_k`, which is circular. Our proof takes the
threshold `B` from a compact set that does not depend on `b_k`. The proxy must mention at
least one attribute (`Proxy.nonempty`), a hypothesis the paper uses silently. Propositions 1 to
5 (sufficient conditions for compactness, and the interactive remedies) are not formalized.

## 4. Laidlaw, Singhal and Dragan (2024), *Correlated Proxies* (arXiv 2403.03185)

Files: `Laidlaw`, `LaidlawSanity`, `LaidlawMDPSanity`, and the bridge `Bridges/RewardHackingOccupancy`.

| Paper | Lean name | Status |
|---|---|---|
| Definition 4.1, `r`-correlated proxy | `IsCorrelatedProxy` | defined |
| Definition 4.2, reward hacking: an `r`-correlated proxy, a proxy maximizer with true return below the reference | `IsRewardHacking` (now includes `∃ r, IsCorrelatedProxy …`), `sanity_rewardHacking` | defined; the earlier version omitted the correlation requirement |
| Chi-squared divergence equals `E[μπ/μref] - 1` | `chiSq_eq_sum_div_sub_one` | proved |
| Cauchy-Schwarz step | `sq_sum_le_chiSq` | proved |
| Theorem 5.1 | `theorem5_1` | proved |
| Theorem 5.1 for policies of a finite MDP | `theorem5_1_mdp` | proved |
| Sanity: `theorem5_1_mdp` on a one-state, four-action MDP, `r = 3/5`, divergence `1`, bound `-1/3 ≤ 1` | `sanity_theorem5_1_mdp`, `sanity_theorem5_1_mdp_bound` | sanity check, in `LaidlawMDPSanity` |
| Lemma A.6, A.7, Theorem A.5 | none | not formalized |
| Sanity: a `3/5`-correlated proxy with numbers | `sanity_correlated`, `sanity_theorem5_1` | sanity check |

## 5. Manheim and Garrabrant (2018), *Categorizing Variants of Goodhart's Law* (arXiv 1803.04585)

Files: `Goodhart`, `GoodhartSanity`.

The paper is informal and states no theorems. Every definition below is our precise reading of
its prose. We formalize only what has a precise reading. We do not formalize the sub-variants
(cobra effects, the kinds of adversarial misalignment), nor the claims that these effects occur
in practice.

| Paper | Lean name | Status |
|---|---|---|
| Regressional Goodhart: the winner of a noisy proxy is worse than it looks | `winners_curse_le`, `winners_curse_lt` | proved, our reading: expected true value of the proxy winner is at most, and under a stated non-degeneracy hypothesis strictly below, its expected proxy score, for independent mean-zero noise |
| Extremal Goodhart | `ExtremalGoodhart` | defined, our reading |
| Causal Goodhart | `CausalModel`, `condGoal`, `doGoal`, `CausalModel.ProxyIdle`, `doGoal_eq_of_idle` | defined; one lemma proved: do on an idle proxy leaves the goal unchanged |
| Adversarial Goodhart | `AdversarialGame`, `AdversarialGame.payoff`, `AdversarialGame.IsBestResponse`, `AdversarialGoodhart` | defined, one round |
| Sanity instances, one per variant | in `GoodhartSanity` | sanity check |

The causal part is not linked to the repository's Geiger causal models. The adversarial part is
a one-round best response, not a dynamic game.

## 6. Everitt, Hutter, Kumar and Krakovna (2021), *Reward Tampering Problems and Solutions in Reinforcement Learning: A Causal Influence Diagram Perspective* (arXiv 1908.04734)

Files: `RewardTampering`, `RewardTamperingPaths`, `RewardTamperingExample`.

The paper's incentive claims are informal and have no numbered theorems.

| Paper | Lean name | Status |
|---|---|---|
| Causal influence diagram (nodes: decision, chance, utility) | `CID`, `NodeKind`, `Policy` | defined |
| A CID and a policy give a Geiger causal model | `CID.model`, `CID.model_isAcyclic`, `CID.solutions_model` | proved: the model is acyclic and has exactly one solution |
| Expected utility and optimal policy | `CID.expectedUtility`, `CID.IsOptimal` | defined |
| Graphical criterion, no path from a decision to a utility gives no incentive (the necessary direction) | `expectedUtility_eq_of_no_path`, `no_instrumental_goal_of_no_path` | proved, with Geiger's hard interventions |
| Reward tampering with a standard learner: every optimal policy tampers | `standard_optimal_tampers` | proved on a small CID with numbers |
| Current-RF optimization: every optimal policy works | `currentRF_optimal_works` | proved on the same CID |
| Instrumental control incentive for the current-RF agent | `currentRF_no_goal_to_set_Th2` | proved for the example only |
| The path-exists direction of the criterion | none | false in general; the Paths file says so |
| TI-considering agents, uninfluenceable learning, sensory modification, gridworld unrolling | none | out of scope |

Policies are deterministic, with randomness only in the noise variable.

## 7. Gao, Schulman and Hilton (2022), *Scaling Laws for Reward Model Overoptimization* (arXiv 2210.10760)

File: `Scaling`. **The functional forms are empirical fits of the paper, not theorems.** We
prove only elementary properties of the fitted curves.

| Paper | Lean name | Status |
|---|---|---|
| Best-of-`n` gold score `d (α - β d)` | `bonGold` | defined, empirical fit |
| RL gold score `d (α - β log d)` | `rlGold` | defined, empirical fit |
| `KL_bon = log n - (n - 1) / n` and `d = √KL` | `klBon`, `bonDist` | defined; paper's closed form |
| Unique maximizer of the best-of-`n` fit, at `d = α / (2β)` | `bonGold_le_max`, `bonGold_eq_max_iff` | proved |
| Rises, then falls, then diverges to `-∞` | `bonGold_strictMonoOn`, `bonGold_strictAntiOn`, `bonGold_tendsto_atBot` | proved |
| Slope `α` at the origin | `hasDerivAt_bonGold_zero` | proved |
| Smaller `β` gives a higher and later peak | `bonMax_antitone_beta`, `bonPeak_antitone_beta` | proved |
| Unique maximizer of the RL fit, at `d = exp(α/β - 1)` | `rlGold_le_max`, `rlGold_eq_max_iff` | proved |
| RL fit rises then falls, diverges to `-∞` | `rlGold_strictMonoOn`, `rlGold_strictAntiOn`, `rlGold_tendsto_atBot` | proved |
| `KL_bon` is `0` at `n = 1`, increasing, unbounded | `klBon_one`, `klBon_strictMonoOn`, `klBon_tendsto_atTop` | proved |

The paper says it could not fit the proxy score, so we state no proxy form.

## Shared code and bridges

MDP code is `Common/MDP.lean`. KL code is `Common/Information.lean`. `Bridges/RewardHackingOccupancy.lean` links Laidlaw's measures to the shared MDP. We prove no link between the chi-squared regularizer and the KL regularizer of `RLForLLM`, and we call it an analogy.
