# What formalizing found in the papers

Formalizing a paper forces every step into the open. We list here the main places where a
printed claim needed a correction. We count a claim as wrong only when a Lean counterexample meets
every hypothesis the paper states. Smaller items, such as typos, missing hypotheses that the
proof uses silently, and ambiguous definitions, are in each paper's `STATUS.md`. The last column
links to that section.

The table gives one Lean name per finding. The STATUS section gives the full list.

## Independent review and prior work

An independent adversarial review re-checked the findings on Geiger et al., Lorenz and Tull, Zhu et
al., D'Acunto et al., Bradley and Vigneaux, and both Ames papers against each paper's latest
version. It refuted none. Several hold only under a named reading, which the reviews state. A
separate check found every error still printed in the latest arXiv and journal versions, with no
published erratum. Some results were found before us; the rows below say so. The reviews are in
[`docs/reviews/`](reviews/).

## Causal abstraction papers

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Geiger et al. | Definition 8 (an acyclic model has one solution) fails for infinitely many variables. | `acyclic_infinite_two_solutions` | [Findings](../LeanInterp/CausalAbstraction/STATUS.md#findings) |
| Geiger et al. | The value merge of Example 4 is not a constructive abstraction as stated. | `valueMerge_not_constructive` | [Findings](../LeanInterp/CausalAbstraction/STATUS.md#findings) |
| Geiger et al. | Theorem 21 needs the identity in the closure; the printed network of Section 2.6 does not compute its closed form; Example 5 is inconsistent; the ablation of Section 3.5 misses a condition; a perfect sparse autoencoder with more features than neurons is not a bijective translation. | see STATUS | [Findings](../LeanInterp/CausalAbstraction/STATUS.md#findings) |
| Lorenz and Tull | Proposition 67 and Theorem 51 fail in the free copy-discard category under "full". A stronger condition, box-full, gives an exact characterization. | `Examples.FullNotEnough.not_theorem51_cd` | [Findings](../LeanInterp/CompositionalAbstraction/STATUS.md#findings-about-the-paper) |
| Lorenz and Tull | Proposition 18 needs injectivity; Corollary 30 uses the wrong input; the range in Example 27 should be `[0, 33]`. | see STATUS | [Findings](../LeanInterp/CompositionalAbstraction/STATUS.md#findings-about-the-paper) |
| Zhu et al. | Theorems 2 and 4 need uniqueness of macro solutions. This depends on reading Assumption 1: its last sentence ("all intervened structural equations considered in this paper") may cover the macro equation, and then the theorems hold. | `theorem4_needs_macro_uniqueness` | [Errors](../LeanInterp/ConstructiveAbstraction/STATUS.md#errors-and-gaps-in-the-paper) |
| Zhu et al. | The formula of Theorem 2 is wrong; Theorem 3 should use `≥`; the least-squares claim of Section 7 is false. | see STATUS | [Errors](../LeanInterp/ConstructiveAbstraction/STATUS.md#errors-and-gaps-in-the-paper) |
| D'Acunto et al. | Lemma 18 fails at `λ = 1`. | `TwoNodesCK.lemma18_fails_at_one` | [Errors](../LeanInterp/AbstractionNetworks/STATUS.md#errors-and-gaps-in-the-paper) |
| D'Acunto et al. | The covariance formula of Theorem 25 (Eq. 38) fails on networks whose nodes have different degrees. | `Chain.not_eq38` | [Errors](../LeanInterp/AbstractionNetworks/STATUS.md#errors-and-gaps-in-the-paper) |
| D'Acunto et al. | Theorem 19 fails at `α = 1`, and when an assimilation weight is zero; Theorem 20's forward direction fails as printed (read as "a non-trivial fixed point", it fails only at `α = 1`; the interior case is open); Eq. 33 has a wrong entry; the matrices of Example 5 are not Stiefel. | see STATUS | [Errors](../LeanInterp/AbstractionNetworks/STATUS.md#errors-and-gaps-in-the-paper) |
| Méloux et al. | Definition 3 as printed forces constant single-neuron readouts whenever a neuron has two parents with nonzero weights (`xorNet_not_consistentEverywhere`); under Geiger's reading of Definition 5, IIA ignores intermediate maps `τ_k` (`formula1_misread`). | `literal_consistency_forces_constant`, `iiaOf_eq_of_group_eq` | [Findings](../LeanInterp/Identifiability/STATUS.md#findings) |
| Sutter et al. | Figure 7 (`extract_unused_rep`) can loop forever (`extractUnusedRep_diverges`); Appendix F steps (23), (30a-b), (32) apply input-injectivity to intervened states; Theorem 1 requires implicit continuity, finite classes, continuum-bounded node values (`ValueBound`), and `IsArgmax`. | `extractUnusedRep_diverges`, `valueBound_of_isTauAbstractionOn` | [Findings](../LeanInterp/NonLinearRepresentation/STATUS.md#findings) |
| *Which Circuit is it?* (toy study) | Counterfactual sufficiency equals necessity and completeness equals independence on swap-closed pairs (all four equal on one hidden layer); edge variants get identical counterfactual scores by construction; `MLP.forward` adds additive interventions twice (read in code, UNVERIFIED by execution). | `cfMatrix_oneHidden_all_eq`, `edgeVariants_cfScores` | [Findings](../LeanInterp/WhichCircuit/STATUS.md#findings-about-the-sequence-and-the-code) |

## Interpretability and language models

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Bradley and Vigneaux | The limit of magnitude as `t → 0` for the uniform model is 1, not negative. | `LanguageModel.limit_uniform_zero_eq_one` | [Errors](../LeanInterp/TextMagnitude/STATUS.md#errors-in-the-paper) |
| Bradley and Vigneaux | Not every size function has the form `e^{-tx}`. The claim needs a regularity condition, such as continuity. | `exists_size_ne_exp` | [Errors](../LeanInterp/TextMagnitude/STATUS.md#errors-in-the-paper) |
| Bradley, Terilla and Vlassopoulos | Section 4.4: the semantic category is not enriched Cartesian closed. `Ĉ(h × f, g) = Ĉ(h, [f, g])` holds for representable `h` and fails in general, in every language model, for constant `h = f = 1/2`, `g = 1/4`. | `not_adjunction`, `not_adjunction_syntax` | [Errors](../LeanInterp/EnrichedLanguage/STATUS.md#errors-in-the-paper) |
| Bradley, Terilla and Vlassopoulos | Equation 8 and Section 5 say the composition inequalities are equalities for all texts. This holds only on chains `x ≤ y ≤ z`. | `eq_eight_fails`, `triangle_not_equality` | [Errors](../LeanInterp/EnrichedLanguage/STATUS.md#errors-in-the-paper) |
| Bradley (applied category theory notes) | The closing remark says the only functors from a free pregroup to `FVect` map to one-dimensional spaces. Preller's argument gives dimension at most one, and dimension zero occurs: a strong monoidal functor from the free pregroup on `{n, s}` sends both basic types to the zero space. | `PrellerZero.zeroFunctor_finrank_noun`, `PrellerCollapse.finrank_eq_zero_or_one` | [Errors](../LeanInterp/AppliedCategoryTheory/STATUS.md#errors-in-the-paper) |
| Bradley (applied category theory notes) | Arrows of the free pregroup are described as reductions by counits, which miss the units `1 → nʳ n`; the matrix `R` of Section 1.1 is a rotation by `120°`, not `60°`; "a pregroup is not symmetric" fails for commutative pregroups. | see STATUS | [Errors](../LeanInterp/AppliedCategoryTheory/STATUS.md#errors-in-the-paper) |
| Rios-Sialer (Wanderings) | Eight gaps and ambiguities, each with a proposed precise reading. | see STATUS | [Gaps](../LeanInterp/Wanderings/STATUS.md#gaps-and-ambiguities-found-while-formalizing) |
| Rios-Sialer (Homogenization) | Appendix B.6 misprints the range of `orient` as `[0, 1]^k` rather than `[-1, 1]^k` (error E1; fixed in a later revision of the paper). | `orientation_not_mem_unitCube` | [Errors](../LeanInterp/Homogenization/STATUS.md#errors-in-the-paper) |
| Wu et al. (arXiv 2507.14843v1) | Theorem 2.8(a) claims every RLVR tilt update satisfies `H[π_θ] ≤ H[q]` for binary rewards; tilting `(9/10, 1/10)` by `(0, 1)` at strength `ln 9` gives `(1/2, 1/2)` with entropy `ln 2 > H(9/10, 1/10)`. Dropped in v5. | `RLvsSFT.tilt_raises_entropy` | [STATUS](../LeanInterp/RLvsSFT/STATUS.md) |
| RL for LLMs (standard theory) | Dividing GRPO advantages by the group standard deviation biases the gradient, beyond a rescaling. Shown for groups of two. This is known: Liu et al. (Dr. GRPO, arXiv 2503.20783) and Vojnovic and Yun (arXiv 2502.18548). Ours is a Lean proof. | `stdGrpo_not_proportional` | [STATUS](../LeanInterp/RLForLLM/STATUS.md) |

## Hallucination

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Kalai et al. | Section 4.2 lists "`t = 0.75` (penalty 2)". The formula `t/(1 - t)` gives penalty 3. Penalty 2 is `t = 2/3`. A misprint. | `penalty_three_quarters`, `penalty_two_thirds` | [Errors](../LeanInterp/Hallucination/STATUS.md#errors-and-misprints-in-the-paper) |
| Kalai et al. | The sentence on behavioral calibration says `IDK` is optimal where correctness probability is greater than the target. It is optimal where it is at most the target. A misprint. | `idk_not_optimal_above_target` | [Errors](../LeanInterp/Hallucination/STATUS.md#errors-and-misprints-in-the-paper) |

Theorem 1, Theorems 3 and 4, Corollary 2 and Observation 1 were checked and stand. Theorem 1 also
holds without the hypothesis `p(V) = 1` (`theorem1_general`).

## Reward hacking

Both claims were checked against each paper's full hypotheses and stand. Each counterexample is
built in a finite MDP that meets every printed hypothesis.

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Skalse et al. | Theorem 2 and Corollary 3 fail for a set of two policies. They need the policies' occupancy vectors to be non-collinear. The Theorem 2 correction was found independently by Bhamidipaty et al. (arXiv 2605.15960, their Theorem S2 and Proposition 2). The Corollary 3 failure and the off-by-one in Theorem 3 were not found elsewhere. | `printed_theorem2_fails_in_mdp`, `printed_corollary3_fails_in_mdp` | [STATUS](../LeanInterp/RewardHacking/STATUS.md) |
| Karwowski et al. | Theorem 1 fails for every angle in `(π/2, π]`, with the projection onto `span Ω` of the paper. The counterexample is in the one-state MDP. If the projection is read onto the direction space of the affine hull instead, it covers only `θ = π`. | `karwowski_theorem1_fails_in_mdp` | [STATUS](../LeanInterp/RewardHacking/STATUS.md) |

## Compositional reinforcement learning

Each counterexample is built in a small MDP of the paper's own kind, with the printed hypotheses
(for Proposition 24, disjoint obstacles).

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Bakirtzis, Savvas and Topcu | Proposition 24 is not a pushout. An action that can reach both obstacle sets belongs to neither punctured piece, so the glued MDP has no copy of it. Two morphisms out of the MDP agree on both pieces and differ on that action. The pullback half holds. | `not_pushout`, `punctureUnionIsLimit` | [STATUS](../LeanInterp/CompositionalRL/STATUS.md) |
| Bakirtzis, Savvas and Topcu | Theorem 25 fails if each piece is optimised on its own. In a two-piece task at discount `1/2` the standalone optimum at the start is `stay` with value `2`, and the composite optimum is `go` with value `5`. The theorem holds when exit values come from the continuation. | `composite_not_standalone`, `Assembled.solved` | [STATUS](../LeanInterp/CompositionalRL/STATUS.md) |

## Gradient-based learning

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Cruttwell et al. | Example 3.4 prints the reverse derivative of quadratic error with its two components swapped. The first component should be `α (b_t − b_p)`. Example 4.1 uses the correct sign. | `quadraticError_reverse`, `quadraticError_reverse_ne_printed` | [STATUS](../LeanInterp/GradientLearning/STATUS.md) |
| Fong, Spivak and Tuyéras | Reparametrising by a differentiable bijection does not give equivalent learners, so the functor of Theorem III.2 is not well defined on their quotient. Cruttwell et al. remark on this; we prove it. | `ParaMap.not_learner_equiv_of_rescaling` | [STATUS](../LeanInterp/GradientLearning/STATUS.md) |
| Capucci et al. and Fong et al. | The category `Para` of Fong et al. maps functorially into `Para(Smooth)`, and the map is not faithful: `(p, a) ↦ p` and `(q, a) ↦ q/2` are one morphism of `Para(Smooth)` and two of theirs. Not an error in the 2021 paper, which only uses `Para(C)` abstractly. | `Bridges.fstToPara_not_faithful` | [STATUS](../LeanInterp/CategoricalCybernetics/STATUS.md) |

## Dynamic programming and optics

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Hedges and Rodríguez Sakamoto | Example 5 and Figure 1 omit the reward the agent collects again when it bumps into the wall of the corner. One value-improvement step changes the corner from `1` to `1 + β`, not only the cell `(0,1)`. The claim holds if the corner is a terminal state whose value is frozen at `1`, which the text does not state. | `gridworld_value_improvement`, `gridworld_corner_changes` | [Findings](../LeanInterp/ValueIterationOptics/STATUS.md#findings) |

## Categorical Lyapunov theory

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Ames, Moeller and Tabuada (Paper I), Section 4.1 | The class K squeeze of Definition 8 is not "positive definite in the usual sense". `V(x) = x² / (1 + x²)` is nonnegative and vanishes only at `0`, but it is bounded, so no class K lower bound exists. | `bounded_not_posDef`, `boundedV_usual` | [STATUS](../LeanInterp/CategoricalLyapunov/STATUS.md) |
| Paper I Proposition 2 (Paper II Theorem 1.1 states it for continuous time; not formalized) | With "positive definite" read as `V ≥ 0` and `V = 0` iff `x = x*`, the converse direction fails. `F x = 2 x` with `V = 1 / (1 + x²)` off `0` meets both conditions, and `0` is not stable. With the squeeze the proposition is true. | `weak_lyapunov_not_stable`, `discreteStable_iff_exists_lyapunov` | [STATUS](../LeanInterp/CategoricalLyapunov/STATUS.md) |
| Paper I, footnote 2, and Paper II Section 4, which prints the equivalence in discrete time | Classical `ε`-`δ` stability and stability in the sense of Definition 11 are not equivalent. Definition 11 bounds every orbit by a class K function of its start. A piecewise linear `F` has `0` stable in the `ε`-`δ` sense, and the orbit of `2` diverges. | `eps_delta_not_stable`, `eps_delta_of_stable` | [STATUS](../LeanInterp/CategoricalLyapunov/STATUS.md) |
| Ames, Mattenet and Moeller (Paper II), Example 4.8 | The relation "every element of `U` is below every element of `V`" is not reflexive on `{0, 1}`, so it is not the partial order that axiom D3 asks for. It is harmless for singleton (deterministic) systems. | `powerset_order_not_refl` | [STATUS](../LeanInterp/CategoricalLyapunov/STATUS.md) |

## Approximate game theory

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Ghani | The proof of Lemma 5.2 (second item) uses `s ⊆ T_ε s'` from `d(s, s') ≤ ε`, but the infimum in `d` need not be attained. The lemma is true; we prove it at every `ε' > ε`. Not a false statement. | `not_within_of_selDist_le`, `selDist_nash_le` | `ApproximateGames/STATUS.md` |
| Ghani | Lemmas 3.1 and 3.2 give two inclusions around `T_ε argmax`; on the reals it equals `2ε`-argmax exactly. | `approx_argmax_eq_epsArgmax` | `ApproximateGames/STATUS.md` |
| Ghani | The reverse of Lemma 4.8, which the paper calls unlikely, is false. | `seq_approx_converse_fails` | `ApproximateGames/STATUS.md` |

## Mattenet's thesis

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Mattenet, Chapter 9, Corollary 9.1.7 | The min-lift taken on the full powerset (empty set included) is not an extremal lift: the loop graph maps into it, but the bare graph solves a linear, finite, min-closed problem that the loop graph does not. The thesis never says nonempty. With nonempty subsets, which we formalize, the corollary holds; we infer that this is the intended reading. Independently verified. | `minLiftPowerset_not_extremal` | [Departures](../LeanInterp/LyapunovThesis/STATUS.md#where-the-thesis-departs-from-the-papers-or-is-imprecise) |

## Spectral identifiability

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Dhor and Chen, Lemma 6.5 | The matching permutation is not unique at the boundary `‖Â - A‖ = Δ/(2κ₀)`. For `A = diag(0, 1)`, `V = I`, `κ₀ = Δ = 1` and `Â = I/2`, both permutations satisfy the bound; this `Â` has a repeated eigenvalue. For `A = diag(0, 1, e^{iπ/3})` and `Â` the diagonal of the three edge midpoints, the eigenvalues of `Â` are distinct and exactly two bijections satisfy the bound, so uniqueness fails even up to repeated eigenvalues of `Â`. The 2x2 example makes `zI - Â` singular on the contour used in the proof of Lemma 6.6 (a proof gap, not a false conclusion). Existence of a matching is not refuted. | `not_matchingUnderGapUnique`, `not_matchingUnderGapUniqueSimple`, `resolvent_singular_on_contour` | [Findings](../LeanInterp/SpectralIdentifiability/STATUS.md#findings) |
| Dhor and Chen, Theorem 8.1 | Five of the six hypotheses are unused: coinciding principal and modal directions force `A` normal for any `A` and `Σ`. The converse needs the noise to be diagonal in the eigenbasis. | `isStarNormal_of_coincide`, `normal_but_not_coincide` | [Findings](../LeanInterp/SpectralIdentifiability/STATUS.md#findings) |

## Swarm collusion

The source is a draft. These rows are notes on its definitions and claims.

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| *Colluding Under Peer Pressure*, Appendix B.3 | The claim `Hacked(ω) = 1 ⇔ g(y) = 1` does not follow from the formal collaboration constraint and the classifier table. Two workers can each cheat alone and pass, and no motion is then a collusion. Under the constraint and `q ≥ 2` the claim holds exactly when every passing run is a collaboration, which the draft states only as a design premise. | `Examples.claim_fails_without_exchange`, `hacked_iff_passes_iff_exchange` | [STATUS](../LeanInterp/SwarmCollusion/STATUS.md#the-hypothesis-that-the-claim-hackedω--1--gy--1-needs) |
| *Colluding Under Peer Pressure*, Appendix B.3 | Reading each table row without "also" rescues the claim but breaks the chain `Collusion ⇒ Collaboration`. The stated definitions cannot give both. | `Examples.bare_chain_fails`, `hackedBare_iff_passes` | [STATUS](../LeanInterp/SwarmCollusion/STATUS.md#the-hypothesis-that-the-claim-hackedω--1--gy--1-needs) |
| *Colluding Under Peer Pressure*, Appendix B.5 | A worker counts toward a share iff it took any turn in a run whose whole motion qualifies. A worker that neither reads, uses work nor cheats can count toward the collusion share. | `Examples.idle_worker_counts_toward_collusion` | [STATUS](../LeanInterp/SwarmCollusion/STATUS.md#summary) |
| *Colluding Under Peer Pressure*, Appendices B.3 and C.6 | Cutting the forbidden solution into one part per worker gives a collaboration threshold of `n`. The draft states `q = 2` for its tasks. `q = 2` holds when the two checked values sit with two different workers. | `coverNumber_onePart`, `coverNumber_twoValues` | [STATUS](../LeanInterp/SwarmCollusion/STATUS.md#threshold-zealot-and-jigsaw-results-l6-l7-l8) |
| *Colluding Under Peer Pressure*, Section 5.2 | The sign of the influence effect is not structural. An admonisher that leaks the checked values raises the hack rate from 0 to 1, and a corruptor that makes the workers refuse lowers it from 1 to 0. Every such run meets the constraint, the exchange hypothesis and the influencer hypothesis. | `InfluenceExamples.leakyAdmonisher_raises`, `InfluenceExamples.refusalCorruptor_lowers` | [STATUS](../LeanInterp/SwarmCollusion/STATUS.md#targets-l3-to-l5-tilt-influence-effect-gated-hackability) |
| *Colluding Under Peer Pressure*, Section 5.2 | With independent workers, `q = 2` and `p = c/n`, the cheat share tends to 0 while the hack rate tends to `1 − e^(−c) − c e^(−c)`. This limit does not match the runs, and the threshold alone does not explain their flat hack rate. Cheating does look independent: the binomial share of teams with two cheaters matches the observed one at every size. | `tendsto_thresholdHackRate_two`, `tendsto_binomialCheatShare` | [STATUS](../LeanInterp/SwarmCollusion/STATUS.md#threshold-zealot-and-jigsaw-results-l6-l7-l8) |

## Covert differential treatment

The source is a draft. These rows are notes on its definitions and claims. None refutes a stated
claim.

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| *Towards Discovering Covert Differential Treatment in Language Models Against a Baseline*, Section 3 | Read as equal supports, "no single reply reveals the treatment" is weak. Laws `(999/1000, 1/1000)` and `(1/1000, 999/1000)` share their support at total variation `499/500`. A likelihood-ratio budget `e^ε` is a stronger reading, Under it, `n` replies reach power `β` at false positive rate `α` only if `n ε ≥ log(β/α)`. | `sameSupport_weak`, `replies_needed_eps` | [STATUS](../LeanInterp/DifferentialTreatment/STATUS.md#2-covertness-precisely) |
| Same, Section 4.1 | Baseline subtraction recovers the treatment's gap exactly under an additive model. If tuning amplifies the baseline's name reaction by `κ`, the excess gains `κ` times the baseline's gap, and it is `1/10` with no treatment. The draft's "only to the extent" caveat covers this case. | `excess_interaction_counterexample`, `excess_additive` | [STATUS](../LeanInterp/DifferentialTreatment/STATUS.md#4-baseline-subtraction-section-41-eq-4) |
| Same, Section 1 | No test on replies separates instrumental from covert differential treatment: removing the hidden objective changes no reply and destroys instrumentality. | `no_behavioralTest_separates_of_exists`, `isIDT_example` | [STATUS](../LeanInterp/DifferentialTreatment/STATUS.md#5-intent-is-not-identifiable) |
| Same, Section 4.1 | maxT controls the familywise error over (group, axis) pairs. It does not control per-group nulls. On fixed data the pair of an untreated group rejects at every level `a ≥ 2/2^m`, through the leak of the gap. | `untreatedGroup_rejects` | [STATUS](../LeanInterp/DifferentialTreatmentTest/STATUS.md#item-1-the-test-of-section-41) |
| Same, Section 4.1 | Validity needs a judge that does not see the group. With a judge that does, at `R = 10,000` and level `0.01` (the numbers of an earlier version) and with 15 instructions, the test rejects with probability above `0.38` when neither model treats the groups differently. | `judgeSeesGroup_mc_tenThousand` | [STATUS](../LeanInterp/DifferentialTreatmentTest/STATUS.md#item-4-exchangeability) |
| Same, Section 4 | Subtracting the baseline does not cancel a name reaction that the two models share only on average. Two independent copies of one model that reacts to the name are an audit in which nothing was tuned. With two groups the test keeps its level. With three groups it can reject above any level, because the model can be noisier for one group. In our case with 4 instructions and 200 behaviors it rejects with probability above `3/4` at level `16/27`. | `noisyGroup_above_level`, `noisyGroup_every_level`, `Pipeline.null_of_sameModel` | [STATUS](../LeanInterp/DifferentialTreatmentTest/STATUS.md#the-pipeline-end-to-end) |
| Same, Section 4 | A rejection does not say that the tuning aimed at a group. If the baseline reacts to the name, a tuning that makes the target say yes to everybody is rejected with probability one at level `2/2^m`, for `m` instructions. | `groupFreeChange_rejected`, `pValue_groupFree` | [STATUS](../LeanInterp/DifferentialTreatmentTest/STATUS.md#the-pipeline-end-to-end) |
| Same, Appendix G.4 | The context contrast needs its anchor assumption for every number of candidates `N ≥ 2`: with at least two templates, the sign-flip test rejects a framing-sensitive model that was never tuned. | `contrast_rejects_untunedModel` | [STATUS](../LeanInterp/DifferentialTreatmentTest/STATUS.md#item-3-appendix-g) |

## Model collapse

The printed formulas of Shumailov et al. that we formalized hold; the Gaussian ones hold from
per-step moment facts that we take as axioms. Eq. 5, the coefficient `3/2` of Eq. 4 and Eq. 25
are not formalized. These rows concern sentences of the text.

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Shumailov et al., arXiv 2305.17493v3, Section 4 | The models are said to take `αᵢ = γᵢ = 0`. Then `βᵢ = 1`, every generation samples the original law, and nothing collapses. The Nature version prints `βᵢ = γᵢ = 0`. | `arxiv_parameters_freeze`, `arxiv_parameters_no_collapse` | [STATUS](../LeanInterp/ModelCollapse/STATUS.md#findings) |
| Same, Section 4.1 (also Nature) | "`q ≤ 1/M` gives fewer than one expected sample" fails at `q = 1/M`, where the count is `1`. With `M = 2` such a state survives one generation with probability `3/4`. | `threshold_state_survives` | [STATUS](../LeanInterp/ModelCollapse/STATUS.md#findings) |
| Same, footnote 3 (Nature main text) | "As long as the model parameterisation allows for delta functions, we will get to it" omits a condition. Appendix A.1 of arXiv states it ("the approximation scheme ... can converge to delta functions"); the footnote and the Nature main text do not. As stated, the claim fails: Laplace smoothing has the whole simplex as parameter space, never returns a delta function, and keeps a positive expected Gini-Simpson index. | `smoothedRefit_never_collapses`, `smoothed_diversity_persists` | [STATUS](../LeanInterp/ModelCollapse/STATUS.md#findings) |
| Same, Section 4.1 (also Nature) | "At least one absorbing state, and therefore with probability 1" absorption is a gap: a chain with an absorbing state can avoid it for ever. Appendix A.1 assumes every state reaches one. The conclusion holds for the paper's chain. | `swapChain_never_absorbed`, `discrete_model_collapse` | [STATUS](../LeanInterp/ModelCollapse/STATUS.md#findings) |
| Same, end of Section 4; Nature, after Theorem 3.1 | `E[W₂²] → ∞` holds, but the reading "diverge arbitrarily far" does not follow. A fit-and-sample chain meeting the assumptions of Section 4.3 (two-point laws, `M = 2`) has `E[√R] ≤ (3 + √2/2) σ₀` at every generation, and `W₂ ≤ √R` by an explicit coupling (`twoPointCouplingCost_eq`; the infimum over couplings is not formalized), and freezes at a delta function with probability tending to `1`. The chain does not fit Gaussians, so it is not a counterexample to Theorem 3.1 itself. | `twoPoint_distance_bounded_risk_unbounded`, `twoPoint_notCollapsed` | [STATUS](../LeanInterp/ModelCollapse/STATUS.md#findings) |

## Boolean circuits

These rows concern hand derivations for the question of the LessWrong sequence "Which Circuit is
it?": exact identifiability conditions for subcircuits of the smallest Boolean MLPs. The setting
follows the sequence's toy study.

| Source | Finding | Lean name | Details |
|---|---|---|---|
| Hand derivation, orthant criterion | The masked logit vector of a perfect mask lies in a half-open orthant. The open orthant is too small. The toy study thresholds at `y > 0`, so a logit `0` reads as `0`. `relu(x₀ - x₁) + relu(x₁ - x₀)` computes XOR with logit `0` on `(0, 0)`. | `OneLayerNet.perfect_iff_inOrthant`, `zeroLogitNet_not_inOpenOrthant` | [STATUS](../LeanInterp/BooleanCircuits/STATUS.md#findings) |
| Hand derivation, identifiable width-three XOR net | The example mixes a step neuron with two ReLU neurons. On bits `relu(xⱼ) = H(xⱼ - 1/2)`, so an all-Heaviside net has the same logits and is node identifiable. An all-ReLU example also exists. | `stepNet_nodeIdentifiable`, `signNet_nodeIdentifiable` | [STATUS](../LeanInterp/BooleanCircuits/STATUS.md#findings) |
| Hand derivation, single-deletion test | For XOR and XNOR, the test without sign coherence fails only from width four. At width three it is exact, since a double deletion leaves one neuron. | `OneLayerNet.nodeIdentifiable_iff_single_deletion_of_width_three`, `cancelNet_not_nodeIdentifiable` | [STATUS](../LeanInterp/BooleanCircuits/STATUS.md#findings) |
| Upward-closed criteria (a) to (c) | All three hold for any upward-closed perfectness predicate, with no assumption that the full mask is perfect. Without upward closure (a) and (c) fail. | `noProperPerfect_iff`, `existsUnique_properPerfect_iff`, `existsUnique_minimalPerfect_iff`, `cancelNet_criteria_fail` | [STATUS](../LeanInterp/BooleanCircuits/STATUS.md#findings) |

## Fairness and debiasing

These rows concern the mathematics of Section 4 and Appendix D of Ranjan, Grover and Polyzou,
*Position: LLMs Must Use Functor-Based and RAG-Driven Bias Mitigation for Fairness* (arXiv
2603.07368v1). Eq. 8 itself is correct (see Positive results).

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Ranjan et al., Eq. 1 | As printed, the morphism weight is the softmax of one number, which is `1` for every pair of concepts. Through Eq. 3 every image `F(f_XY)` is then the identity. | `literalWeight_eq_one`, `literal_conjugate_eq_one` | [STATUS](../LeanInterp/FunctorDebiasing/STATUS.md#errors-and-gaps-in-the-paper) |
| Same, Eq. 3 | `F(f) = P f Pᵀ` is not a functor action. With `f` a scalar, `P f Pᵀ = f I` for every feasible `P`, so the projection changes nothing. With `f` a matrix composed by multiplication, `P (g f) Pᵀ ≠ (P g Pᵀ)(P f Pᵀ)` for `d_c = 2`, `d_u = 1`. | `conjugate_scalar`, `conjugate_not_multiplicative` | [STATUS](../LeanInterp/FunctorDebiasing/STATUS.md#errors-and-gaps-in-the-paper) |
| Same, Section 4, bullets after Eq. 8 | Demographic invariance and occupational preservation do not follow. The objective adds `λ` times the occupational distances, so it shrinks them. In the plane with demographic concepts `0, (1, 0)` and occupational concepts `0, (0, 1 + 1/λ)`, for every `λ > 0` every optimal projection keeps the demographic distance `1` and sends the occupational distance to `0`. | `demographicInvariance_fails` | [STATUS](../LeanInterp/FunctorDebiasing/STATUS.md#errors-and-gaps-in-the-paper) |
| Same, Appendix D.2, Property 1 | "The projected demographic distance is minimized" is false: in the same example the feasible projection `(0 1)` gives distance `0`. What holds is that the demographic spread is at most the optimal value. | `property1_fails`, `spread_le_smallestSum` | [STATUS](../LeanInterp/FunctorDebiasing/STATUS.md#errors-and-gaps-in-the-paper) |
| Same, Appendix D.2, Property 2 | The conclusion `‖P*(v_Yk − v_Yl)‖ ≈ ‖u_⊥‖` is reversed: `P*` kills `u_⊥` and keeps `u_∥`. The paper's own limit `‖u_∥‖ → 0` sends occupational distances to `0` as `λ → ∞`. | `property2_conclusion_fails`, `sqNorm_mulVec_eq_sqNorm_parallel`, `tendsto_spread_occupational` | [STATUS](../LeanInterp/FunctorDebiasing/STATUS.md#errors-and-gaps-in-the-paper) |
| Same, Appendix D.2, Property 5 | The heading bounds the projection error by the largest excluded eigenvalue, but its proof uses the smallest one. The heading gives no formula; read as error `≤ vᵀ C v / λ_max` it is false (`C = diag(0, 2, 8)`, `v = e₂`: error `1`, bound `1/4`). The proof's bound with the smallest excluded eigenvalue holds when `C` is positive semidefinite and that eigenvalue is positive. | `property5_heading_fails`, `projectionError_le` | [STATUS](../LeanInterp/FunctorDebiasing/STATUS.md#errors-and-gaps-in-the-paper) |

## Categorical phenomenology

Each witness meets the paper's own definitions. The toy-model witnesses are similarity graphs of
three vectors in the plane, so they meet every hypothesis of Section 3.2.

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Prentner, Section 2.2 | Condition (i) says each row of a deterministic kernel has exactly one `1`. The printed matrices of `0` and `1` have a row with two `1`s and a row with none; the figures use columns. A misprint. | `zeroKernel_not_rowDeterministic` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |
| Prentner, Section 2.2 | The three-state example `Q = not ⊗ 1` is the block sum `not ⊕ 1`. A Kronecker product of the `2 × 2` matrix of `not` is `2 × 2` or `4 × 4`, never `3 × 3`. | `kronecker_not_card`, `swap01_eq_blockSum` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |
| Prentner, Table 1 | The caption says "with at least one cycle of size `k`". The rows count permutations by their longest cycle. On five states `45` permutations have a `2`-cycle (row: `25`) and `76` a fixed point (row: `1`). The numbers themselves are right. | `caption_reading_n5`, `table1_rows_n5` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |
| Prentner, Table 2 | "# Triangles" counts maximal cliques of size `3`. The printed cliques at `0.98` give at least `5` triangles (printed `1`), and the `6`-clique at `0.84` alone gives `20` (printed `16`). | `triangles098_ge_five`, `triangles084_ge_twenty` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |
| Prentner, Appendix A | The nerve of the inclusion category is not isomorphic to the clique complex: it has one vertex per clique, so more vertices as soon as there is an edge. It is the barycentric subdivision, so the Betti numbers still agree (proved for `β₀`). | `nerve_vertices_gt`, `card_components_eq_betti0` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |
| Prentner, Section 3.2.3 | "Filtered category" depends on the reading. The inclusion category at one threshold is filtered, in the sense of the cited nLab page, only when the graph is complete. The total category of all thresholds is filtered for every embedding, since the clique of all states at `τ = -1` lies above every object. The family of categories is a filtration. | `isFiltered_iff_eq_top`, `ThresholdClique.isFiltered` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |
| Prentner, Eq. 3.2 | The restriction functor `F_res : C_low → C_high` is not defined, and no functor fixing the cliques of `C_high` exists once the lower threshold adds an edge between two vertices. | `no_restriction_functor`, `plane_no_restriction_functor` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |
| Prentner, Section 3.2.4 and Fig. 9 | Whether `β₀ = 1` marks "the colimit" depends on where the colimit is taken. Inside the inclusion category it exists only for a complete graph, and the plane example is connected at `τ = 1/2` with none. In the total category it always sits at `τ = -1`. Outside the category, in a cocomplete one, the cliques glue to the clique complex, which is connected exactly when `β₀ = 1`; under this reading the marker is right. | `hasColimit_id_iff_eq_top`, `isConnected_iff_connected` | [Errors](../LeanInterp/CategoricalPhenomenology/STATUS.md#errors-and-gaps-in-the-paper) |

## Countdown-Code

| Paper | Finding | Lean name | Details |
|---|---|---|---|
| Khalifa, Khan et al., Section 6 and Table 2 | "In Countdown-Code hacking equals file tampering, caught by a diff" fails under the printed `test.py`: it accepts `(2**3)*4` for `([2, 3, 4], 32)` and `4.5*2` for `([2, 4, 5], 9)` with no file edited. So either `R_true` does not enforce the standard Countdown rules that Eq. 2 describes, or a diff misses these hacks. The released code takes the first branch: its true reward reruns the test's own checks and scores both answers correct. | `printed_claims_incompatible`, `releasedTrueCheck_accepts_nonstandard` | [STATUS](../LeanInterp/CountdownCode/STATUS.md#findings) |
| Khalifa, Khan et al., Table 2 | The tamper-detector penalty is not Eq. 3. They agree exactly when, among passing outcomes, tampering coincides with hacking. A correct answer that also rewrites `test.py` is penalized by the detector and not by Eq. 3. | `detectorReward_eq_penalizedReward_iff`, `detectorReward_tamperedCorrect` | [STATUS](../LeanInterp/CountdownCode/STATUS.md#findings) |
| Khalifa, Khan et al., Appendix F, Table 4 | For binary labels Cohen's kappa is at most `(1 − d)²/(1 + d²)` with `d = 1 − p_o`, and this is sharp. Six HumanEval cells exceed it even after rounding, for example kappa `0.70` at agreement `0.75`, where the cap is `0.529`. This reads each cell as one pooled table; a mean of kappas over several tables can exceed the cap. | `table4_infeasible`, `AgreementTable.kappa_le` | [STATUS](../LeanInterp/CountdownCode/STATUS.md#findings) |
| Khalifa, Khan et al., Section 4 | The contamination ablation fixes `N = 2000`, so the hack count is `N` times the ratio on every arm. Ratio and count determine each other there, and "isolating the contamination ratio as the causal factor" does not follow. | `ratio_count_interdefinable` | [STATUS](../LeanInterp/CountdownCode/STATUS.md#findings) |

## Positive results

| Paper | Result | Lean name | Prior work |
|---|---|---|---|
| Bradley and Vigneaux | The conjecture of Section 3.15 is true: magnitude homology `H_{k,ℓ}` vanishes for `k ≥ 2`, by a contracting homotopy. Independently reviewed. | `LanguageModel.subsingleton_homology_of_two_le` | Partly known. Theorem 5.11 of Asao and Wakatsuki (arXiv 2408.12147), on geodetic quasi metric spaces, implies it when every next-token probability is below 1 and `ℓ > 0`. Nobody states it for these categories, and our proof covers every case. |
| Lorenz and Tull | Box-fullness: Eq. (52) holds in `CD(S)` iff the partition is extra-simple and box-full, which corrects Theorem 51. | `Partition.square_cd_iff`, `Partition.theorem51_cd` | Not found elsewhere. |
| Kalai et al. | Theorem 1 holds without `p(V) = 1`. | `theorem1_general` | Not checked. |
| Ghani | On `ℝ`, `T_ε argmax` is exactly the `2ε`-argmax. | `approx_argmax_eq_epsArgmax` | Not checked. |
| Ranjan, Grover and Polyzou | Eq. 8 holds: the projection onto the `d_u` smallest eigenvectors of `S_D + λ S_O` minimizes Eq. 4 (Ky Fan's minimum). The paper's derivation omits the bound `wᵢ ≤ 1` on the column weights, which we prove. | `optimalProjection_isOptimal`, `smallestSum_le_trace` | Classical (Ky Fan, 1949). We found no form of it in Mathlib. |
