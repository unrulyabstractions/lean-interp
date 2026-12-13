import LeanInterp.Bridges.WanderingsGeiger
import LeanInterp.Bridges.WanderingsGeigerInterchange
import LeanInterp.Bridges.WanderingsGeigerApprox
import LeanInterp.Bridges.WanderingsGeigerAblation
import LeanInterp.Bridges.TextMagnitudeWanderings
import LeanInterp.Bridges.CompositionalWanderings
import LeanInterp.Bridges.WanderingsZhu
import LeanInterp.Bridges.WanderingsZhuAuditEdit
import LeanInterp.Bridges.WanderingsNetworks
import LeanInterp.Bridges.CausalModels
import LeanInterp.Bridges.ProbabilisticModels
import LeanInterp.Bridges.LLMTextMagnitude
import LeanInterp.Bridges.LLMGeiger
import LeanInterp.Bridges.LLMPolicy
import LeanInterp.Bridges.LLMPolicyTrajectory
import LeanInterp.Bridges.LLMPolicyRLHF
import LeanInterp.Bridges.LLMWanderings
import LeanInterp.Bridges.LLMWanderingsAblation
import LeanInterp.Bridges.LLMZhu
import LeanInterp.Bridges.LLMLorenzTull
import LeanInterp.Bridges.ExternalSLT
import LeanInterp.Bridges.ExternalRLTheory
import LeanInterp.Bridges.ExternalTorchLean
import LeanInterp.Bridges.ValueIterationOpticsTorchLeanTerminal
import LeanInterp.Bridges.ValueIterationOpticsLLMPolicy
import LeanInterp.Bridges.ValueIterationOpticsLLMPolicyChannel
import LeanInterp.Bridges.ValueIterationOpticsGradientLens
import LeanInterp.Bridges.RewardHackingOccupancy
import LeanInterp.Bridges.BayesianLensesLorenzTull
import LeanInterp.Bridges.BayesianLensesTextMagnitude
import LeanInterp.Bridges.CompositionalRLValues
import LeanInterp.Bridges.CompositionalRLRewardHacking
import LeanInterp.Bridges.BayesianLensesHomogenization
import LeanInterp.Bridges.HomogenizationGeneration
import LeanInterp.Bridges.HomogenizationMagnitude
import LeanInterp.Bridges.HomogenizationEstimator
import LeanInterp.Bridges.HomogenizationWanderings
import LeanInterp.Bridges.HomogenizationTilt
import LeanInterp.Bridges.HomogenizationXenoConnection
import LeanInterp.Bridges.HomogenizationXenoExample
import LeanInterp.Bridges.HomogenizationRLHF
import LeanInterp.Bridges.HomogenizationRLHFEntropy
import LeanInterp.Bridges.HomogenizationHallucination
import LeanInterp.Bridges.ConsistencyHomogenization
import LeanInterp.Bridges.ConsistencyHomogenizationExamples
import LeanInterp.Bridges.BreadthPrice
import LeanInterp.Bridges.HomogenizationDynamics
import LeanInterp.Bridges.HomogenizationPopulationsXeno
import LeanInterp.Bridges.HomogenizationOvershoot
import LeanInterp.Bridges.HomogenizationOvershootMoments
import LeanInterp.Bridges.HomogenizationOvershootLimit
import LeanInterp.Bridges.HomogenizationTakeover
import LeanInterp.Bridges.HomogenizationTakeoverExamples
import LeanInterp.Bridges.HomogenizationTakeoverStopping
import LeanInterp.Bridges.HomogenizationRLHFDiversity
import LeanInterp.Bridges.HomogenizationAnchored
import LeanInterp.Bridges.HomogenizationAnchoredRigid
import LeanInterp.Bridges.HomogenizationAnchoredExamples
import LeanInterp.Bridges.HomogenizationAnchoredCross
import LeanInterp.Bridges.HomogenizationAnchoredExists
import LeanInterp.Bridges.HomogenizationAnchoredOneAxis
import LeanInterp.Bridges.HomogenizationAnchoredExistsExamples
import LeanInterp.Bridges.HomogenizationSpillover
import LeanInterp.Bridges.HomogenizationModular
import LeanInterp.Bridges.HomogenizationEmergent
import LeanInterp.Bridges.HomogenizationModularExamples
import LeanInterp.Bridges.HomogenizationModularRoles
import LeanInterp.Bridges.HomogenizationModularAnchored
import LeanInterp.Bridges.HomogenizationSpilloverConditional
import LeanInterp.Bridges.HomogenizationModularFeasible
import LeanInterp.Bridges.HomogenizationGated
import LeanInterp.Bridges.EnrichedLanguageMagnitude
import LeanInterp.Bridges.EnrichedLanguageWanderings
import LeanInterp.Bridges.EnrichedLanguageTransformer
import LeanInterp.Bridges.GradientLearningTransformer
import LeanInterp.Bridges.LearningInTheLimitHallucinationRates
import LeanInterp.Bridges.LearningInTheLimitKM
import LeanInterp.Bridges.HallucinationRatesKalai
import LeanInterp.Bridges.LyapunovThesisCategorical
import LeanInterp.Bridges.CategoricalLyapunovMDP
import LeanInterp.Bridges.ApproximateGamesCausal
import LeanInterp.Bridges.ApproximateGamesMDP
import LeanInterp.Bridges.CategoricalLyapunovRobbinsSiegmund
import LeanInterp.Bridges.CategoricalCyberneticsLearner
import LeanInterp.Bridges.CategoricalCyberneticsFSTLearner
import LeanInterp.Bridges.CategoricalCyberneticsParaCell
import LeanInterp.Bridges.CategoricalCyberneticsParaMap
import LeanInterp.Bridges.CategoricalCyberneticsValueIteration
import LeanInterp.Bridges.CategoricalLyapunovGradient
import LeanInterp.Bridges.CategoricalLyapunovGradientEuclid
import LeanInterp.Bridges.HallucinationRewardHacking
import LeanInterp.Bridges.HallucinationRLForLLM
import LeanInterp.Bridges.HallucinationLanguageModel
import LeanInterp.Bridges.FunctorialDynamicsMDP
import LeanInterp.Bridges.FunctorialDynamicsTransformer
import LeanInterp.Bridges.FunctorialDynamicsLyapunov
import LeanInterp.Bridges.BehaviorDynamics
import LeanInterp.Bridges.BehaviorDynamicsLyapunov
import LeanInterp.Bridges.BehaviorDynamicsTies
import LeanInterp.Bridges.BehaviorDynamicsTextDefault
import LeanInterp.Bridges.BehaviorDynamicsTextDefaultToy
import LeanInterp.Bridges.IdentifiabilityGeiger
import LeanInterp.Bridges.FunctorialDynamicsSpectral
import LeanInterp.Bridges.NonLinearGeiger
import LeanInterp.Bridges.PersuasionBehaviorDynamics
import LeanInterp.Bridges.PersuasionSwarmCollusion
import LeanInterp.Bridges.PersuasionSwarmSources
import LeanInterp.Bridges.PersonaGeometryBehavior
import LeanInterp.Bridges.WhichCircuitBoolean
import LeanInterp.Bridges.KLChainDifferentialTreatment
import LeanInterp.Bridges.KLChainModelCollapse
import LeanInterp.Bridges.KLChainRLForLLM
import LeanInterp.Bridges.WhichCircuitCausal
import LeanInterp.Bridges.WhichCircuitCausalIIA
import LeanInterp.Bridges.WhichCircuitCausalIdentifiability
import LeanInterp.Bridges.WhichCircuitCausalTwoHidden
import LeanInterp.Bridges.WhichCircuitCausalTwoHiddenIIA
import LeanInterp.Bridges.RLvsSFTTilt
import LeanInterp.Bridges.RLvsSFTTiltTransport
import LeanInterp.Bridges.RLvsSFTModelCollapse
import LeanInterp.Bridges.TiltUnified
import LeanInterp.Bridges.TiltUnifiedGames
import LeanInterp.Bridges.TiltUnifiedCorruptor
import LeanInterp.Bridges.TiltUnifiedEquilibria
import LeanInterp.Bridges.SpectralHomogenizationConsensus
import LeanInterp.Bridges.BehaviorCategoryImprovisation
import LeanInterp.Bridges.AppliedCategoryTheoryEnrichedLanguage
import LeanInterp.Bridges.KLChainSteganography
import LeanInterp.Bridges.KLChainSteganographySqrt
import LeanInterp.Bridges.KLChainSteganographyKeyed
import LeanInterp.Bridges.KLChainSteganographyCuration
import LeanInterp.Bridges.KLChainSteganographyGaps
import LeanInterp.Bridges.SteganographyErasure
import LeanInterp.Bridges.SteganographyJigsawRelay
import LeanInterp.Bridges.SteganographyGenerations
import LeanInterp.Bridges.CountdownCodeRewardHacking
import LeanInterp.Bridges.CountdownCodeHomogenization

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Bridges between the formalizations

Each file in `LeanInterp/Bridges/` relates the definitions of two papers. A bridge says exactly
what it proves. Where two notions differ, it proves the difference with a counterexample that
meets both sides' hypotheses. `Bridges/STATUS.md` lists every bridge and its status.

* `WanderingsGeiger`: Geiger et al.'s exact transformations and constructive abstractions are
  exactly the strict Wanderings interpretations; the observational residual under the discrete
  metric is `0` or `1` accordingly.
* `WanderingsGeigerInterchange`: interchange interventions and activation patching are Wanderings
  edits; interchange intervention accuracy is `1` exactly when the interchange study has zero
  defect.
* `WanderingsGeigerApprox`: Geiger's approximate abstraction score is `1` minus the expected
  defect residual; under the uniform distribution it is `1` minus Wanderings' mean statistic, so
  approximate abstraction is interventional faithfulness under the mean.
* `WanderingsGeigerAblation`: Geiger's ablation collider bit is the Wanderings ablation defect
  (Figure 10); a full collider abstraction forces `r_δ = 1`, but not conversely.
* `TextMagnitudeWanderings`: Bradley and Vigneaux's next-symbol distributions are the
  observations of Wanderings Section 7; their text metric is an asymmetric Lawvere metric in
  which gaps can be measured, and the semantic distance of Section 6 is that metric reversed;
  top-1 is nearest-neighbour search in it; the slope of magnitude at `t = 1` is a sum of KL
  deficits from uniform.
* `CompositionalWanderings`: Lorenz and Tull's downward, upward and component-level
  abstractions give Wanderings interpretations, strict exactly when the abstraction is exact;
  the size of the gap is a consistency defect; explanations are Lorenz and Tull models of the
  shape signature in `Cat`.
* `WanderingsZhu`: Zhu et al.'s implementations are Wanderings study arms; zero defect is
  consistency plus noise preservation, an ill-defined macro intervention leaves a nonzero gap, and
  the macro noise of Theorem 4 closes it.
* `WanderingsZhuAuditEdit`: auditing is observational faithfulness and editing is counterfactual
  faithfulness; the interpretability illusion separates the two.
* `WanderingsNetworks`: the normalized Laplacian of Wanderings' spectral distance is D'Acunto
  et al.'s normalized sheaf Laplacian (Equation 37) of the constant sheaf on the graph's darts, up
  to isolated vertices; without isolated vertices the spectral distance is computed from
  D'Acunto's operators.
* `CausalModels` (split into `CausalModelsLinear`, `CausalModelsCLCA`, `CausalModelsCLCASanity`,
  `CausalModelsZhu`): linear SCMs are the Geiger models with affine mechanisms; a CLCA of
  D'Acunto et al. with the abstracted noise is a Geiger constructive abstraction exactly when it
  commutes with the mechanisms, also for linear MCMs; ZGJ models are noise-indexed Geiger models;
  where the CLCA, ZGJ's and Geiger's linear abstractions coincide and where they differ.
* `ProbabilisticModels`: a language model of Bradley and Vigneaux is a Lorenz and Tull compositional
  model in `DStoch` (every step is the copy-prefix, draw, append mechanism), not a deterministic
  causal model; "the probability of `y` given `x`" is an abstract query; a coarsening of texts is a
  downward abstraction exactly when the step kernel is lumpable; Zhu et al.'s stochastic
  intervention is Lorenz and Tull's `Do(X)` with a state plugged in, and that state is not sharp.
* `LLMTextMagnitude`: a transformer (`LeanInterp.ResidualLM`) is a Bradley and Vigneaux language
  model whose next-symbol law is the softmax of its logits, so their text category and magnitude
  apply; models that agree on the prompts between two texts give them the same distance.
* `LLMGeiger` (split into `LLMGeigerModel`, `LLMGeigerMethods`, `LLMGeigerAbstraction`): the
  internals of a transformer are a Geiger causal model with activations as variables and layers
  as mechanisms; patching a whole layer gives the source's logits; steering the last vector
  multiplies next-symbol odds by a fixed factor; an exact abstraction onto an algorithm fixes the
  next-symbol law, and the text distance on the intervals where it is exact.
* `LLMPolicy` (split into `LLMPolicyTrajectory`, `LLMPolicyRLHF`): a Bradley and Vigneaux language
  model is a stationary policy in a finite MDP (`Common.MDP`) whose states are texts, actions are
  next symbols, and terminal texts absorb. Its trajectory distribution after `N` steps is
  Proposition 2.9. The value of a terminal reward `R` is the expected reward of the output, the
  value of `1[text = y]` is `π(y | x)`, and the Bellman equation is Equation 6. KL-regularized RLHF
  over the output distribution has the Gibbs optimum of `RLForLLM.Gibbs`.
* `LLMWanderings`, `LLMWanderingsAblation`: the transformer is a Wanderings mechanism whose
  observations are next-token distributions; top-1 is blind to a rescaling that the text metric
  sees; the logit splits over layer writes (Eq. 7.13, under a stated factorization); direct
  ablation (Fig. 10) is the causal ablation only for the last layer.
* `LLMZhu`: a concept edit on the hidden state is ill-defined (two implementations, different
  logits) until a complement is added; with it, every implementation shifts the logits by a fixed
  vector and the Wanderings defect is zero.
* `LLMLorenzTull`: the transformer's embedding, layers and readout form a Lorenz and Tull model in
  `DStoch` whose forward-pass query equals the next-token channel of the Bradley and Vigneaux
  model; it is a downward and an upward abstraction onto the token-level model.
* `ExternalSLT`: the interchange intervention accuracy of Geiger et al. estimated from `n`
  independent samples is within `ε` of the true value except with probability `2 exp(-2 n ε²)`;
  the tool is sub-Gaussian concentration as in AI4SLT, with Mathlib's Hoeffding inequality.
* `ExternalRLTheory`: nonnegative errors that contract in conditional expectation under
  Robbins-Monro step sizes converge to `0` almost surely (Zhang's Robbins-Siegmund theorem).
* `ExternalTorchLean`: our value of a deterministic policy is the unique fixed point of TorchLean's
  Bellman operator, our `Q^π` is TorchLean's action value, and TorchLean's terminal pairs are not
  finite MDPs.
* `ValueIterationOpticsTorchLean` (with `...Terminal`): closing Hedges and Rodríguez Sakamoto's
  backup optics gives TorchLean's `actionValue`, `bellmanPolicy` and `bellmanMax` at every
  discount, so the optic composites close to TorchLean's iterates; TorchLean's terminal pairs
  are optics whose backward slope is `0` at those pairs.
* `ValueIterationOpticsLLMPolicy` (with `...Channel`): on the text MDP with discount `1`, Bradley
  and Vigneaux's Equation 6 makes the output expectation a fixed point of the reward-free backup
  but not of the backup with reward; `N` rounds of the optic composite compute the expected
  output reward; the forward pass of the composite is the iterated step channel of Proposition
  2.9.
* `ValueIterationOpticsGradientLens`: the concrete lenses of value iteration are the lenses of
  `Lens (Type u)` in `GradientLearning`, with the same composition and identities.
* `RewardHackingOccupancy`: the shared MDP's occupancy measure, rescaled by `1 - γ`, is a
  probability vector on state-action pairs whose mean of a reward is `(1 - γ)` times the
  expected return, so Laidlaw et al.'s Theorem 5.1 applies to policies of a finite MDP.
* `HomogenizationGeneration`: the default behavior of Rios-Sialer's Homogenization paper is a
  martingale along a Bradley-Vigneaux language model's decoding (tower property).
* `HomogenizationMagnitude`: `exp H` is the order-one Hill number, and Bradley and Vigneaux's
  magnitude is a sum of Hill-number deficits.
* `HomogenizationEstimator`: the Monte Carlo estimator of the default behavior (Eq. 9) is unbiased,
  with a Hoeffding bound per axis, a union bound over axes and an explicit `1/√N` rate.
* `HomogenizationWanderings`: Wanderings' mean and max statistics are the `(1,1)` and `(∞,1)`
  default behaviors of the residuals, and they agree exactly at zero expected deviance.
* `HomogenizationTilt`: xeno-reproduction (Eq. A.8) is an exponential tilt, the Gibbs policy of
  `RLForLLM` at `β = 1/t`. The mean stray reward rises with `t`. The expected deviance from the
  reoriented default need not (counterexample). Eq. A.6 is the unique maximizer of a KL-regularized
  objective.
* `HomogenizationXenoConnection`, `HomogenizationXenoExample`: the two definitions of
  xeno-reproduction (Eqs. A.6 and A.8) are one variational principle with different priors. The
  trajectory level is the distribution level on point interventions, with the base model as
  prior. The disruption score is at most the mean stray reward, strictly in an example, and it is
  not monotone in `β` (counterexample).
* `HomogenizationRLHF`, `HomogenizationRLHFEntropy`: as `β → 0` the RLHF optimum concentrates on the
  reward's argmax set. The homogenization symptoms (Eqs. 14 to 16) follow exactly when the behavior
  characterization is constant on that set. At every finite `β` they do not.
* `HomogenizationHallucination`: Kalai et al.'s Is-It-Valid indicator is a one-axis behavior
  characterization whose default is `1 - err` (Homogenization Appendix B.3.2).
* `ConsistencyHomogenization`, `ConsistencyHomogenizationExamples`: consistency in the limit drives
  the membership-axis deviance of a run to `0` (Appendix B.3.3 in the limit); breadth as a coverage
  axis; Theorem 1.4's collapse holds for every generator; breadth and content deviance are
  independent.
* `BreadthPriceGreedy`, `BreadthPriceCap`, `BreadthPrice`: for the order of `ℕ`, no generator has
  breadth above `1/2`, and the candidate collection and every collection identifiable in the limit
  are no breadth-price witness; the countable cases left open given Kleinberg and Wei.
* `HomogenizationDynamics`: the toy tree of Homogenization Fig. B.14 as a prefix filtration; the
  deviance and entropy budgets of Table B.7 and its currents.
* `HomogenizationPopulationsXeno`: xeno-reproduction on two names (Eq. B.43), fluctuation and
  response (Eq. B.45), and the escort distribution at infinite temperature.
* `HomogenizationOvershoot`, `HomogenizationOvershootMoments`, `HomogenizationOvershootLimit`:
  when xeno-reproduction overshoots. On a binary axis the expected deviance peaks at the
  threshold `β*`, returns to its base value at `2β*` and tends to `0`. In general the mean square
  deviance falls only when the disruption rises, and its large-`β` limit is the spread of the
  behavior vectors among the responses of maximal stray reward.
* `HomogenizationTakeover`, `HomogenizationTakeoverExamples`: how likely a minority axis is to
  take over during generation (Appendix B.7). Given a prefix where axis `j` has share `p`, it ever
  becomes dominant with probability at most `n p` among `n` axes that partition a category (`2p`
  for two). The bound is attained with ties, never attained for the strict top axis, and `0`
  inside a sink.
* `HomogenizationTakeoverStopping`: the same bounds from a stopping time. A minority whose share
  is at most `a` at the stopping time later becomes dominant with probability at most `n a`.
* `HomogenizationRLHFDiversity`: for any reward, `d/dβ E_β[∂²] = Cov_β(∂_β², R)`; the large-`β`
  limit is `0` exactly when the reward maximizers share one behavior vector; RLHF can first
  diversify (counterexample).
* `HomogenizationAnchored`, `HomogenizationAnchoredRigid`, `HomogenizationAnchoredExamples`,
  `HomogenizationAnchoredCross`: anchored xeno-reproduction, which keeps the base default. Its
  maximizer is an exponential family, its expected deviance never falls, and its large-`β` limit
  is a linear program. Its mean square deviance can fall with two axes. A binary anchor freezes
  the model.
* `HomogenizationAnchoredExists`, `HomogenizationAnchoredOneAxis`,
  `HomogenizationAnchoredExistsExamples`: the anchored multiplier always exists, so anchored
  xeno-reproduction exists, is unique and never overshoots for every full-support base. With one
  axis its mean square deviance never falls.
* `BayesianLensesLorenzTull`: a Lorenz and Tull consistent square `fL ≫ τ_Y = τ_X ≫ fH` survives
  Bayesian inversion: inferring a low-level cause from a high-level effect through the high-level
  channel and through the low-level channel agree almost surely (Smithe's Theorem 5.2).
* `BayesianLensesTextMagnitude`: inverting Bradley and Vigneaux's generation channel gives the
  posterior over prompts given a generated text; it is Bayes' rule with `π(y | x)`, lives on
  prefixes of the text, and inverts `n + 1` steps as one step after `n`.
* `BayesianLensesHomogenization`: the global behavior distribution of Rios-Sialer's Homogenization
  is the composite `llm ≫ B` at the community prior; the response posterior given a behavior is
  conditioning on the score's fibre, and the prompt posterior is a two-stage inference.
* `EnrichedLanguageMagnitude`: the syntax category of Bradley, Terilla and Vlassopoulos is
  Bradley and Vigneaux's category of texts; magnitude depends only on it and is preserved by the
  Yoneda embedding.
* `EnrichedLanguageWanderings`: Wanderings' semantic distance is `-ln` of the hom of the semantic
  category, for every pair of functions, not only representables.
* `EnrichedLanguageTransformer`: the syntax category of a transformer is fixed by its logits up to
  a shift per prompt, and fixes them.
* `CategoricalLyapunovMDP`: the value-iteration error `‖V - V*‖` is a Lyapunov function of Ames et
  al. for the Bellman operator of a policy and for the optimality operator; it shrinks by the
  discount each step, so the value is a stable equilibrium, pointwise and categorically.
* `CategoricalLyapunovRobbinsSiegmund`: a discrete Lyapunov function of Ames et al. is a
  deterministic nonnegative supermartingale along each orbit, so it converges there; a nonnegative
  supermartingale converges almost surely; a strictly contracting one meets the hypotheses of
  Zhang's Robbins-Siegmund theorem and goes to `0`, but a general one need not.
* `CategoricalCyberneticsParaCell`, `...ParaMap`, `...Learner`, `...FSTLearner`,
  `...ValueIteration`: the
  `Para` of gradient-based learning and the lenses of value iteration are instances of the
  `Para` and the lenses of Capucci et al.; the comparison from Fong et al. is not faithful.
* `CategoricalLyapunovGradient` (with `...Euclid`): gradient descent on a quadratic loss has the
  loss as a discrete Lyapunov function of Ames et al.'s Categorical Lyapunov Theory, so the
  minimum is stable; on the line this holds exactly when `0 ≤ η a ≤ 2`, and for `η a > 2` the
  minimum is not stable.
* `BehaviorDynamics`: one behavior `b : Y → [0,1]` across the library. An axis of a behavior
  characterization, a reward rescaled to `[0,1]` and a hypothesis membership indicator are
  instances of the object of `LeanInterp/BehaviorDynamics/`; each inherits the inertia bound and
  the forking-mass identity.
* `BehaviorDynamicsLyapunov`: the mass off the argmax set under iterated tilting is a
  `DiscreteLyapunov` function of Ames, Moeller and Tabuada.
* `BehaviorDynamicsTies`: with tied maximizers, iterated tilting converges to the start
  conditioned on the argmax set. The face of distributions on that set is stable and attracting;
  each of its points is stable but, with two or more maximizers, not asymptotically stable.
* `BehaviorDynamicsTextDefault`, `BehaviorDynamicsTextDefaultToy`: Homogenization's default
  behavior at a prefix of positive probability is the conditional expectation `condExp`. When
  every output has positive probability, the forking-mass and ever-reaches bounds hold for
  `textDefault`. The literal identity fails at
  prefixes of probability zero, as on the model of Fig. B.14.
* `IdentifiabilityGeiger`: a Geiger model is a Méloux system. A constructive abstraction has
  Méloux IIA `1` for every variable. The converse fails: IIA never sees hidden values that no
  input produces.
* `NonLinearGeiger`: Sutter et al.'s algorithms are recursive Geiger causal models with the same
  runs; their input-restricted interventions are recursive interchange interventions; Theorem 1
  restated with Geiger's solutions.
* `PersuasionBehaviorDynamics`: Receiver's posterior of an event under a signal is a martingale
  on a two-time prefix filtration; Bayes plausibility is its martingale step. The persuasion
  ceiling `min(1, μ₀(E)/θ)` follows from the maximal inequality, equals the bound of
  `ever_reaches_le` when the prior is below the threshold, and is attained.
* `PersuasionSwarmCollusion`: a corruptor as a Bayesian persuader. A Bayesian worker's cheat
  probability is at most `min(1, μ₀(E)/θ)`; the tilt model of the swarm draft exceeds it.
* `PersuasionSwarmSources`: cheap talk against verifiable disclosure. When posers can mimic an
  admonisher, an unsourced claim leaves a Bayesian worker at her prior (or moves her odds by at
  most `1/λ` for a poser share `λ`); a verifiable source moves her belief to one.
* `WhichCircuitBoolean`: the two formalizations of the "Which Circuit is it?" toy study use the
  same networks and masks. Masking commutes with the translation, the output bits agree on every
  input, and a Boolean perfect mask is one with observational score `1` on the canonical inputs
  when the full network computes the gate. Off the corners the two differ.
* `KLChainDifferentialTreatment`: an adaptive audit of covert differential treatment, with a model
  that may remember, gains nothing beyond its per-turn evidence. A per-turn KL budget `κ` gives
  `2 (1 - 2α)² ≤ T κ` for detection in `T` turns, and `ε`-covert turns give the bounds of the
  independent case.
* `KLChainModelCollapse`: recursive training on a model's own samples drifts from fresh data by
  `m E[D(p_t ‖ p₀)] = m (H(p₀) - E[H(p_t)])` per generation, so at rate `m H(p₀)` up to a bounded
  error.
* `KLChainRLForLLM`: the KL penalty of RLHF splits over tokens, and the Gibbs optimum over whole
  responses is written token by token by kernels given by soft values.
* `WhichCircuitCausal`, `WhichCircuitCausalIIA`, `WhichCircuitCausalIdentifiability`: a
  one-hidden-layer network is a recursive Geiger causal model, and the sequence's patches are
  interchange interventions on it. Mean sufficiency equals the IIA of aligning the node mask with
  the middle variable of "output = g(input)"; it is `1` exactly when the pairs are nonempty and
  every aligned interchange agrees at the output. The sequence's non-identifiability results are
  non-identifiability in Méloux et al.'s sense.
* `WhichCircuitCausalTwoHidden`, `WhichCircuitCausalTwoHiddenIIA`: the same for two hidden layers.
  The causal model has one variable per neuron of each layer. Patching a node mask that spans both
  layers is an interchange intervention, and mean sufficiency is IIA under the same hypotheses.
* `RLvsSFTTilt`, `RLvsSFTTiltTransport`: the tilt of RL versus SFT, the RLHF Gibbs policy, the
  xeno-reproduction tilt, the simplex map `tiltMap` and natural policy gradient iterates are one
  object. NPG iterates are RLHF optima at KL weight `1/(t η)`. NPG and xenoreproduction inherit
  the KL budget; xenoreproduction inherits the support and coverage limits; NPG inherits the
  counterexample on the reoriented deviance. The KL weight `0`, zero mass and the real-valued KL
  separate the objects.
* `RLvsSFTModelCollapse`: a collapse generation is exact SFT on its own sample. In expectation,
  collapse and sampled xenoreproduction keep RL's bound of pass@k by the starting coverage, but
  collapse loses coverage that RL keeps.
* `TiltUnified`, `TiltUnifiedGames`, `TiltUnifiedCorruptor`, `TiltUnifiedEquilibria`: one tilt
  across the library. The corruptor of the swarm collusion draft, the logit response and
  symmetric logit equilibria of the threshold game, the mean-field map, the Gibbs law of the
  potential game and the next-token laws of the RLHF optimum are Gibbs policies. The equilibria
  and the mean field use a self-consistent reward, and the next-token laws a soft-value reward.
  Each inherits the Gibbs variational principle; the corruptor also inherits the KL budget, and a
  coarse-graining argument sharpens it to `β / 4`. Negative and zero KL weights are where the
  conventions part.
* `SpectralHomogenizationConsensus`: the soft channel on a communication graph is heat diffusion
  with the graph Laplacian. Consensus forms within components at a rate set by the spectrum, the
  group default is conserved, and the limit takes at most one value per component.
* `BehaviorCategoryImprovisation`: a morphism of behavior characterizations is a translation that
  explains its target, so it can only enlarge the remainder. Pulling back along a map is
  explained by the map.
* `AppliedCategoryTheoryEnrichedLanguage`: pregroup residuation is the closure property of a
  closed monoidal preorder in the commutative case, and the copresheaf meanings of the free
  pregroup are injective while every DisCoCat functor into `FVect` collapses to dimension at
  most one.
* `KLChainSteganography`, `KLChainSteganographySqrt`, `KLChainSteganographyKeyed`,
  `KLChainSteganographyCuration`, `KLChainSteganographyGaps`, `SteganographyErasure`,
  `SteganographyGenerations`, `SteganographyJigsawRelay`: a hidden signal in plain sight is a
  covert difference. Cachin's bound and a likelihood-ratio budget give order `1 / ε²` documents;
  the square-root law of hidden changes holds on both sides; Ingster's second-moment identity
  separates keyed from blind readers, and an orthogonal codebook divides the blind chi-square by
  the number of keys; aligned curation multiplies the signal-to-noise ratio by `k` and misaligned
  curation does not; gaps are evidence against an expected law; compression erases codes off the
  kept modes, and generational refit erases every mode short of a full fit; scanning every key is
  the top eigenvalue test; covert relay lowers the jigsaw cover number.
-/
