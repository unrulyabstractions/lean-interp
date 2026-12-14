# How the formalizations connect

The papers in this library study one object from different sides: a system whose internals we
want to explain with a simpler model. We formalize each paper in its own folder. We then connect
them in two ways. **Shared code** puts a concept used by several papers in one place, in
`LeanInterp/Common/`. A **bridge** is a theorem that relates the definitions of two papers, in
`LeanInterp/Bridges/`. A bridge says exactly what it proves. Where two notions differ, the bridge
proves the difference with a counterexample that meets the hypotheses of both sides.

Every bridge, with its Lean names and status, is listed in
[`LeanInterp/Bridges/STATUS.md`](../LeanInterp/Bridges/STATUS.md).

## The map

Each arrow is a bridge. Its label names the file in `LeanInterp/Bridges/`, or the paper folder
that holds it.

```mermaid
graph LR
  W["Wanderings<br/>(Rios-Sialer)"]
  G["CausalAbstraction<br/>(Geiger et al.)"]
  LT["CompositionalAbstraction<br/>(Lorenz and Tull)"]
  Z["ConstructiveAbstraction<br/>(Zhu et al.)"]
  N["AbstractionNetworks<br/>(D'Acunto et al.)"]
  BV["TextMagnitude<br/>(Bradley and Vigneaux)"]
  BTV["EnrichedLanguage<br/>(Bradley, Terilla, Vlassopoulos)"]
  LM["Transformer<br/>(Common.LanguageModel)"]
  RL["RLForLLM"]
  VIO["ValueIterationOptics"]
  RH["RewardHacking"]
  CR["CompositionalRL<br/>(Bakirtzis et al.)"]
  HO["Homogenization<br/>(Rios-Sialer)"]
  HA["Hallucination<br/>(Kalai et al.)"]
  GL["GradientLearning<br/>(Fong et al., Cruttwell et al.)"]
  CC["CategoricalCybernetics<br/>(Capucci et al.)"]
  EX["External libraries<br/>(AI4SLT, RL theory, TorchLean)"]
  KG["Persuasion<br/>(Kamenica and Gentzkow)"]
  SC["SwarmCollusion<br/>(swarm collusion draft)"]
  CD["CountdownCode<br/>(Khalifa, Khan et al.)"]

  W --- |WanderingsGeiger*| G
  W --- |WanderingsZhu*| Z
  W --- |CompositionalWanderings| LT
  W --- |WanderingsNetworks| N
  W --- |TextMagnitudeWanderings| BV
  W --- |EnrichedLanguageWanderings| BTV
  BTV --- |EnrichedLanguageMagnitude| BV
  LM --- |EnrichedLanguageTransformer| BTV
  LT --- |CompositionalAbstraction/Causal/Bridge| G
  Z --- |CausalModels*, ConstructiveAbstraction/Bridge| G
  N --- |CausalModels*, AbstractionNetworks/Bridge| G
  BV --- |ProbabilisticModels| LT
  LM --- |LLMTextMagnitude| BV
  LM --- |LLMGeiger*| G
  LM --- |LLMWanderings*| W
  LM --- |LLMZhu| Z
  LM --- |LLMLorenzTull| LT
  BV --- |LLMPolicy*| RL
  RL --- |RewardHackingOccupancy| RH
  CR --- |CompositionalRLValues| VIO
  CR --- |CompositionalRLRewardHacking| RH
  RH --- |Everitt diagrams| G
  LM --- |GradientLearningTransformer| GL
  HA --- |HallucinationRewardHacking| RH
  HA --- |HallucinationRLForLLM| RL
  HA --- |HallucinationLanguageModel| LM
  EX --- |ExternalSLT| G
  HO --- |HomogenizationGeneration, Magnitude| BV
  HO --- |HomogenizationTilt, RLHF*| RL
  HO --- |HomogenizationWanderings| W
  HO --- |HomogenizationEstimator| EX
  HO -.- |analogy| RH
  EX --- |ExternalTorchLean| RL
  VIO --- |ValueIterationOptics bridges| RL
  CC --- |CategoricalCybernetics bridges| GL
  CC --- |CategoricalCybernetics bridges| VIO
  VIO --- EX
  KL["KLChain<br/>(chain rule for KL)"]
  DT["DifferentialTreatment<br/>(covert differential treatment)"]
  KL --- |KLChainDifferentialTreatment| DT
  KL --- |KLChainModelCollapse| MC
  KL --- |KLChainRLForLLM| RL
  WC["WhichCircuit<br/>(LessWrong sequence)"]
  BC["BooleanCircuits"]
  ID["Identifiability<br/>(Méloux et al.)"]
  WC --- |WhichCircuitBoolean| BC
  WC --- |WhichCircuitCausal, WhichCircuitCausalIIA| G
  WC --- |WhichCircuitCausalIdentifiability| ID
  BC --- |WhichCircuitCausalIdentifiability| ID
  ID --- |IdentifiabilityGeiger| G
  RS["RLvsSFT"]
  MC["ModelCollapse<br/>(Shumailov et al.)"]
  BD["BehaviorDynamics"]
  RS --- |RLvsSFTTilt*| RL
  RS --- |RLvsSFTTilt*| HO
  RS --- |RLvsSFTTilt*| BD
  RS --- |RLvsSFTModelCollapse| MC
  KG --- |PersuasionSwarmCollusion, PersuasionSwarmSources| SC
  SC --- |TiltUnified*| RL
  SC --- |TiltUnifiedGames| RS
  SC --- |TiltUnifiedGames| HO
  SC --- |TiltUnifiedCorruptor| KG
  SC --- |TiltUnifiedCorruptor| KL
  CD --- |CountdownCodeRewardHacking| RH
  CD --- |CountdownCodeHomogenization| HO
  CD --- |CountdownCode/TiltShare| RS
  ACT["AppliedCategoryTheory<br/>(Fong and Spivak)"]
  AG["ApproximateGames<br/>(approximate games)"]
  BL["BayesianLenses<br/>(Smithe / Braithwaite et al.)"]
  BCat["BehaviorCategory<br/>(behavior categories)"]
  CL["CategoricalLyapunov<br/>(Ames, Moeller, Tabuada)"]
  COH["Coherence<br/>(coherence across folders)"]
  FD["FunctorialDynamics<br/>(functorial dynamics)"]
  HR["HallucinationRates<br/>(hallucination rates)"]
  IMP["Improvisation<br/>(Pressing / lenses)"]
  LL["LearningInTheLimit<br/>(Kleinberg and Mullainathan)"]
  LY["LyapunovThesis<br/>(Lyapunov thesis)"]
  NLR["NonLinearRepresentation<br/>(nonlinear representations)"]
  PG["PersonaGeometry<br/>(persona geometry)"]
  QS["QueerSpectral<br/>(archive and operator norms)"]
  SD["SeeingDoing<br/>(Ortega et al.)"]
  SH["SpectralHomogenization<br/>(refit spectrum)"]
  SI["SpectralIdentifiability<br/>(spectral identifiability)"]
  ACT --- |AppliedCategoryTheoryEnrichedLanguage| BTV
  AG --- |ApproximateGamesMDP| RL
  AG --- |ApproximateGamesCausal| G
  BL --- |BayesianLensesTextMagnitude| BV
  BL --- |BayesianLensesHomogenization| HO
  BL --- |BayesianLensesLorenzTull| LT
  BL --- |BayesianLenses| KL
  BCat --- |BehaviorCategoryImprovisation| IMP
  BCat --- |PersonaGeometryBehavior| PG
  BCat --- |BehaviorCategory| BD
  BCat --- |BehaviorCategory| HO
  BCat --- |BehaviorCategory| SC
  CL --- |BehaviorDynamicsLyapunov, BehaviorDynamicsTies| BD
  CL --- |CategoricalLyapunovGradient| GL
  CL --- |CategoricalLyapunovMDP| RL
  CL --- |LyapunovThesisCategorical| LY
  CL --- |FunctorialDynamicsLyapunov| FD
  COH --- |Coherence| BD
  COH --- |Coherence| HO
  COH --- |Coherence| MC
  COH --- |Coherence| RH
  COH --- |Coherence| SC
  FD --- |FunctorialDynamicsSpectral| SI
  FD --- |FunctorialDynamicsMDP| RL
  FD --- |FunctorialDynamicsTransformer| LM
  HR --- |HallucinationRatesKalai| HA
  HR --- |LearningInTheLimitHallucinationRates| LL
  HR --- |ConsistencyHomogenization*| HO
  IMP --- |Improvisation| CC
  LL --- |LearningInTheLimitKM| BD
  NLR --- |NonLinearGeiger| G
  PG --- |HomogenizationModularRoles| HO
  QS --- |QueerSpectral| SH
  QS --- |QueerSpectral| SC
  QS --- |QueerSpectral| RS
  QS --- |QueerSpectral| MC
  QS --- |QueerSpectral| BD
  SD --- |SeeingDoing| G
  SD --- |SeeingDoing| BD
  SH --- |KLChainSteganography, SteganographyGenerations| KL
  SH --- |SpectralHomogenizationConsensus| N
  SH --- |SpectralHomogenization| HO
  SH --- |SpectralHomogenization| BD
  KL --- |SteganographyJigsawRelay| SC
```

Three paper folders are currently standalone (no bridge file or cross-folder import):
`CategoricalPhenomenology`, `DifferentialTreatmentTest`, and `FunctorDebiasing`.

## What each bridge says

### Behavior dynamics

| Bridge | Headline | File |
|---|---|---|
| One behavior across the library | An axis of a Homogenization behavior characterization, a reward rescaled to `[0,1]` and a hypothesis membership indicator are instances of one object `b : Y → [0,1]`. Each inherits the Pinsker inertia bound and the forking-mass identity. | `BehaviorDynamics.lean` |
| Categorical Lyapunov | The mass off the argmax set under iterated tilting is a `DiscreteLyapunov` function of Ames, Moeller and Tabuada, on the simplex with the `ℓ¹` metric, for a unique maximizer. | `BehaviorDynamicsLyapunov.lean` |

### Wanderings and the causal abstraction papers

| Bridge | Headline | File |
|---|---|---|
| Geiger, exact abstraction | An exact transformation or constructive abstraction gives a strict Wanderings interpretation, exactly when Geiger's commuting condition holds. | `WanderingsGeiger.lean` |
| Geiger, interchange | Interchange interventions and activation patching are Wanderings edits. Interchange intervention accuracy is 1 exactly when the defect is zero. | `WanderingsGeigerInterchange.lean` |
| Geiger, approximation | Geiger's approximation score is 1 minus the expected defect. Under the uniform distribution, approximate abstraction is faithfulness under the mean statistic. | `WanderingsGeigerApprox.lean` |
| Geiger, ablation | Geiger's ablation bit is the defect of Figure 10. A counterexample shows that defect 1 does not give an abstraction. | `WanderingsGeigerAblation.lean` |
| Zhu, macro interventions | An implementation of a macro intervention is a study arm. An ill-defined macro intervention leaves a nonzero gap, and Theorem 4 closes it. | `WanderingsZhu.lean` |
| Zhu, auditing and editing | Auditing is observational faithfulness. Editing is counterfactual faithfulness. The interpretability illusion separates the two. | `WanderingsZhuAuditEdit.lean` |
| Lorenz and Tull | Downward, upward and component-level abstractions give Wanderings interpretations, strict exactly when the abstraction is exact. | `CompositionalWanderings.lean` |
| D'Acunto | The spectral distance of Wanderings is computed from D'Acunto's normalized sheaf Laplacian, when no vertex is isolated. With isolated vertices the two differ. | `WanderingsNetworks.lean` |
| Bradley and Vigneaux | Next-token distributions are the observations of Section 7. The text metric is a Lawvere metric, and top-1 is nearest-neighbour search in it. | `TextMagnitudeWanderings.lean` |
| Bradley, Terilla and Vlassopoulos | The semantic distance of Section 6 is `-ln` of the hom of their semantic category `L̂`, for every pair of functions, so also for conjunctions, disjunctions and implications. | `EnrichedLanguageWanderings.lean` |

### Between the causal model papers

| Bridge | Headline | File |
|---|---|---|
| Linear models | Linear structural causal models are exactly the Geiger models with affine mechanisms. | `CausalModelsLinear.lean` |
| D'Acunto and Geiger | A constructive linear causal abstraction is a Geiger constructive abstraction exactly when it commutes with the mechanisms. | `CausalModelsCLCA.lean` |
| Zhu and Geiger | A model of Zhu et al. is a family of Geiger models indexed by the noise. The three linear notions of abstraction agree under commuting, and the reversed chain separates them. | `CausalModelsZhu.lean` |
| Language models in Lorenz and Tull | A language model is a compositional model in `DStoch`. Coarsening texts gives an abstraction exactly when the next-token kernel is lumpable. | `ProbabilisticModels.lean` |

### Between the two language papers

| Bridge | Headline | File |
|---|---|---|
| Bradley, Terilla and Vlassopoulos and Bradley and Vigneaux | The syntax category of the first is the category of texts of the second, hom for hom. Magnitude depends only on it, and is preserved by the Yoneda embedding. The two differ in the order on raw strings, the end symbol and cutoff, and Equation 8. | `EnrichedLanguageMagnitude.lean` |

### The transformer as the model being explained

`Common/LanguageModel.lean` defines `ResidualLM`: an embedding, layers that write into a residual
stream, and a softmax readout.

| Bridge | Headline | File |
|---|---|---|
| Bradley and Vigneaux | A transformer is a language model whose next-token law is the softmax of its logits. The text category and its magnitude apply. | `LLMTextMagnitude.lean` |
| Bradley, Terilla and Vlassopoulos | The semantic category of a transformer depends on its logits only up to a shift per prompt, and determines them up to that shift on every prompt short enough for the cutoff. | `EnrichedLanguageTransformer.lean` |
| Geiger | The internals form a Geiger causal model. Patching and steering apply. An exact abstraction at a prompt fixes the next-token law there. | `LLMGeiger*.lean` |
| Wanderings | Top-1 cannot see a doubling of the logits that the text metric sees. Direct and causal ablation agree only for the last layer. | `LLMWanderings*.lean` |
| Zhu | A concept edit on the hidden state is ill-defined until a complementary variable is added. | `LLMZhu.lean` |
| Lorenz and Tull | The forward pass is the token-level kernel. This bridge is nearly trivial, and its STATUS row says so. | `LLMLorenzTull.lean` |

### Reinforcement learning, reward hacking and outside libraries

| Bridge | Headline | File |
|---|---|---|
| Language model as a policy | A language model is a policy in a text MDP. Its trajectory law is Proposition 2.9 of Bradley and Vigneaux. The value of the reward `1[text = y]` is `π(y \| x)`. KL-regularized RLHF has the Gibbs optimum. | `LLMPolicy*.lean` |
| Hallucination, reward hacking | Binary grading is hackable, in Skalse's sense, against the confidence-target reward exactly when the policy set holds the abstention and an answer of confidence strictly between `0` and the target. Optimizing the proxy then scores below abstaining. | `HallucinationRewardHacking.lean` |
| Hallucination, RL for LLMs | The KL-regularized optimum under the confidence-target reward is the Gibbs policy. It answers more than the reference exactly when confidence exceeds the target. Under binary grading it does so for every positive confidence. | `HallucinationRLForLLM.lean` |
| Hallucination, language model | A transformer's next-token distribution is a base model of Kalai et al. Theorem 1 applies to it. | `HallucinationLanguageModel.lean` |
| Occupancy measures | The normalized occupancy measure of the shared MDP is a distribution, so Laidlaw et al.'s Theorem 5.1 applies to finite MDPs. | `RewardHackingOccupancy.lean` |
| Compositional RL and value iteration | The shared finite MDP embeds in the paper's category of MDPs. The optimal value of `ValueIterationOptics` is optimal in the paper's sense, a morphism bounds it from above and preserves it when onto on actions, and related policies have equal values. | `CompositionalRLValues.lean` |
| Compositional RL and reward hacking | Returns of related policies agree along a morphism, so unhackability of a proxy and a true reward moves along it, given that related policies exist. | `CompositionalRLRewardHacking.lean` |
| Countdown-Code and reward hacking | The test-pass proxy is hackable, in Skalse's sense, against exact correctness on an honest policy with success in `(0, 1)` and the always-hack policy, and unhackable on policies that never hack. The penalized reward of Eq. 3 is hackable exactly when `s < 1 − p`. | `CountdownCodeRewardHacking.lean` |
| Statistical learning theory | Interchange intervention accuracy estimated from `n` samples is within `ε` of the truth except with probability `2 exp(-2 n ε²)`. | `ExternalSLT.lean` |
| Stochastic approximation | Robbins-Siegmund convergence under Robbins-Monro step sizes, ported from Zhang's library. | `ExternalRLTheory.lean` |
| TorchLean | Our value function is the fixed point of TorchLean's Bellman operator. TorchLean's terminal states are not finite MDPs. | `ExternalTorchLean.lean` |
| Value iteration as optics, and TorchLean | Closing the backup optics of Hedges and Rodríguez Sakamoto gives TorchLean's `actionValue`, `bellmanPolicy` and `bellmanMax`, so the optic composites close to TorchLean's iterates. TorchLean's terminal pairs are optics with backward slope `0`. | `ValueIterationOpticsTorchLean.lean`, `...TorchLeanTerminal.lean` |
| Value iteration as optics, and the text MDP | On the text MDP at discount `1`, Equation 6 of Bradley and Vigneaux makes `E[R]` a fixed point of the reward-free backup but not of the backup with reward. `N` rounds compute `E[R]`, and the forward pass is the iterated step channel. | `ValueIterationOpticsLLMPolicy.lean`, `...LLMPolicyChannel.lean` |
| Value iteration as optics, and gradient-based learning | A concrete lens of `ValueIterationOptics` is a lens of `GradientLearning` over sets. | `ValueIterationOpticsGradientLens.lean` |
| Path-complete Lyapunov functions and categorical Lyapunov theory | A PCLF on a complete graph, or on any path-complete graph on finitely many nodes, gives a Lyapunov function squeezed by order isomorphisms for every mode, so each mode is stable in the sense of Ames, Moeller and Tabuada. | `LyapunovThesisCategorical.lean` |
| Categorical Lyapunov theory and discounted MDPs | The error `‖V - V^π‖` is a Lyapunov morphism for the Bellman operator, so `V^π` is stable in the sense of Ames, Moeller and Tabuada. The value-iteration optic composite has error at most `βⁿ ‖V₀ - V^π‖`. | `CategoricalLyapunovMDP.lean` |
| Categorical Lyapunov theory and Robbins-Siegmund | A nonnegative supermartingale `V (X n)` converges almost surely, the stochastic form of the Lyapunov condition. Zhang's drift hypothesis holds for strictly contracting Lyapunov functions and fails for `F = id`. | `CategoricalLyapunovRobbinsSiegmund.lean` |
| Categorical Lyapunov theory and gradient descent | On a convex quadratic the loss is a categorical Lyapunov morphism for the gradient step when `η` is at most `2` over the curvature. Above that bound the minimum is unstable. | `CategoricalLyapunovGradient.lean`, `...GradientEuclid.lean` |
| Categorical cybernetics, and gradient-based learning | Cruttwell's `Para(M)` is the general `Para` for the self-action. Fong et al.'s `Para` maps functorially to `Para(Smooth)` and the map is not faithful. The update and request of Fong et al.'s learner are those of the reverse-derivative cell reparametrised along gradient descent. | `CategoricalCyberneticsParaCell.lean`, `...ParaMap.lean`, `...Learner.lean`, `...FSTLearner.lean` |
| Categorical cybernetics, and value iteration as optics | The concrete lenses agree with the lenses of Remark 9, with composition and costate. The stochastic optics and the Bayesian lenses are analogies (mixed optics; backward map indexed by a prior). | `CategoricalCyberneticsValueIteration.lean` |
| Functorial dynamics and Markov decision processes | The Markov chain of a finite MDP under a fixed policy is a functor `B ℕ ⥤ DStoch`. Its `n`-step channel is the matrix power of the state kernel, and a start distribution evolves to `FiniteMDP.stateDistribution`. A distribution fixed by the kernel is an invariant subsystem. | `FunctorialDynamicsMDP.lean` |
| Functorial dynamics and transformers | A `ResidualLM` is a non-autonomous system on `(ℕ, ≤)`, with the layer index as time. Logits are a readout, the system is constant past the depth, and causal masking is a natural transformation. | `FunctorialDynamicsTransformer.lean` |
| Functorial dynamics and categorical Lyapunov theory | An Ames, Moeller and Tabuada `DiscreteLyapunov` function is Wang's Lyapunov data, so Ames stability gives Wang stability and metric convergence gives Wang convergence. The converse fails because Ames stability is global and Wang stability is local (counterexample not formalized). | `FunctorialDynamicsLyapunov.lean` |
| Functorial dynamics and spectral identifiability | Dhor and Chen's depth recurrence with fixed controls is a non-autonomous system on `(ℕ, ≤)` whose transition from depth `0` is the trajectory. A finite Koopman realisation makes the dictionary a natural transformation to the lifted linear recurrence. | `FunctorialDynamicsSpectral.lean` |

| Approximate games, MDP policies and approximate causal abstraction | An `ε`-selected policy (every played action in `T_ε argmax Q^π`) is `2ε/(1-γ)`-optimal; the converse fails. For exact-match scores, the causal losses add along a chain, the analogue of `T_ε (T_δ G) ⊆ T_{ε+δ} G`. No common statement is proved. | `ApproximateGamesMDP.lean`, `ApproximateGamesCausal.lean` |

### Homogenization

`Homogenization` is Rios-Sialer, *The Homogenization Problem in LLMs*. Its default behavior is an
average of scores, so it meets the language model, the Gibbs policy and the sampling bounds.

| Bridge | Headline | File |
|---|---|---|
| Bradley and Vigneaux, generation | The default behavior of a text is the average of the defaults of its children, so it is a martingale along decoding. The toy tree of Fig. B.14 checks exactly. | `HomogenizationGeneration.lean` |
| Bradley and Vigneaux, diversity | The paper's `exp H` is the order-one Hill number, the `t → 1` limit of the Tsallis-based Hill numbers. Magnitude is `#T` plus a sum of Hill-number deficits. | `HomogenizationMagnitude.lean` |
| RL for language models, xeno-reproduction | Reweighting by `exp(β ∂)` is a Gibbs tilt. The mean stray reward rises with `β`. The deviance from the reoriented default need not. | `HomogenizationTilt.lean` |
| RL for language models, mode collapse | KL-regularized RLHF homogenizes only as `β → 0`, and only when the behavior is constant on the reward's argmax set. Policy entropy need not fall monotonically in `β`. | `HomogenizationRLHF*.lean` |
| Countdown-Code, hacking as a behavior | Under a binary proxy the argmax set holds both hacks and honest passes, so the exact optimum never homogenizes the hack axis. Plain policy gradient widens the lead of the likelier tied output at every step. | `CountdownCodeHomogenization.lean` |
| Wanderings | The mean and max statistics of faithfulness residuals are the default behaviors of types `(1,1)` and `(∞,1)`. They agree exactly when the deviance is zero. | `HomogenizationWanderings.lean` |
| Sampling theory | Eq. 9 is unbiased and Hoeffding gives `2n exp(-2 N ε²)` over `n` axes. A plug-in deviance is biased (`Homogenization/PlugIn.lean`). | `HomogenizationEstimator.lean` |

### RL versus SFT

`RLvsSFT` compares KL-regularized RL with SFT on a finite set of outputs. Its tilt is the
Homogenization tilt, which is the RLHF Gibbs policy at KL weight `1/t` by definition.

| Bridge | Headline | File |
|---|---|---|
| One tilt | The RLHF Gibbs policy, the xeno-reproduction tilt, the simplex map of behavior dynamics and the natural policy gradient iterates are the same law at matching KL weights (natural policy gradient only from a base of full support). The first two identifications hold by definition. The NPG identity is the bandit case of Agarwal, Kakade, Lee and Mahajan (2021). Lean's Gibbs policy at KL weight `0` is the base, not the unregularized limit. No softmax policy is a tilt of a base with a zero. The real-valued RLHF objective is maximized off the base support. | `RLvsSFTTilt.lean` |
| Transport | For exact natural policy gradient on a tabular softmax bandit, the iterates are RLHF optima at KL weight `1/(t η)`, and each step is KL-proximal to the previous policy (known, Agarwal, Kakade, Lee and Mahajan 2021). NPG and xenoreproduction drift at most linearly in KL. Xenoreproduction keeps the starting coverage. NPG on the stray reward can lower the homogenization deviance (ours). | `RLvsSFTTiltTransport.lean` |
| Model collapse | A collapse generation is exact SFT on its own sample. In expectation, collapse obeys RL's bound of pass@k by the starting coverage, and so does sampled xenoreproduction. For at least two draws per generation, collapse loses coverage that RL keeps. | `RLvsSFTModelCollapse.lean` |

### Bayesian lenses

`BayesianLenses` is Smithe's thesis (Chapter 4) and *Bayesian Updates Compose Optically*. Bayesian
inversion lives in `DStoch`, the category that Lorenz and Tull, Bradley and Vigneaux and the
homogenization paper already use. The inversion of a composite is the lens composite of the
inversions, almost surely.

| Bridge | Headline | File |
|---|---|---|
| Lorenz and Tull | A consistent square `fL ≫ τY = τX ≫ fH` survives inversion: inference through the high-level model and through the low-level model agree almost surely. Inverting a deterministic `τ` conditions the prior on a fibre. | `BayesianLensesLorenzTull.lean` |
| Bradley and Vigneaux | The posterior over prompts given a generated text is `ρ(x) π(y \| x)` over a normalizer, lives on prefixes of the text, and inverts `n + 1` steps as one step after `n`. | `BayesianLensesTextMagnitude.lean` |
| Homogenization | The behavior distribution is the composite `llm ≫ B` at the prior. The response posterior given a behavior conditions on the score's fibre, and the prompt posterior is a two-stage inference. | `BayesianLensesHomogenization.lean` |

Two relations are analogies. The Bellman optics of `ValueIterationOptics` have a random forward pass
like a Bayesian lens, but their backward pass is an affine map indexed by a residual, not a channel
indexed by a prior. The stochastic optics are not lenses of `GradientLearning`, whose forward
pass is deterministic. Only their deterministic part is bridged, and the rest is an analogy.

### Hallucination rates and learning in the limit

| Link | What it says | File |
|---|---|---|
| Generation in the limit | The Kleinberg-Mullainathan game of `LearningInTheLimit` and the finite-error notion of `HallucinationRates` agree up to repeats and validity: generatable in the limit implies generatable with finite error. The converse holds for classes of infinite languages (deduplicate the prefix), and with `HallucinationRates.kmCountable` it proves the Kleinberg-Mullainathan theorem for texts and makes the diamond of `LearningInTheLimit` unconditional. | `LearningInTheLimitHallucinationRates.lean`, `LearningInTheLimitKM.lean` |
| Error rate of Kalai et al. | The `err` of the uniform model over the first `t` steps of a run equals the error fraction `\|W_t\| / t`. No link between the two lower bounds is proved. | `HallucinationRatesKalai.lean` |

### Learning in the limit, contrastive pairs and interventions

| Link | What it says | File |
|---|---|---|
| Valid outputs of Kalai et al. | Not the same object. Kalai et al. fix, per prompt, finite valid and error sets and measure a probability of error. `LearningInTheLimit` fixes one language and asks for unseen members of it from some round on. Both split outputs into valid and wrong, but no map between the two models is proved. | analogy |
| Contrastive pairs and interchange interventions | A pair `{x, y}` with `h x ≠ h y` and a pair of inputs of an interchange intervention both change one quantity between two runs. In an interchange intervention the roles of the two runs are known. In a contrastive pair the positive point is hidden. | analogy |

### The chain rule for KL divergence

`KLChain` writes the KL divergence between two laws of sequences as the expected sum of the
divergences of their kernels. Three formalizations meet laws of sequences: audit transcripts,
generations of recursive training, and responses written token by token.

| Bridge | Headline | File |
|---|---|---|
| Covert differential treatment | An adaptive audit, with a model that may remember, gains nothing beyond its per-turn evidence. A per-turn KL budget `κ` means `T` turns detect at level `α` only if `2 (1 - 2α)² ≤ T κ`. With `ε`-covert reply laws the bounds of the independent case hold whatever the auditor's strategy. The method is adaptive composition (Dwork, Rothblum and Vadhan 2010) with Pinsker's inequality. | `KLChainDifferentialTreatment.lean` |
| Model collapse | The datasets of recursive training diverge from fresh data by `m` times the summed expected divergence of each generation from the original. That divergence is the expected loss of entropy, so the total grows at rate `m H(p₀)` per generation up to a bounded error. | `KLChainModelCollapse.lean` |
| RL for language models | The RLHF penalty splits over tokens. The Gibbs optimum over whole responses is written token by token by kernels given by soft values, which satisfy the soft Bellman equation, and no next-token policy beats it. These facts are known (Ziebart 2010; Haarnoja et al. 2017). | `KLChainRLForLLM.lean` |

### Which circuit is it?

| Bridge | Headline | File |
|---|---|---|
| Patching as intervention | A one-hidden-layer network is a recursive Geiger causal model. The sequence's "set" patches are Geiger's interchange interventions, so its patchable model is the causal model's interchange semantics. | `WhichCircuitCausal.lean` |
| Sufficiency as IIA (input-copy abstraction) | Align the node mask with the middle variable of the input-copy abstraction "output = g(input)", where the middle variable copies the input. Mean sufficiency equals the IIA of this alignment term by term by the choice of abstraction, and is 1 iff the pairs are nonempty and every aligned interchange agrees at the output. This restates sufficiency in IIA vocabulary and does not test whether the mask computes a non-trivial intermediate variable. | `WhichCircuitCausalIIA.lean` |
| Non-identifiability | The observational score is 1 minus Méloux's circuit error. Zero error on any finite domain (weak form: the witness network is built after the domain with dead neurons on it), the counterfactual criterion over edge variants, and Boolean perfection in the duplicated-neuron network are criteria that are not identifiable. | `WhichCircuitCausalIdentifiability.lean` |
| Two hidden layers | The same holds for two hidden layers. The causal model has one variable per neuron of each layer. Patching a node mask that spans both layers is an interchange intervention, and mean sufficiency is the IIA for the input-copy abstraction aligning the mask's neurons in both layers with the input-copy middle variable. | `WhichCircuitCausalTwoHidden.lean`, `WhichCircuitCausalTwoHiddenIIA.lean` |

### Bayesian persuasion and swarm collusion

`Persuasion` is Kamenica and Gentzkow, *Bayesian Persuasion*. A peer in a swarm that sends a
message to a worker is a Sender, and the worker who updates by Bayes's rule is a Receiver.

| Bridge | Headline | File |
|---|---|---|
| Corruptors as persuaders | A Bayesian worker's cheat probability is at most `min(1, μ₀(E)/θ)` under any committed message policy. This library's tilt model of a corruptor exceeds it. | `PersuasionSwarmCollusion.lean` |
| Asking for the source | When posers can send whatever an admonisher sends, an unsourced claim leaves the worker at her prior, or moves her odds by at most `1/λ` for a poser share `λ`. A verifiable source moves her belief to one, and failing to name one is evidence that the rule is not real. | `PersuasionSwarmSources.lean` |

### One tilt across the library

The tilt `P(y) exp(t r(y)) / Z` recurs in many folders. It is the RLHF Gibbs policy at KL weight
`1/t` by definition. [`docs/UNIFYING_TILT.md`](UNIFYING_TILT.md) lists every instance with its
reward and temperature. Most inherited results are known, and the corruptor is a modeling choice of
this library.

| Bridge | Headline | File |
|---|---|---|
| The corruptor | We model a corruptor of strength `β` as a tilt, so by definition it makes the worker play the RLHF optimum for `1[cheat]` at KL weight `1/β`. On `{honest, cheat}` this is the two-point Gibbs policy, because a tilt commutes with coarse-graining. An admonisher is the RLHF optimum for honesty. At a negative KL weight the Gibbs policy need not be the optimum, and infinite strength is not the KL weight `0`. | `TiltUnified.lean` |
| Games, mean fields and tokens | The logit response of the threshold game is the Gibbs policy of the uniform law with the payoff as reward (McKelvey and Palfrey 1995). The mean-field state and the symmetric logit equilibrium are self-consistent tilts. With the reward rule unrestricted every law of full support is one, so the content is the specific reward rule. The Gibbs law of the potential game is the tilt of uniform play by the potential, and its conditional is the logit response. NPG on the gain bandit plays the logit response of precision `t η`. The next-token law of the RLHF optimum is the Gibbs policy of the reference kernel with the soft value as reward. | `TiltUnifiedGames.lean` |
| What the corruptor inherits | The corrupted law is the unique optimum of `β Pr[cheat] - KL`. It moves the worker by at most `β` in KL and every behavior by at most `√(β/2)`. Coarse-graining sharpens this to `β/4`. Beating a Bayesian worker's ceiling needs `β > 4 (ceiling - base rate)`. | `TiltUnifiedCorruptor.lean` |
| What equilibria inherit | The logit response is the unique entropy-regularized best response (Mattsson and Weibull 2002), and an equilibrium is one to itself. A mean-field state is a KL-regularized best response to its own swarm and lies within `\|J\|/4` of the solitary rate. The potential game's Gibbs law maximizes free energy. Each next-token law solves a one-step RLHF problem. | `TiltUnifiedEquilibria.lean` |

### Additional bridge clusters

Recent formalizations add several cross-folder bridge clusters; [`LeanInterp/Bridges/STATUS.md`](../LeanInterp/Bridges/STATUS.md) lists every declaration and sanity case.

| Cluster | Headline | Files |
|---|---|---|
| Steganography, covertness and jigsaw relay | Connects `KLChain`, `DifferentialTreatment`, `ModelCollapse`, `SpectralHomogenization` and `SwarmCollusion`: Cachin's bound, `tanh(ε/2)` total-variation sharpening, square-root law, Ingster second-moment identities, curation SNR, absence detection, orthogonal-subspace erasure vs. refit PCA spectral-gap crossing, generational gradient-descent filtering, and jigsaw relay cover numbers (visible submitters vs. active colluding sources). | `KLChainSteganography*.lean`, `SteganographyErasure.lean`, `SteganographyGenerations.lean`, `SteganographyJigsawRelay.lean` |
| Spectral homogenization and graph consensus | Identifies the soft diffusion channel `x ↦ x − η L x` with `AbstractionNetworks/Diffusion.lean`, proving conservation, convergence to `ker L`, Fiedler spectral rate `1 − ηℓ₂` and component-value bounds. | `SpectralHomogenizationConsensus.lean` |
| Behavior category and improvisation | Every affine re-encoding morphism `B ⟶ B'` explains its target (`ker B.score ≤ ker B'.score`), shrinks remainders, and pullback characterizations are explained by their map. | `BehaviorCategoryImprovisation.lean` |
| Applied category theory and enriched language | Realizes partially ordered commutative groups as closed monoidal preorders, proves copresheaf injectivity for free pregroups, and contrasts copresheaf separation with Preller's collapse in `FVect`. | `AppliedCategoryTheoryEnrichedLanguage.lean` |
| Breadth price and consistency-homogenization | Quantifies the KL/accuracy price of breadth caps and greedy selection, and bridges consistency constraints with homogenization dynamics and anchored/modular/takeover tilt families. | `BreadthPrice*.lean`, `ConsistencyHomogenization*.lean`, `HomogenizationAnchored*.lean`, `HomogenizationModular*.lean`, `HomogenizationTakeover*.lean`, `HomogenizationRLHF*.lean` |
| Non-linear representation, identifiability and Boolean circuits | Connects `NonLinearRepresentation`, `Identifiability` and `WhichCircuit` back to `CausalAbstraction` and `BooleanCircuits` (`NonLinearGeiger`, `IdentifiabilityGeiger`, `WhichCircuitBoolean`), and connects `PersonaGeometry` and `Persuasion` to `BehaviorDynamics`. | `NonLinearGeiger.lean`, `IdentifiabilityGeiger.lean`, `WhichCircuitBoolean.lean`, `PersonaGeometryBehavior.lean`, `PersuasionBehaviorDynamics.lean` |
| Countdown-Code bridges | Links `CountdownCode` proxy/penalized rewards to Skalse reward hackability and to homogenization limiting deviance under equal top rewards. | `CountdownCodeRewardHacking.lean`, `CountdownCodeHomogenization.lean` |

### Analogies we did not prove

Some links are analogies, not theorems. `Bridges/STATUS.md` lists each one as such. Examples are
circuit tracing in Equation 7.13 of Wanderings, which needs an assumed feature factorization, and
the link between Wanderings' faithfulness gaps and reward hackability. Another is the contrast between desired and harmful homogenization (Section 5) and a proxy versus a true reward in `RewardHacking`. Leinster and Cobbold's similarity-sensitive diversity and the Leinster-Meckes theorem relate to magnitude, and we prove no precise link.

## Shared code

Each file in `LeanInterp/Common/` imports only Mathlib. The table lists the folders that import
each file directly.

| File | What it defines | Used by |
|---|---|---|
| `DStoch` | Discrete stochastic maps (the Kleisli category of `PMF`) as a Markov category | CompositionalAbstraction, ConstructiveAbstraction, TextMagnitude, BayesianLenses |
| `Expectation` | Expected values under discrete distributions | CausalAbstraction, ConstructiveAbstraction, RewardHacking, Bridges |
| `LawvereMetric` | Distances in `[0, ∞]` with the triangle inequality, symmetry optional | TextMagnitude, EnrichedLanguage, Wanderings |
| `Information` | Shannon, Tsallis, KL, Jensen-Shannon and total variation | TextMagnitude, Wanderings, RLForLLM, RewardHacking |
| `Spectral` | Courant-Fischer counting, Cauchy interlacing, spectra as multisets | AbstractionNetworks, Wanderings |
| `GraphLaplacian` | Combinatorial and normalized Laplacians of weighted graphs | AbstractionNetworks, Wanderings |
| `LinearSCM` | Linear causal models `x = A x + n`, interventions, Stiefel matrices | AbstractionNetworks, ConstructiveAbstraction, Bridges |
| `MDP` | Finite MDPs, Bellman equations, occupancy measures | RLForLLM, RewardHacking, Bridges |
| `LanguageModel` | The transformer `ResidualLM` | Bridges |

Geiger et al.'s `CausalModel` in `LeanInterp/CausalAbstraction/CausalModel.lean` is the hub
causal model. Lorenz and Tull's open models, Zhu et al.'s models, D'Acunto et al.'s linear models,
Everitt et al.'s influence diagrams and the transformer's internals all map into it.
