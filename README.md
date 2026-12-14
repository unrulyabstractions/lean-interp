# LeanInterp

Lean 4 formalizations of the theory of mechanistic interpretability, built on Mathlib.

Interpretability asks when a simple model explains what a neural network computes. Several papers
now answer that question with mathematics: causal abstraction, compositional and categorical
abstraction, sheaves of abstractions, and enriched categories of texts. We formalize these papers
in Lean, so that every definition is precise and every proof is checked by a computer. We then
connect them. Shared concepts live in one place, and **bridge** theorems relate the definitions of
different papers. The library also covers reinforcement learning for language models and the
theory of reward hacking.

The code is written for readers who know neither Lean nor the papers. Every file opens with a
plain explanation, and every result cites the paper's numbering.

## Start here

| Document | What it gives you |
|---|---|
| [`docs/READING_GUIDE.md`](docs/READING_GUIDE.md) | How to read a Lean file here, and where to start |
| [`docs/CONNECTIONS.md`](docs/CONNECTIONS.md) | A map of how the papers connect, with the headline of every bridge |
| [`docs/FINDINGS.md`](docs/FINDINGS.md) | Errors in the papers that formalizing uncovered |
| [`docs/RELATED_WORK.md`](docs/RELATED_WORK.md) | Other Lean projects adjacent to this one |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | The rules every file follows |
| [API docs](http://www.unrulyabstractions.com/lean-interp/) | Every definition and theorem, with links between names |

## Papers

| Paper | Lean namespace | Root module |
|---|---|---|
| Geiger et al., *Causal Abstraction: A Theoretical Foundation for Mechanistic Interpretability* (arXiv:2301.04709, JMLR 2025) | `CausalAbstraction` | `LeanInterp/CausalAbstraction.lean` |
| Lorenz and Tull, *Causal and Compositional Abstraction* (arXiv:2602.16612) | `CompositionalAbstraction` | `LeanInterp/CompositionalAbstraction.lean` |
| Zhu, Garrido Mejia and Janzing, *Constructive Causal Abstraction and a Case Study in Mechanistic Interpretability* (arXiv:2611.31795) | `ConstructiveAbstraction` | `LeanInterp/ConstructiveAbstraction.lean` |
| D'Acunto, Di Lorenzo and Barbarossa, *Networks of Causal Abstractions: A Sheaf-theoretic Framework* (arXiv:2509.25236) | `AbstractionNetworks` | `LeanInterp/AbstractionNetworks.lean` |
| Bradley, Terilla and Vlassopoulos, *An Enriched Category Theory of Language: From Syntax to Semantics* (arXiv:2106.07890) | `EnrichedLanguage` | `LeanInterp/EnrichedLanguage.lean` |
| Bradley and Vigneaux, *The Magnitude of Categories of Texts Enriched by Language Models* (arXiv:2501.06662) | `TextMagnitude` | `LeanInterp/TextMagnitude.lean` |
| Rios-Sialer, *Category-Theoretic Wanderings into Interpretability* (2025), sections 5 to 7 | `Wanderings` | `LeanInterp/Wanderings.lean` |
| Rios-Sialer, *The Homogenization Problem in LLMs: Towards Meaningful Diversity in AI Safety* | `Homogenization` | `LeanInterp/Homogenization.lean` |
| Fong, Spivak and Tuyéras, *Backprop as Functor* (arXiv:1711.10455), and Cruttwell et al., *Categorical Foundations of Gradient-Based Learning* (arXiv:2103.01931) | `GradientLearning` | `LeanInterp/GradientLearning.lean` |
| Capucci, Gavranović, Hedges and Rischel, *Towards Foundations of Categorical Cybernetics* (arXiv:2105.06332): `Para` on an actegory, optics, open games, with comparison maps from `GradientLearning` and `ValueIterationOptics` | `CategoricalCybernetics` | `LeanInterp/CategoricalCybernetics.lean` |
| Standard RL-for-LLM theory (no single paper): Gibbs variational principle, DPO, policy gradients, GRPO, bridged to Bradley and Vigneaux's language model | `RLForLLM` | `LeanInterp/RLForLLM.lean` |
| Skalse et al., *Defining and Characterizing Reward Hacking* (arXiv:2209.13085), Karwowski et al., Zhuang and Hadfield-Menell, Laidlaw et al., Manheim and Garrabrant, Everitt et al., Gao et al. (seven papers on reward hacking and Goodhart's law) | `RewardHacking` | `LeanInterp/RewardHacking.lean` |
| Kalai, Nachum, Vempala and Zhang, *Why Language Models Hallucinate* (arXiv:2509.04664): the Is-It-Valid reduction, arbitrary facts, poor models, and the grading of post-training | `Hallucination` | `LeanInterp/Hallucination.lean` |
| Smithe, *Mathematical Foundations for a Compositional Account of the Bayesian Brain* (arXiv:2212.12538), core: Bayesian inversion and Bayesian lenses, with *Bayesian Updates Compose Optically* (arXiv:2006.01631) | `BayesianLenses` | `LeanInterp/BayesianLenses.lean` |
| Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv:2206.04547), with the Q-learning part of *Reinforcement Learning in Categorical Cybernetics* (arXiv:2404.02688) | `ValueIterationOptics` | `LeanInterp/ValueIterationOptics.lean` |
| Mattenet, *Lyapunov theory done categorically* (PhD thesis, UCLouvain 2026; unpublished, not redistributed): Chapter 9 path-complete Lyapunov functions and extremal lifts, Chapter 2 finite sets | `LyapunovThesis` | `LeanInterp/LyapunovThesis.lean` |
| Ames, Moeller and Tabuada, *Categorical Lyapunov Theory I: Stability of Flows* (arXiv:2502.15276), and Ames, Mattenet and Moeller, *Categorical Lyapunov Theory II: Stability of Systems* (arXiv:2505.22968): settings for stability, Lyapunov morphisms, converse theorems, systems as coalgebras | `CategoricalLyapunov` | `LeanInterp/CategoricalLyapunov.lean` |
| Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes* (arXiv:2607.17455): systems as functors, invariant subsystems, eventuality filters, categorical Lyapunov principle | `FunctorialDynamics` | `LeanInterp/FunctorialDynamics.lean` |
| Ghani, *A Category Theoretic Approach to Compositional Approximation in Game Theory* (arXiv:2509.20932) | `ApproximateGames` | `LeanInterp/ApproximateGames.lean` |
| Bakirtzis, Savvas and Topcu, *Categorical Semantics of Compositional Reinforcement Learning* (arXiv:2208.13687, JMLR 26) | `CompositionalRL` | `LeanInterp/CompositionalRL.lean` |
| Behavior dynamics (our own layer, not a paper): forking mass, spontaneous-misalignment bound, Pinsker inertia, stability of xenoreproduction, interpretability bounds on alteration, for one behavior `b : Y → [0,1]`; builds on Homogenization (Rios-Sialer), Bigelow et al. (arXiv:2412.07961) | `BehaviorDynamics` | `LeanInterp/BehaviorDynamics.lean` |
| Dhor and Chen, *Intrinsic Structure: Spectral Identifiability for Mechanistic Interpretability* (arXiv:2608.10172): the forward pass as a controlled system, finite Koopman realisations, coordinate-free spectra, the modal-principal dissociation, spectral identifiability conditional on named classical lemmas, the minimax lower bound | `SpectralIdentifiability` | `LeanInterp/SpectralIdentifiability.lean` |
| Panigrahi, Wei and Zhang, *Hallucination Rates in Language Generation* (arXiv:2607.23361): generation in the limit with a rate of errors, hierarchy by rate, breadth, no repetitions | `HallucinationRates` | `LeanInterp/HallucinationRates.lean` |
| Li, Han, Jiang and Gao, *Contrastive Identification and Generation in the Limit* (arXiv:2605.06211): Gold and Angluin identification, Kleinberg-Mullainathan generation, contrastive pairs and antipodal cells, identification at every corruption budget, the closure dimension, the diamond of four criteria | `LearningInTheLimit` | `LeanInterp/LearningInTheLimit.lean` |
| Méloux, Maniu, Portet and Peyrard, *Everything, Everywhere, All at Once: Is Mechanistic Interpretability Identifiable?* (ICLR 2025, arXiv:2502.20914) | `Identifiability` | `LeanInterp/Identifiability.lean` |
| Subcircuit identifiability in the smallest Boolean MLPs (companion to the *Which Circuit is it?* toy study): orthant criteria, strict perfection, contribution equivalence, non-degenerate pattern classifications, parity widths | `BooleanCircuits` | `LeanInterp/BooleanCircuits.lean` |
| Faithfulness scores of the LessWrong sequence *Which Circuit is it?* and its toy study: counterfactual matrix symmetries, edge variants, interventional faithfulness, granularity | `WhichCircuit` | `LeanInterp/WhichCircuit.lean` |
| Sutter, Minder, Hofmann and Pimentel, *The Non-Linear Representation Dilemma* (NeurIPS 2025): input-restricted distributed abstraction and Theorem 1 | `NonLinearRepresentation` | `LeanInterp/NonLinearRepresentation.lean` |
| Bradley, *What is applied category theory?* (arXiv:1809.05923v2): pregroup grammars, vector semantics and Preller's collapse | `AppliedCategoryTheory` | `LeanInterp/AppliedCategoryTheory.lean` |
| KL chain rule on finite prefix trees: two-stage and sequential chain rules, data processing, Pinsker under absolute continuity, binary KL price, tensorization | `KLChain` | `LeanInterp/KLChain.lean` |
| Reinforcement learning versus supervised fine-tuning on finite outputs: support limits, pass@k and coverage, KL budgets, representation gradients, tabular softmax natural policy gradient | `RLvsSFT` | `LeanInterp/RLvsSFT.lean` |
| Swarm collusion study: definitions, influence budgets, mean-field coupling, threshold games, decision models, opinion boards, wars of attrition, appropriateness and reward-hacking models | `SwarmCollusion` | `LeanInterp/SwarmCollusion.lean` |
| Covert and instrumental differential treatment: covertness budgets, baseline subtraction, intent non-identifiability | `DifferentialTreatment` | `LeanInterp/DifferentialTreatment.lean` |
| Registered maxT permutation tests, naming rules and baseline-free context-contrast tests | `DifferentialTreatmentTest` | `LeanInterp/DifferentialTreatmentTest.lean` |
| Shumailov et al., *AI models collapse when trained on recursively generated data* (arXiv:2305.17493v3; Nature 631, 2024) | `ModelCollapse` | `LeanInterp/ModelCollapse.lean` |
| Khalifa, Khan et al., *Countdown-Code* (arXiv:2603.07084v3): proxy/true/penalized rewards, test harness, contamination and kappa feasibility bounds | `CountdownCode` | `LeanInterp/CountdownCode.lean` |
| Archive compression, aliasing, two-group spectra, matrix pencils, legibility, visibility maps, operator-induced norms, and the labeled open-population `Surround` sub-folder | `QueerSpectral` | `LeanInterp/QueerSpectral.lean` |
| Spectral homogenization: refit eigenvalues, order diversities, two-name tilt map and spectral mixing | `SpectralHomogenization` | `LeanInterp/SpectralHomogenization.lean` |
| Kamenica and Gentzkow, *Bayesian Persuasion* (AER 2011), Sections I to III | `Persuasion` | `LeanInterp/Persuasion.lean` |
| Rios-Sialer, *Breaking Character: Tracking Emergent Misalignment through Persona Space* | `PersonaGeometry` | `LeanInterp/PersonaGeometry.lean` |
| Ranjan, Grover and Polyzou, *Position: LLMs Must Use Functor-Based and RAG-Driven Bias Mitigation for Fairness* (arXiv:2603.07368v1) | `FunctorDebiasing` | `LeanInterp/FunctorDebiasing.lean` |
| Prentner, *Categorical AI Phenomenology: A First-Person Approach*: stochastic kernels, similarity graphs and threshold clique complexes | `CategoricalPhenomenology` | `LeanInterp/CategoricalPhenomenology.lean` |
| The category of behavior characterizations: affine re-encodings, pullbacks and invariants | `BehaviorCategory` | `LeanInterp/BehaviorCategory.lean` |
| Improvisation, translation and local coherence: closure remainders, lumpability drive, lenses, cycle holonomy and twisted rings | `Improvisation` | `LeanInterp/Improvisation.lean` |
| Seeing and doing in self-conditioning models: Bayesian update as tilt, probability-vector preservation and evidence separation | `SeeingDoing` | `LeanInterp/SeeingDoing.lean` |

Each paper's folder has a `STATUS.md`. It maps every definition and result of the paper to its
Lean name and says whether the result is proved, open or out of scope.

## Shared code and bridges

| Folder | Contents |
|---|---|
| `LeanInterp/Common/` | Concepts used by several papers, defined once: Lawvere metrics, information measures, the Markov category `DStoch`, graph Laplacians and spectra, linear causal models, finite MDPs, and a transformer language model. Each file imports only Mathlib. |
| `LeanInterp/Bridges/` | Theorems that relate two papers. Where two notions differ, a counterexample shows it. [`Bridges/STATUS.md`](LeanInterp/Bridges/STATUS.md) lists every bridge. |
| `LeanInterp/Coherence/` | Coherence checks comparing library definitions against Mathlib and external libraries. |
| `LeanInterp/External/` | Pieces ported from other Lean libraries, with attribution. |
| `external/` | Those libraries, pinned as git submodules for reference. They are not built. |

## Explorer

[`ui/index.html`](ui/index.html) is a static page that walks from a paper's claim to its Lean
code. Each flagship theorem splits into a few components, each component into a few more, down
to the declarations. Every node gives the idea, a sketch in notation, a small checked numeric
example, and the code with a link to its lines. Every other theorem opens as a skeleton built
from its docstring and dependencies. Open the file in a browser; [`ui/README.md`](ui/README.md)
says how to rebuild its data.

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

The main branch has no `sorry`, `admit` or new axiom. Every theorem is fully checked.
`VERIFICATION_LOG.md` records each independent review and its result.

## License

Apache License 2.0. See [`LICENSE`](LICENSE). Code ported from other projects keeps its own
license, listed in [`NOTICE`](NOTICE).
