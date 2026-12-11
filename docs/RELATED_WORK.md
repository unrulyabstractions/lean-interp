# Related work

Lean 4 projects adjacent to ours, found on 2026-12-10 with `gh search repos` and the GitHub API. Licenses, last push and toolchains come from the GitHub API on that date. "What it formalizes" is the repository's own description unless we read the code. Only the three projects marked **submodule** are in `external/`. Our toolchain is Lean 4.37.0-rc2.

A project with a different toolchain is a reference, never a dependency. See `external/README.md` for the porting rule.

## Table

| Project | What it formalizes | License | Last push | Toolchain | Relates to |
|---|---|---|---|---|---|
| [ShangtongZhang/rl-theory-in-lean](https://github.com/ShangtongZhang/rl-theory-in-lean) **submodule** | Robbins-Siegmund almost-supermartingale convergence, stochastic approximation, Q-learning and linear TD | MIT | 2026-08-21 | v4.22.0-rc3 | `Common/Expectation.lean`, `Common/MDP.lean` |
| [YuanheZ/lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory) **submodule** | Sub-Gaussian processes, Dudley, covering numbers, Gaussian concentration, least squares rates | Apache-2.0 | 2026-07-15 | v4.32.0 | `Common/Expectation.lean`, `Common/Information.lean`, `Bridges/WanderingsGeigerInterchange.lean` |
| [lean-dojo/TorchLean](https://github.com/lean-dojo/TorchLean) **submodule** | Neural-network semantics, verification, autograd, MDPs, Bellman operators, GAE | MIT | 2026-12-09 | v4.36.0 | `Common/MDP.lean`, `LeanInterp/RLForLLM` |
| [teorth/pfr](https://github.com/teorth/pfr) | Polynomial Freiman-Ruzsa conjecture; `PFR/ForMathlib/Entropy` is a Shannon entropy library for random variables | Apache-2.0 | 2026-12-04 | v4.37.0-rc1 | `Common/Information.lean` |
| [Timeroot/Lean-QuantumInfo](https://github.com/Timeroot/Lean-QuantumInfo) | Quantum information theory | Apache-2.0 | 2026-12-10 | v4.33.0 | `CompositionalAbstraction` (quantum channels) |
| [LionSR/QICLean](https://github.com/LionSR/QICLean) | Quantum states, channels, entanglement, entropy, following Wolf | Apache-2.0 | 2026-12-10 | v4.37.0-rc2 | `CompositionalAbstraction`, `Common/Information.lean` |
| [Hayata-Yamasaki-Group/lean-quantum](https://github.com/Hayata-Yamasaki-Group/lean-quantum) | Quantum information and computation | Apache-2.0 | 2026-10-28 | v4.29.0-rc6 | `CompositionalAbstraction` |
| [google-deepmind/formal-quantum-computation](https://github.com/google-deepmind/formal-quantum-computation) | Specifying and verifying quantum programs | Apache-2.0 | 2026-11-23 | v4.35.0 | none direct |
| [Johaan70/PearlDoCalculus](https://github.com/Johaan70/PearlDoCalculus) | Pearl's do-calculus, back-door and front-door adjustment | Apache-2.0 | 2026-12-10 | v4.33.0 | `CausalAbstraction`, `Common/LinearSCM.lean` |
| [Jiyuan-Tan/CausalSmith](https://github.com/Jiyuan-Tan/CausalSmith) | Agentic framework for formally grounded causal-inference research | Apache-2.0 | 2026-10-12 | v4.33.0 | `CausalAbstraction` |
| [damast93/markovlib](https://github.com/damast93/markovlib) | Markov categories in Lean 4 and Mathlib | none | 2024-09-12 | v4.12.0-rc1 | `Common/DStoch.lean`, `CompositionalAbstraction` |
| [apellis/string-diagrams-lean](https://github.com/apellis/string-diagrams-lean) | String diagrams and monoidal supercategories | Apache-2.0 | 2026-11-28 | v4.34.1 | `CompositionalAbstraction` |
| [RemyDegenne/testing-lower-bounds](https://github.com/RemyDegenne/testing-lower-bounds) | Information theory and hypothesis testing (KL, divergences) | Apache-2.0 | 2026-10-29 | v4.35.0 | `Common/Information.lean` |
| [serhatemrecoban/LeanInfoTheory](https://github.com/serhatemrecoban/LeanInfoTheory) | Information theory over Mathlib | Apache-2.0 | 2026-12-07 | v4.33.1 | `Common/Information.lean` |
| [SamuelSchlesinger/shannon-1948-formalization](https://github.com/SamuelSchlesinger/shannon-1948-formalization) | Shannon's 1948 paper | MIT | 2026-03-02 | v4.28.0 | `Common/Information.lean` |
| [jtraverso/spectral-graph-bounds](https://github.com/jtraverso/spectral-graph-bounds) | Spectral bounds for graphs | Apache-2.0 | 2026-10-24 | v4.35.0-rc3 | `Common/GraphLaplacian.lean`, `Common/Spectral.lean` |
| [auto-res/lean-rademacher](https://github.com/auto-res/lean-rademacher) | Generalization bound by Rademacher complexity (Sonoda et al., arXiv:2503.19605) | MIT | 2026-11-20 | v4.32.0 | `Bridges/WanderingsGeigerInterchange.lean` |
| [Robby955/FormalSLT](https://github.com/Robby955/FormalSLT) | Empirical Bernstein, PAC-Bayes, Rademacher, VC, Dudley | MIT | 2026-12-03 | v4.32.2 | `Common/Expectation.lean` |
| [Lean-MoDS/StatsMLlib](https://github.com/Lean-MoDS/StatsMLlib) | Verified probability, statistics and learning theory | Apache-2.0 | 2026-11-05 | v4.35.0 | `Common/Expectation.lean` |
| [LeanMachineLearning/LML](https://github.com/LeanMachineLearning/LML) | Lean Machine Learning core library | Apache-2.0 | 2026-12-09 | v4.37.0-rc1 | `Common/Expectation.lean` |
| [optsuite/optlib](https://github.com/optsuite/optlib) | First-order optimization methods | Apache-2.0 | 2026-08-05 | v4.13.0 | none direct |
| [verified-optimization/CvxLean](https://github.com/verified-optimization/CvxLean) | Convex optimization modeling | Apache-2.0 | 2024-05-31 | v4.8.0-rc1 | none direct |
| [or4nge19/NeuralNetworks](https://github.com/or4nge19/NeuralNetworks) | Neural networks in Lean 4 | Apache-2.0 | 2026-02-12 | v4.24.0-rc1 | none direct |
| [srush/lean-transformer](https://github.com/srush/lean-transformer) | Transformer invariants (blog) | none | 2026-09-15 | v4.33.0 | none direct |
| [DakeBU/Auto-Bandit-RL-Proof-In-Sleep](https://github.com/DakeBU/Auto-Bandit-RL-Proof-In-Sleep) | Bandit and RL library and benchmark | MIT | 2026-11-17 | v4.29.1 | `Common/MDP.lean` |
| [k3nfalt/longtails](https://github.com/k3nfalt/longtails) | Automated research in mathematical optimization | Apache-2.0 | 2026-12-10 | v4.35.0-rc2 | none direct |

We did not find a Lean 4 project on magnitude of enriched categories or on cellular sheaves and sheaf Laplacians. The searches `magnitude`, `enriched category`, `sheaf laplacian` and `sheaf` returned only unrelated repositories. Mathlib has sheaves on topological spaces, which is a different object from a cellular sheaf on a graph.

## The yuanhez.github.io PDF

`https://yuanhez.github.io/docs/lean4-slt.pdf` is on the author's page for the same project as `YuanheZ/lean-stat-learning-theory` (the author is the same, Yuanhe Zhang). We treat it as that project's write-up and did not read it as a separate source. Not verified against the PDF itself.

## Causal inference and do-calculus

`PearlDoCalculus` formalizes back-door and front-door adjustment. Our `CausalAbstraction` formalizes Geiger et al.'s abstraction between causal models, with interventions as the central operation. The two meet at interventions on structural models. A bridge would need to align their model type with ours, and it targets Lean 4.33, so it is a reference only. We found no Lean 4 library of causal abstraction.

## Markov categories and string diagrams

`markovlib` is the closest to our `Common/DStoch.lean`, the Kleisli category of `PMF` as a Markov category. It is pinned to an old toolchain (v4.12.0-rc1) and has no license, so we cannot port from it. `string-diagrams-lean` gives diagram syntax for monoidal supercategories and could display the diagrams of Lorenz and Tull in `CompositionalAbstraction`.

## Entropy and information

PFR's `ForMathlib/Entropy` defines entropy of random variables and proves the chain rules. It uses the current Lean (v4.37.0-rc1), so it is the one library here that shares our toolchain family and could be considered as a real dependency later. Our `Common/Information.lean` works on finite distributions. A bridge would show that PFR's entropy of a finite-range variable equals our Shannon entropy of its law. `testing-lower-bounds` covers KL and divergences on measures, which relates to our KL and total variation.

## Magnitude and enriched categories

No Lean 4 library found. `TextMagnitude` and `Common/LawvereMetric.lean` are, as far as we can tell, the only Lean 4 formalization of magnitude for Lawvere metric spaces. Not verified beyond the searches above.

## Cellular sheaves and spectral graph theory

No cellular-sheaf library found. For spectral graph theory, `spectral-graph-bounds` proves eigenvalue bounds for graphs, and Mathlib has `SimpleGraph.lapMatrix`, which our `Common/GraphLaplacian.lean` agrees with.

## Quantum information

`Lean-QuantumInfo` and `QICLean` formalize states, channels and entropy. `QICLean` is already on our exact toolchain. Our `CompositionalAbstraction` treats quantum channels as a copy-discard category. A bridge would show that their completely positive trace-preserving maps are morphisms in our category. We have not read their definitions.

## Reinforcement learning and MDPs

Zhang's library proves the Robbins-Siegmund theorem (`ae_tendsto_zero_of_almost_supermartingale`) and convergence of Q-learning and linear TD. TorchLean defines MDPs, Bellman backups and GAE for tensors. Both relate to the MDP code of the RL-for-LLM work (`Common/MDP.lean`), which is owned by another workstream.

## Neural networks, transformers and verified ML

TorchLean is the main project here. `NeuralNetworks` and `lean-transformer` are smaller. From their descriptions, none of them formalizes interpretability; we did not read their code. This looks like open space: Geiger's interchange interventions applied to a verified network model.

## Statistical learning theory and generalization

`lean-stat-learning-theory` defines `IsSubGaussian` as Mathlib's `HasSubgaussianMGF` with a nonnegative variance proxy. Mathlib already proves Hoeffding's inequality for independent sub-Gaussian variables. `lean-rademacher` proves a Rademacher generalization bound. These give the tools for an interchange-intervention-accuracy estimate from samples.

## Optimization

`optlib` (v4.13.0) and `CvxLean` (v4.8.0-rc1) are too old to port from. `longtails` is current but targets automated research. We do not need optimization yet.

## Category theory of machine learning (papers, not Lean code)

These papers frame learning categorically. Several are formalized in this library or are being
formalized: *Backprop as Functor* (Fong, Spivak and Tuyéras) and *Categorical Foundations of
Gradient-Based Learning* (Cruttwell et al.) in `GradientLearning`, *Value Iteration is Optic
Composition* (Hedges and Rodríguez Sakamoto) in `ValueIterationOptics`, the Bayesian lens core of
Smithe's thesis in `BayesianLenses`, and *An Enriched Category Theory of Language* (Bradley,
Terilla and Vlassopoulos) in `EnrichedLanguage`. *Categorical Deep Learning* (Gavranović et al.,
ICML 2024) is a candidate for later work. The survey *Category-Theoretical and Topos-Theoretical
Frameworks in Machine Learning* (arXiv:2408.14014) maps the wider field and is a reading list
rather than a formalization target.
