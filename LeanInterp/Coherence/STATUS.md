# Status: coherence with Mathlib and external libraries

The repository defines several standard objects itself, as finite sums on finite sets. This
folder proves that each one agrees with its Mathlib counterpart, or proves the exact relation and
a counterexample where the conventions differ. Mathlib is the one pinned in `lakefile.toml`
(tag `v4.37.0-rc2`, commit `0c200c9`). No new lake dependency was added.

Status words: **proved** (a complete Lean proof), **counterexample** (a Lean proof that two
notions differ, on an instance meeting both sides' hypotheses), **sanity check** (the
hypotheses of a bridge hold in a non-degenerate case), **no counterpart** (Mathlib has no such
definition at our revision, so there is nothing to bridge).

## Inventory: home-made definitions and their library counterparts

| Ours | Mathlib counterpart | Convention difference | Bridge (Lean name) | Status |
|---|---|---|---|---|
| `klDiv` (`Common/Information.lean`) | `InformationTheory.klDiv` | Mathlib's is in `[0, ∞]` and is `∞` unless `P ≪ Q`. Ours is in `ℝ` and uses `ln (p / 0) = 0` | `Coherence.klDiv_toMeasure`, `klDiv_toMeasure_toReal`, `klDiv_toMeasure_of_isProbabilityVector` (equal under `P ≪ Q`); `klDiv_toMeasure_of_not_absCont` (Mathlib `∞` otherwise) | proved |
| same | same | Without `P ≪ Q` ours can be negative: `p = (1/2, 1/2)`, `q = (1, 0)` gives `-(ln 2)/2` | `Coherence.klDiv_disagree` | counterexample |
| `klDiv_nonneg` (needs `q > 0`) | `integral_llr_add_sub_measure_univ_nonneg` | Mathlib's Gibbs inequality needs only `P ≪ Q` | `Coherence.klDiv_weights_nonneg` (ours `≥ 0` under `P ≪ Q`) | proved |
| `totalVariationDist` | `MeasureTheory.tvDist` | Mathlib omits the factor `1/2` (values in `[0, 2]`) | `Coherence.tvDist_toMeasure`, `tvDist_toMeasure_of_isProbabilityVector` (Mathlib = 2 · ours) | proved |
| same | same | Point masses at different outcomes: Mathlib `2`, ours `1` | `Coherence.tvDist_disagree` | counterexample |
| `pinsker_finite`, `pinsker_of_absCont` | none at our revision | | none | no counterpart |
| `shannonEntropy` | none (Mathlib has `Real.negMulLog`, `Real.binEntropy`) | Ours is already a sum of `negMulLog` | `Coherence.shannonEntropy_eq_tsum_negMulLog` (equals the body of PFR's `measureEntropy`); `shannonEntropy_two_eq_binEntropy` (existing) | proved |
| `tsallisEntropy`, `Homogenization.renyiDivergence`, `hillNumber`, `giniSimpson`, `jsDivergence`, `RewardHacking.chiSq` | none | | none | no counterpart |
| `BehaviorDynamics.PrefixFiltration`, `Known` | `MeasureTheory.Filtration`, `MeasurableSpace.comap`, `Measurable` | | `PrefixFiltration.sigma`, `toFiltration`, `known_iff_measurable` | proved |
| `PrefixFiltration.condExp` | `MeasureTheory.condExp` | Mathlib's is defined up to null sets. Ours is pointwise and is `0` on a cell of mass zero | `Coherence.condExp_ae_eq` (a.e. equal, any `Q`); `condExp_eq_of_pos` (equal, full support) | proved |
| `IsMartingale` | `MeasureTheory.Martingale` | Ours: steps orthogonal to known functions. Mathlib: `E[M_j \| ℱ_i] = M_i` a.e. | `Coherence.isMartingale_iff_martingale` (no extra hypothesis) | proved |
| `IsSupermartingale` | `MeasureTheory.Supermartingale` | Ours is pointwise, so it also constrains texts of mass zero | `Coherence.IsSupermartingale.supermartingale`; converse `isSupermartingale_of_supermartingale` under full support | proved |
| same | same | Without full support the converse fails | `Coherence.supermartingale_not_isSupermartingale` | counterexample |
| `maximal_inequality` | `MeasureTheory.maximal_ineq` | Different statement shape (ours: `h`-weighted hit event; Mathlib: running maximum) | `Coherence.IsMartingale.maximal_ineq_mathlib` (Mathlib's inequality for our martingales) | proved; the two statements are not shown equivalent |
| `PrefixFiltration.IsStoppingTime`, `optional_stopping` | `MeasureTheory.IsStoppingTime`, `stoppedValue`, `Submartingale.expected_stoppedValue_mono` | | none yet | open |
| `DifferentialTreatment` Hoeffding tails | `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` (Hoeffding's lemma), `measure_sum_ge_le_of_iIndepFun` | | `sum_mul_exp_le` is already Mathlib's Hoeffding lemma on the finite measure | already coherent |
| `expectation` (`Common/Expectation.lean`) | Bochner integral `∫ f ∂P` | | `Coherence.expectation_eq_integral` | proved |
| `RewardHacking.mean`, `RewardHacking.variance` | `∫`, `ProbabilityTheory.variance` | Ours take a weight vector; the bridge uses the weights of a `PMF` | `Coherence.mean_eq_integral`, `variance_eq` | proved |
| `Homogenization.covariance` | `ProbabilityTheory.covariance` | | `Coherence.covariance_eq` | proved |
| `SwarmCollusion.productPMF`, `Homogenization.iidPMF`, `DifferentialTreatment.iidLaw` | `MeasureTheory.Measure.pi` | Three home-made product laws | `Coherence.productPMF_toMeasure`, `iidPMF_toMeasure`, `iidPMF_eq_productPMF`, `weights_iidPMF` | proved |
| `ModelCollapse.IsColumnStochastic` | `Matrix.colStochastic` | | `Coherence.isColumnStochastic_iff`, `swapChain_mem_colStochastic` | proved |
| `DStoch` (Kleisli category of `PMF`) | `CategoryTheory.KleisliCat PMF` | | `Coherence.dstochEquivKleisli`; `toKleisli_comp_ofKleisli`, `ofKleisli_comp_toKleisli` (both composites are the identity functor) | proved |
| `DStoch` copy-discard and Markov structure | `CopyDiscardCategory`, `MarkovCategory` | | the instances already use Mathlib's classes | already coherent |
| `Persuasion.concaveClosure` | none (Mathlib has `ConcaveOn`, no concave envelope) | | none | no counterpart |
| `ApproximateGames` Nash selection functions | none | | none | no counterpart |
| `CategoricalLyapunov`, `FunctorialDynamics.LyapunovStable` | none | | none | no counterpart |
| `Common/MDP.lean`, `ValueIterationOptics` | none | | `Bridges/ExternalTorchLean.lean` (existing, to a TorchLean port) | no Mathlib counterpart |
| Lenses and optics (`BayesianLenses`, `CategoricalCybernetics`, `ValueIterationOptics`) | none | | none | no counterpart |

## Sanity checks

| Bridge | Non-degenerate instance | Lean name |
|---|---|---|
| KL bridge under `P ≪ Q` | `p = (1/4, 3/4)` against the fair coin: both KL values equal and positive | `Coherence.klDiv_toMeasure_nondegenerate` |
| Pointwise `condExp` bridge under full support | uniform distribution on four texts, filtration with two-text cells at time `1` (`revealPair`) | `Coherence.condExp_eq_of_pos_nondegenerate` |
| Martingale bridge | the default-behavior process `t ↦ condExp Q b t` is a Mathlib martingale | `Coherence.condExp_martingale` |
| Doob from Mathlib | the default-behavior process of any `b ≥ 0` meets both hypotheses | `Coherence.maximal_ineq_mathlib_hypotheses` |
| Variance bridge | fair coin with the identity score: both variances `1/4` | `Coherence.variance_eq_nondegenerate` |

## External Lean libraries (surveyed 2026-12-11)

Toolchains and Mathlib pins were read from each repository's `lean-toolchain` and
`lake-manifest.json`. None was built against our Mathlib. See also `docs/RELATED_WORK.md`.

| Library | Toolchain, Mathlib pin | What overlaps with us | Conventions |
|---|---|---|---|
| [stat-lib/statlib](https://github.com/stat-lib/statlib) (Apache-2.0), successor of [RemyDegenne/testing-lower-bounds](https://github.com/RemyDegenne/testing-lower-bounds) (v4.35.0) | v4.37.0-rc1, Mathlib `31ce06ea` (2026-11-19) | `fDiv`, `renyiDiv`, `hellingerDiv`, `jensenShannon`, `statInfo`, `mutualInfo`, Bayes risk and testing lower bounds | values in `ℝ≥0∞`; KL is Mathlib's; TV reuses Mathlib's `etvDist` (no `1/2`). testing-lower-bounds' own `tv` has the `1/2`. No Pinsker |
| [teorth/pfr](https://github.com/teorth/pfr) (Apache-2.0) | v4.37.0-rc1, Mathlib `b5247b08` (2026-12-01) | `measureEntropy`, `entropy`, `condEntropy`, `mutualInfo`, `KLDiv` | entropy in nats as `∑' negMulLog` of normalized point masses (our `shannonEntropy_eq_tsum_negMulLog`); PFR's `KLDiv` is real-valued with the same `ln (p / 0) = 0` convention as ours |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) (Apache-2.0) | v4.37.0-rc1, Mathlib `9a422c5b` (2026-11-30) | Pinsker on Mathlib's `klDiv` and `etvDist` (`etvDist_sq_le_two_mul_klDiv`), `IsPureNashEquilibrium`, `IsLyapunovStable` | Mathlib conventions |
| [LeanMachineLearning/LML](https://github.com/LeanMachineLearning/LML) (Apache-2.0) | v4.37.0-rc1, via statlib | bandits: `regret`, `ucbAlgorithm`, KL decompositions | statlib conventions |
| [haraldschilly/math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis) (Apache-2.0) | v4.37.0-rc2, Mathlib `07be4bec` (2026-12-04) | `IsNashEquilibrium`, `bestResponses` | |
| [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) | v4.36.0, plus cslib and Physlib | finite Pinsker `csiszar_kullback_pinsker`, `IsMixedNash`, MDPs, absorbing Markov chains | TV with `1/2`; LICENSE carries a notice against use for training ML models |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (Apache-2.0) | v4.36.0 | `renyiDiv`, `OpticCat`, `MarkovDecisionProcess` | `renyiDiv` in `ℝ≥0∞` |

**Recommendation: depend on none of them now.** Each pins a Mathlib other than ours. A `require`
would force one Mathlib to serve two revisions and could break the whole build. The two worth
watching are statlib (divergences; closest successor of testing-lower-bounds) and PFR (entropy).
Both are on v4.37.0-rc1 with Mathlib a few days to three weeks behind ours. When either moves to
our Mathlib, a dependency becomes cheap, and the bridges here already state our definitions in
Mathlib's terms. Pinsker is the one result we would port first: TauCeti states it on Mathlib's own
`klDiv` and `etvDist`, so with `klDiv_toMeasure` and `tvDist_toMeasure` it would give our
`pinsker_of_absCont` directly.

## Open

* An `IsStoppingTime` bridge to Mathlib's `MeasureTheory.IsStoppingTime` for `toFiltration`, and
  optional stopping from Mathlib's `Submartingale.expected_stoppedValue_mono`.
* Equivalence of our `maximal_inequality` and Mathlib's `maximal_ineq` as statements.
* `DStoch.prodPMF` against `Measure.prod`.
