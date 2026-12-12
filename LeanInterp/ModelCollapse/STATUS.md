# Status: Shumailov et al., model collapse (arXiv 2305.17493v3; Nature 631, 2024)

This folder formalizes the theory sections of *The Curse of Recursion: Training on Generated
Data Makes Models Forget* (arXiv 2305.17493v3, Section 4 and Appendix A) and of its Nature
version, *AI models collapse when trained on recursively generated data* (section "Theoretical
intuition", Theorem 3.1). Section and equation numbers are the arXiv ones unless marked Nature.
The root module `LeanInterp/ModelCollapse.lean` is imported from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`, and with no warnings.

## Setting

A generation fits a model to `Mᵢ ≥ 2` samples of the previous generation and samples the next
dataset from the fit. Section 4.1 takes a law on `n` states and the exact fit `F(p) = p`: the
next model is the vector of empirical frequencies. This is the retraining chain of
`BehaviorDynamics/Retraining.lean`, which already proves the decay `E[GS_k] = (1 - 1/m)^k GS₀`,
the martingale property of each share, and fixation. Sections 4.2 and 4.3 fit a mean and a
variance. We do not build Gaussian laws. We formalize the exact moment recursions
(`FitMoments`). Its axioms are per-step facts of recursive refitting within a location-scale
family, such as Gaussian refits from any original law with finite positive variance. They are
stated, not derived in Lean. We also build a finite chain that fits the same estimators to a two-point law (`TwoPoint.lean`). The
finite chain realizes every axiom of `FitMoments` (`twoPointMoments`).

We state limits of probabilities at finite rounds. We build no measure on infinite paths, so an
almost sure statement of the paper appears as a probability tending to `1` together with the
permanence of the event.

## Results

| Paper statement | Lean | Status |
|---|---|---|
| §4 mixing step `p_{i+1} = αp_θ + βpᵢ + γp₀` | `generationMix`, `generationLaw` | definition |
| §4 (arXiv) "we consider `αᵢ = γᵢ = 0`": this freezes the data law at `p₀` | `arxiv_parameters_freeze`, `arxiv_parameters_no_collapse`, `parameter_choices_example` | **error (typo)**, corrected to `βᵢ = γᵢ = 0` in Nature |
| §4 mixing with original data, `p₀` uniform, is the repository's `mixUniform` | `generationMix_uniform` | proved |
| §4.1 expected count of a state is `M q` | `retrain_expected_count` | proved |
| §4.1 "`q ≤ 1/M` ⇒ expected count `< 1`" | `expected_count_at_threshold`, `threshold_state_survives` | **error at `q = 1/M`**: the count is `1`; with `M = 2` the state survives one round with probability `3/4` |
| §4.1 one round loses a state with probability `(1 - q)^M`; lost states stay lost | `retrainStep_lostAt`, `retrainStep_lostAt_of_lost` | proved |
| §4.1 "the probability of losing information is `1 - q`" | `tendsto_retrain_lostAt`, `abs_retrain_lostAt_sub_le` | proved, as a limit, `M ≥ 2` |
| §4.1 "the probability of ending up at a certain state is the probability of sampling it from the original distribution" | `tendsto_retrain_fixedAt` (BehaviorDynamics) | proved, `M ≥ 2` |
| §4.1 the chain converges to a delta function with probability 1 | `tendsto_retrain_notFixed` (BehaviorDynamics), `discrete_model_collapse` | proved, as `P(not fixed) → 0`, `M ≥ 2`, with rate `(m/2)(1 - 1/m)^k GS₀` (`retrain_notFixed_le`) |
| §4.1 delta functions are absorbing, and the only absorbing states | `isAbsorbing_pointMass`, `not_isAbsorbing`, `isAbsorbing_iff` | proved |
| §4.1 "at least one absorbing state, and therefore with probability 1 it will converge to one of the absorbing states" | `swapChain_never_absorbed`, `swapChain_isColumnStochastic`, `swapChain_absorbing` | **gap**: the inference needs every transient state to reach an absorbing state (Appendix A.1 assumes it). The conclusion holds for the paper's chain |
| §4.1 footnote 3 (Nature main text): "as long as the model parameterisation allows for delta functions, we will get to it" | `smoothedRefit_never_collapses`, `smoothed_diversity_persists`, `laplaceSmooth_eq_mixUniform` | **missing condition**: as stated it fails, since Laplace smoothing has the whole simplex as parameter space and never reaches a delta function. Appendix A.1 states the needed condition; the footnote and the Nature main text omit it |
| A.1 Eq. 16: `T^k = [[Q^k, 0], [R ∑_{i<k} Qⁱ, I]]` | `absorbingMatrix_pow`, `one_sub_mul_geomSum` | proved |
| A.1 Eq. 17: `T^k → [[0, 0], [R(I - Q)⁻¹, I]]` | `tendsto_absorbingMatrix_pow`, `tendsto_geomSum`, `det_one_sub_ne_zero` | proved, under `Q^k → 0` |
| A.1 "without knowing our fitting procedure it is impossible to calculate … the average length of time before collapse" | `retrain_notFixed_le`, `sum_refit_notFixed_le` (BehaviorDynamics) | for the exact fit the repository gives the geometric rate, and `E[T] ≤ n^{M-1}` for every fit that keeps delta functions |
| §4.2 exact fit is maximum likelihood; `M/(M-1) GS(p̂)` is unbiased | `retrain_unbiased_giniSimpson` | proved |
| §4.2 `Var(Xⁿ) = σ²(1/M₀ + ⋯ + 1/M_{n-1} + 1) + O(2)` | `FitMoments.sampleVariance_eq` | proved **exactly**: the `O(2)` remainder is `0` |
| §4.2 `Var(Xⁿ) = σ²(1 + n/M)`, `E(Xⁿ) = μ` | `FitMoments.sampleVariance_const`, `twoPoint_mean` | proved |
| §4.2 Eq. 4: `E[R] = (3/2)σ²(1/M₀ + ⋯ + 1/Mₙ) + O(2)` | `FitMoments.risk_eq`, `FitMoments.risk_bounds` | exact form `σ²∑1/Mᵢ + 2σ²(1 - ∏cᵢ)` proved. First-order agreement needs `1 - cᵢ ≈ 1/(4Mᵢ)` for Gaussians, not formalized |
| §4.2 the risk diverges for a constant sample size | `FitMoments.tendsto_risk_atTop`, `tendsto_twoPoint_risk` | proved, for `Mᵢ ≤ C(i + 1)` |
| §4.2 rate of Eq. 4 for large `n` | `FitMoments.tendsto_risk_div_paperLeading` | **disagreement in regime**: exact risk / leading term `→ 2/3` |
| §4.2 "Mᵢ needs to increase superlinearly" for a finite distance | `FitMoments.bddAbove_risk_iff` | proved; the exact criterion is `∑ 1/Mᵢ < ∞` |
| §4.2 "the expected distance after n steps remains non-zero" | `FitMoments.risk_pos` | proved |
| §4 summary: "the average distance of n'th generation from the original grows and can become infinite"; Nature: "diverge arbitrarily far" | `twoPoint_distance_bounded_risk_unbounded`, `FitMoments.absErr_bounded_meanSqErr_unbounded` | **holds for the mean squared distance only**: in a chain meeting §4.3's assumptions the mean distance stays bounded |
| §4.3 Eq. 15, mean part | `noisy_meanSqErr_eq` | proved, from the recursion with vanishing cross terms (Assumptions 1 to 3) |
| A.2 Eq. 24 with Assumption 3* | `altBound_pos_iff` | proved: the per-step bound without its term `E‖ε‖² ≥ 0` (the case `ε = 0`) is positive exactly when `M Tr Σ > 4K²N` |
| Nature Theorem 3.1, `E[W₂²(N(μₙ, Σₙ), D₀)] → ∞` | `FitMoments.tendsto_risk_atTop`, `FitMoments.tendsto_meanSqErr` | proved in one dimension from the moment axioms, for Gaussian `D₀`. For other `D₀` the step `W₂² ≥ (μₙ - μ)²` (Gelbrich) is informal; `FitMoments.tendsto_meanSqErr` gives the divergence of `E[(μₙ - μ)²]` |
| Nature Theorem 3.1, `Σₙ → 0` almost surely | `FitMoments.tendsto_sdMean`, `twoPoint_notCollapsed` | partly: `E[σₙ] → 0` (informally, by Markov, `σₙ → 0` in probability; not stated in Lean) while `E[σₙ²] = σ²` (`FitMoments.varMean_eq`). In the two-point chain `P(σₖ ≠ 0) = 2⁻ᵏ` and a delta function never moves (`twoPointStep_delta`). The almost sure form for Gaussians needs the strong law of large numbers and is open here |

Sanity theorems (hypotheses hold in a non-degenerate case): `discrete_hypotheses`,
`smoothing_hypotheses`, `parameter_choices_example`, `half_block_tendsto`,
`swapChain_isColumnStochastic`, `exampleMoments_risk`, `noisy_example`, `twoPoint_hypotheses`,
`twoPointMoments`, `twoPointMoments_risk`.

## Hypotheses we added

* **Moments, not laws.** `FitMoments` takes the per-step moment facts as axioms: unbiased sample
  mean with conditional variance `σᵢ²/Mᵢ`, unbiased sample variance, `E[σᵢ₊₁] = cᵢ E[σᵢ]` with
  `0 < cᵢ < 1`, and the Cauchy-Schwarz bound on one step of the mean. For Gaussian data these are
  standard (Cochran). We do not derive them from Gaussian laws in Lean. The two-point chain
  satisfies all of them.
* **One dimension.** The Nature version states Theorem 3.1 for multivariate Gaussians. We
  formalize the one-dimensional case.
* **No path measure.** Almost sure statements appear as limits of finite-round probabilities.

## Findings

1. **arXiv parameter typo (§4).** The arXiv text takes `αᵢ = γᵢ = 0` for its models. Then
   `βᵢ = 1`, the data law never changes, and nothing collapses (`arxiv_parameters_freeze`,
   `arxiv_parameters_no_collapse`). The Nature version prints `βᵢ = γᵢ = 0`, which is what the
   models use.
2. **Boundary of the tail threshold (§4.1).** "`q ≤ 1/M` ⇒ fewer than one expected sample" fails
   at `q = 1/M`, where the expected count is `1`. At `M = 2`, `q = 1/2` the state survives one
   round with probability `3/4` (`threshold_state_survives`). The statement holds for `q < 1/M`.
   Both versions print it.
3. **One absorbing state is not enough (§4.1).** The swap chain has an absorbing state and is
   never absorbed from a transient state (`swapChain_never_absorbed`). Appendix A.1 assumes an
   absorbing chain, in which every state reaches an absorbing state. The paper's own chain does
   reach one with probability tending to `1` (`discrete_model_collapse`).
4. **Footnote 3 (Nature main text).** Allowing delta functions in the parameterisation is not
   enough. Laplace smoothing on `n ≥ 2` states never returns a delta function
   (`smoothedRefit_never_collapses`), and its expected Gini-Simpson index tends to a positive
   level (`smoothed_diversity_persists`). The argument needs a fit that returns a delta function
   on a constant sample, the hypothesis of `refit_notFixed_le`. Appendix A.1 of arXiv says the
   argument "assumes that the approximation scheme is good and can converge to delta functions";
   the footnote and the Nature main text omit this condition.
5. **Mean distance (end of §4; Nature after Theorem 3.1).** The printed formulas concern the mean
   squared distance `E[W₂²]`, and that does diverge. The mean distance does not: in the two-point
   chain `E[√R_k] ≤ (3 + √2/2) σ₀` at every `k`, and `W₂ ≤ √R` because `R` is the cost of an
   explicit coupling (`twoPointCouplingCost_eq`; Lean has no Wasserstein distance here, so this
   last step is informal), and the model freezes at a delta function with
   probability tending to `1` (`twoPoint_distance_bounded_risk_unbounded`,
   `twoPoint_notCollapsed`). The chain meets the assumptions of §4.3 with `M = 2`. It does not
   meet Theorem 3.1, which fits Gaussians. For Gaussians the moment axioms bound `E|μₙ - μ|`
   (`FitMoments.absErr_le`); informally `W₂ ≤ |μₙ - μ| + |σₙ - σ|` and `E|σₙ - σ| ≤ 2σ` then bound
   `E[W₂]`, but those two steps are not in Lean. The paper calls `R = W₂²` "the distance", so the arXiv
   sentence holds under that reading. The Nature gloss "diverge arbitrarily far" does not follow.

Remarks that are not errors:

* The variance formula of §4.2 is exact; the `O(2)` term is `0` (`FitMoments.sampleVariance_eq`).
* Eq. 4 is an expansion at fixed `n`. Its remainder grows with `n`. For a constant sample size the
  exact risk is `σ² n/M + O(1)`, so the leading term `(3/2) σ² n/M` overstates it by the factor
  `3/2` once `n ≫ M` (`FitMoments.tendsto_risk_div_paperLeading`).
* Without its term `E‖ε‖² ≥ 0`, the per-step bound of Appendix A.2 is positive only when
  `M Tr Σ > 4K²N` (`altBound_pos_iff`).
* The discrete chain loses diversity in mean (`E[GS_k] → 0`), while the Gaussian chain keeps
  `E[σₙ²] = σ²`. The difference is the estimator: the exact discrete fit is the maximum likelihood
  fit, biased by `1 - 1/M` (`retrain_unbiased_giniSimpson`). Both chains collapse in probability.

## Open

* The almost sure form `Σₙ → 0` of Nature Theorem 3.1 for Gaussians (needs the strong law of large
  numbers for `log χ²`).
* The first-order coefficient `3/2` of Eq. 4 (needs `E[χ_{M-1}]/√(M-1) = 1 - 1/(4M) + O(M⁻²)`).
* Eq. 5 (the variance of the risk) is not formalized.
* The multivariate statements (Section 4.3 in `N` dimensions, Nature Theorem 3.1) are formalized
  only through their one-dimensional mean part (`noisy_meanSqErr_eq`).

## Shared code and bridges

`Bridges/KLChainModelCollapse.lean` compares the datasets of recursive training with fresh data
from `p₀`, by the chain rule for KL divergence. The divergence over `T` generations is
`m ∑_{t<T} E[D(p_t ‖ p₀)]`, each term equals the expected loss of entropy `H(p₀) - E[H(p_t)]`,
and so the divergence grows at rate `m H(p₀)` per generation up to a bounded error
(`klDiv_selfLaw_freshLaw_bounds`, for `p₀` of full support and `m ≥ 2`).

`Bridges/RLvsSFTModelCollapse.lean` relates Section 4.1 to `RLvsSFT`. One generation is exact SFT
on the model's own sample (`refit_isUniqueMinimizer`). Like the RL optimum, a refit never leaves
the support of its model, so expected pass@k after any number of generations is at most the
starting coverage (`retrain_passAtK_le_coverage`). Unlike the RL optimum, collapse loses coverage:
for `m ≥ 2` the expected coverage of state `i` tends to `p₀(i)` (`tendsto_retrain_coverage`,
`collapse_loses_coverage_rl_keeps`).
