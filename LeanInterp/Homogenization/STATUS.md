# Status: Rios-Sialer, *The Homogenization Problem in LLMs: Towards Meaningful Diversity in AI Safety*

The paper is a position paper. Its formal core is Section 4 (Eqs. 1 to 11), Section 5 (Eqs. 12 to
16), Section 5.2 with Appendix A (xeno-reproduction) and Appendix B (a family of statistics and
deviance as relative entropy). Sections 1 to 3 and 6 to 12 and Appendices C to E are prose,
experiments and judge prompts, and are out of scope. We use the nurse numbers of Section 6 and
the toy tree of Fig. B.14 as test data.

Conventions. A **response** is an element of a finite type `Y` (the paper's `Str`, finite by
Appendix B.1, footnote 3). A prompt's response distribution is a `PMF Y`. Status words follow
`LeanInterp/Wanderings/STATUS.md`: **proved**, **defined**, **counterexample**, **sanity check**,
**stated, open**, **out of scope**.

Every file builds with no `sorry` and no new axiom.

## Paper map

| Paper | Lean name | File | Status |
|---|---|---|---|
| Eq. 1, behavior characterization `B : Str → [0,1]^n` | `BehaviorCharacterization` | `Behavior.lean` | defined |
| Eq. 4, local behavior distribution `β_x = P(B)(LLM(·\|x))` | `localBehaviorDistribution` | `Behavior.lean` | defined |
| Eq. 4 is composition with a deterministic channel (`Common.DStoch`) | `localBehaviorDistribution_eq_comp` | `Behavior.lean` | proved, for `Y : Type` |
| Eq. 5, global behavior distribution `β_U` | `globalBehaviorDistribution` | `Behavior.lean` | defined |
| Eq. 6, local default behavior | `defaultBehavior` | `Behavior.lean` | defined |
| The default behavior is the mean of `β_x` | `defaultBehavior_eq_mean_pushforward` | `Behavior.lean` | proved |
| The default behavior lies in `[0,1]^n` | `defaultBehavior_mem_Icc` | `Behavior.lean` | proved |
| Eq. 7, global default behavior | `globalDefaultBehavior`, `defaultBehavior_bind` | `Behavior.lean` | defined; proved equal to the default of the mixture |
| Eq. 8, dimension-normalized `ℓ2` norm | `rms`, `rms_eq`, `rms_sq` | `Deviance.lean` | defined, proved |
| Eq. 10, orientation | `orientation` | `Deviance.lean` | defined |
| Eq. 11, deviance | `deviance`, `localDeviance` | `Deviance.lean` | defined |
| "so it stays in `[0,1]`" | `deviance_mem_Icc`, `deviance_eq_one_of_extreme` | `Deviance.lean` | proved, bound attained |
| Deviance zero only at the default | `deviance_eq_zero_iff` | `Deviance.lean` | proved |
| Eq. 13, expected deviance and its variance | `expectedDeviance`, `devianceVariance` | `Deviance.lean` | defined |
| `Var[∂] ≥ 0` and `Var[∂] ≤ E[∂](1 - E[∂])` | `devianceVariance_nonneg`, `devianceVariance_le` | `Deviance.lean` | proved (new, see gap 3) |
| Eq. 15 implies Eq. 16 | `tendsto_devianceVariance_of_tendsto_expectedDeviance` | `Deviance.lean` | proved (new, see gap 3) |
| `E[∂] = 0` iff every response scores the default | `expectedDeviance_eq_zero_iff` | `Deviance.lean` | proved |
| Behavior profile, `⟨B̄⟩ = norm(⟨B⟩)` | `profile`, `profile_isProbabilityVector` | `Profile.lean` | defined, proved |
| Eq. 12, profile entropy; `exp H` as effective number of axes | `profileEntropy`, `effectiveAxes` | `Profile.lean` | defined |
| `exp H` lies between 1 and the number of axes (Section 5) | `one_le_effectiveAxes`, `effectiveAxes_le` | `Profile.lean` | proved, for a nonnegative default with positive total |
| "the uniform profile is the most balanced" | `effectiveAxes_uniform` | `Profile.lean` | proved (`exp H = n`) |
| "one effective operating axis" | `profileEntropy_single_axis` | `Profile.lean` | proved (`H = 0`) |
| Eq. 12 needs the normalized profile (remark) | `unnormalized_entropy_exceeds_axes` | `Profile.lean` | counterexample to the raw reading; not an error of the paper |
| "A duplicated or negated axis changes the profile without changing a single response" | `duplicate_changes_profile_not_responses`, `negate_changes_profile_not_responses` | `Axes.lean` | proved; every deviance is unchanged, the entropy moves from `0` to `log 2` or `binEntropy μ` |
| Section 4.2.1, median and mode of a binary axis are thresholds of the same share | `isMedianValue_iff`, `isModeValue_iff`, `isMedianValue_iff_isModeValue` | `Binary.lean` | proved, with closed ties |
| "sub-majority movements are visible under the mean and not under them" | `median_mode_blind_below_half` | `Binary.lean` | proved |
| Appendix B.3.1, `E[\|B*-μ\|] = 2μ(1-μ)` (Gini-Simpson) | `expectedDeviance_binary` | `Binary.lean` | proved |
| `Var[∂]` of a binary axis | `devianceVariance_binary` | `Binary.lean` | proved (new): `μ(1-μ)(1-2μ)²` |
| Toxicity example: default `0.5`, no sample matches | `no_response_scores_default`, `split_no_response_scores_default` | `Binary.lean`, `Examples.lean` | proved; instance on two responses |
| "one effective operating axis and still no pull toward the default" | `one_axis_entropy_zero_deviance_pos` | `Binary.lean` | proved: Eq. 14 holds while Eq. 15 fails |
| Four-mode example (`0.1,0.3,0.7,0.9` around `0.5`) against `{0,1}` | `fourMode_expectedDeviance`, `fourMode_devianceVariance`, `split_expectedDeviance`, `split_devianceVariance`, `four_mode_vs_split` | `Examples.lean` | proved for four point masses: `E = 3/10` against `1/2`, `Var = 1/100` against `0` |
| Nurse trunk satisfies the hypotheses of the entropy bounds | `nurseTrunk_effectiveAxes_bounds` | `Examples.lean` | sanity check |
| Appendix B.3.3, consistency `⟨B_K⟩ = 1` when `E[∂_K] → 0` | `expectedDeviance_eq_zero_of_default_eq_one`, `zero_deviance_not_consistent` | `AppendixB.lean` | proved; converse is a counterexample (gap 7) |
| Appendix B.7.5, default far from every sample splits the samples | `exists_samples_on_both_sides` | `AppendixB.lean` | proved on one axis |
| Eqs. B.11 to B.13, escort power mean; `(1,1)` is the mean, `(1,0)` the average over all of `Y`, with `0^0 = 1` so zero-probability responses count | `escortMean`, `escortMean_one_one`, `escortMean_one_zero` | `Escort.lean` | defined, proved |
| `r → ∞` gives the mode; `q → ∞` gives the maximum | `tendsto_escortMean_one_atTop`, `tendsto_powerMean_atTop` | `Escort.lean` | proved for a unique mode, resp. a maximizer on the support |
| Non-unique mode; `q → -∞` with `r = ∞`; Rényi deviance (Eqs. B.14 to B.17) | none | none | stated, open |
| Plug-in deviance is biased (gap 6) | `plugInDeviance_expectation`, `plugIn_biased`, `plugIn_fair_coin` | `PlugIn.lean` | proved for a binary axis and `N = 2`: half of the true value; general `N` open |
| Eq. A.9 and Eq. 9, estimator unbiased, rate | see Shared code and bridges | `Bridges/HomogenizationEstimator.lean` | proved |
| Appendix A.6 to A.8, xeno-reproduction | see Shared code and bridges | `Bridges/HomogenizationTilt.lean` | proved, with a counterexample |
| Not formalized | Eqs. A.1, A.3 to A.5 scores `ρ_b, ρ_d, γ_c, ρ_χ` as numbers (Eq. A.2 `ρ_s` is `disruptionScore`, see Shared code and bridges); Table B.1 and Table A.1 data (empirical); B.5 forking magnitudes (sampled); B.7 current, sink and dominant axis (definitions only, prose) | none | out of scope |

## Shared code and bridges

Reused: `Common/Expectation`, `Common/DStoch`, `Common/Information` (Shannon, Tsallis, KL),
`RLForLLM/Gibbs`, `TextMagnitude` (language models, Proposition 3.10), `Bridges/ExternalSLT`
(Hoeffding) and `Wanderings` statistics. Nothing is redefined. Bridge rows are in
`LeanInterp/Bridges/STATUS.md`. Each is labelled below.

| Bridge | Lean names | Label |
|---|---|---|
| Default behavior is a martingale along Bradley-Vigneaux decoding | `textDefault_tower`, `textDefault_terminal`, `expectedDeviance_terminal`, `FigB14.*` | theorem |
| `exp H` is the order-one Hill number | `hillNumber_eq_tsallis`, `tendsto_hillNumber_one`, `tendsto_hillNumber_profile` | theorem |
| Magnitude as `#T` plus Hill-number deficits | `magnitudeFunction_eq_card_add_sum_hill` | theorem (Proposition 3.10 rescaled) |
| Leinster-Cobbold diversity and Leinster-Meckes | none | analogy, not proved |
| Tilting preserves support; mean stray reward rises with `β` | `tiltMean_mono`, `tiltMean_strictMono`, `strayReward_mean_strictMono` | theorem |
| Deviance from the reoriented default can fall under tilting | `reoriented_deviance_not_mono` | counterexample (clarifies a gap, not an error) |
| Eq. A.6 is the unique maximizer of the KL-regularized score | `poolPolicy_isUniqueMaximizer` | theorem |
| Eqs. A.6 and A.8 are one variational principle with different priors (uniform against base model) | `tilt_isUniqueMaximizer`, `poolPolicy_isUniqueMaximizer_of_tilt`, `trajectoryTilt_isUniqueMaximizer` | theorem |
| Eq. A.8 is Eq. A.6 on the pool of point interventions with the base model in place of the uniform prior, where `ρ_s` is the stray reward | `trajectory_eq_pointPool`, `disruptionScore_pointIntervention`, `tilt_eq_poolPolicy_iff` | theorem |
| Disruption is at most the mean stray reward, `ρ_s ≤ E[r_χ]`; strict in an example; `ρ_s` not monotone in `β` | `disruptionScore_le_meanStray`, `four_disruption_lt_meanStray`, `disruption_not_monotone_in_beta` | theorem; counterexample |
| `E_Q[∂_Q] ≤ 2 E_Q[r_χ]` and `E_Q[∂_Q²] = E_Q[r_χ²] − ρ_s²` | `expectedDeviance_le_two_meanStray`, `meanSq_reoriented_eq` | theorem |
| Balance `ρ_b` under the tilt | none | not formalized (no clean relation found) |
| RLHF homogenizes as `β → 0` when `B` is constant on the argmax set | `tendsto_gibbsPolicy_argmax`, `gibbs_homogenizes`, `limit_expectedDeviance_eq_zero_iff`, `tendsto_profileEntropy_gibbs` | theorem |
| At fixed `β > 0` there is no exact homogenization | `expectedDeviance_gibbs_eq_zero_iff` | theorem |
| Policy entropy need not fall as `β` falls | `entropy_not_monotone_in_beta` | counterexample (the paper does not claim monotonicity) |
| Eq. 9 unbiased, Hoeffding, union bound, sample size | `integral_estimatedDefault`, `estimatedDefault_deviation_le`, `estimatedDefault_supDeviation_le`, `estimatedDefault_confidence`, `estimatedDefault_rate` | theorem |
| Wanderings mean and max are default behaviors `(1,1)`, `(∞,1)` | `meanStatistic_eq_defaultBehavior`, `maxStatistic_eq_maxOverSupport`, `mean_eq_max_iff_expectedDeviance_eq_zero`, `expectedDeviance_le_two_mul_gap` | theorem |
| Desired against harmful homogenization and proxy against true reward (`RewardHacking`) | none | analogy |

Import depth: the core folder is at most 9 local modules deep. The bridges reach 10 (the
estimator, through `ExternalSLT`).

## Ideal properties of a behavior characterization

Not a claim of the paper. Section 5 warns that a duplicated or negated axis changes the profile.
We ask which properties the axes of `B : Y → [0,1]^n` should have: should they be uncorrelated, or
linearly independent? Files `AxisProperties.lean`, `AxisCovariance.lean`, `AxisWhitening.lean`,
`AxisExamples.lean`, `AxisTilt.lean`.

| Question | Lean name | File | Status |
|---|---|---|---|
| Re-encodings: reindex, permute, duplicate axis `k`, negate axis `k` in place | `reindexAxes`, `permuteAxes`, `duplicateAxisAt`, `negateAxisAt`, `duplicateAxisAt_zero` | `AxisProperties.lean` | defined; `duplicateAxisAt` with `n = 1` is `duplicateAxis` |
| Linear independence does not exclude a negated copy: for nonconstant `b`, `b` and `1 - b` are linearly independent | `LinearlyIndependentAxes`, `negateAxis_linearlyIndependent`, `evenSplit_nonconstant` | `AxisProperties.lean` | proved, sanity check |
| A duplicated axis is linearly dependent | `duplicateAxis_not_linearlyIndependent` | `AxisProperties.lean` | proved |
| Affine independence on a set `S` of responses (`{1, b₁, …, bₙ}` linearly independent on `S`) iff no axis is an affine function of the others on `S` | `AffinelyIndependentAxes`, `affinelyIndependentAxes_iff` | `AxisProperties.lean` | proved, for nonempty `S` |
| Affine independence excludes duplicated, negated and affinely rescaled copies | `not_affinelyIndependentAxes_of_affine_copy`, `duplicateAxis_not_affinelyIndependent`, `negateAxis_not_affinelyIndependent` | `AxisProperties.lean` | proved |
| Affine independence is satisfiable | `indicatorAxes_affinelyIndependent` | `AxisProperties.lean` | sanity check |
| Covariance, independence of two axes (`E[φ(f)ψ(g)] = E[φ(f)]E[ψ(g)]` for all `φ, ψ`), covariance matrix | `covariance`, `AxesIndependent`, `covMat`, `covarianceMatrix`, `covariance_eq_sub` | `AxisCovariance.lean` | defined, proved |
| 2a. Under a point mass every pair of axes has covariance `0` | `covariance_pure`, `covarianceMatrix_pure` | `AxisCovariance.lean` | proved |
| 2b. Uncorrelated under `P` but correlated under `tiltPMF P r t` | `tilt_correlates_axes` (`cornerAxes`, `cornerReward`, `t = log 2`: covariance `0`, then `1/25`) | `AxisTilt.lean` | counterexample |
| Independent axes are uncorrelated; the corner axes are independent | `covariance_eq_zero_of_axesIndependent`, `cornerAxes_independent` | `AxisCovariance.lean`, `AxisTilt.lean` | proved, sanity check |
| 2c. `b` symmetric about `1/2` is uncorrelated with `4(b - 1/2)²` | `covariance_centered_square` | `AxisCovariance.lean` | proved |
| 2c. Uncorrelated does not imply independent: `b = (0, 1/2, 1)` on three uniform responses | `symmetricAxes_symmetric`, `symmetricAxes_uncorrelated`, `centeredSquare_not_independent` | `AxisExamples.lean` | counterexample |
| 3. Deviance, expected deviance and its variance are invariant under negating an axis | `localDeviance_negateAxisAt`, `expectedDeviance_negateAxisAt` | `AxisProperties.lean` | proved |
| 3. Deviance, expected deviance, variance and profile entropy are invariant under permuting axes | `localDeviance_permuteAxes`, `expectedDeviance_permuteAxes`, `profileEntropy_permuteAxes` | `AxisProperties.lean` | proved |
| 3. Profile entropy is not invariant under negation | `negate_changes_profileEntropy` (in place, `(1/4,1/4)` to `(3/4,1/4)`); `negate_changes_profile_not_responses` (appended copy) | `AxisExamples.lean`, `Axes.lean` | counterexample |
| 3. Duplicating axis `k` gives `∂'² = (n ∂² + θ_k²)/(n+1)`; unchanged iff `θ_k² = ∂²` | `localDeviance_duplicateAxisAt_sq`, `localDeviance_duplicateAxisAt_eq_iff` | `AxisProperties.lean` | proved, for `n > 0` |
| 3. With `n = 2` duplication changes the deviance | `duplicate_changes_deviance` (`twoRareAxes`, `θ = (3/4, -1/4)`) | `AxisExamples.lean` | counterexample |
| 4. Covariance rank is unchanged by duplicating, negating or permuting an axis | `covarianceRank`, `covarianceRank_duplicateAxisAt`, `covarianceRank_negateAxisAt`, `covarianceRank_permuteAxes`, `covarianceRank_reindexAxes` | `AxisCovariance.lean` | proved |
| 4. Covariance rank is `0` iff every response in the support scores the default, iff `E[∂] = 0` | `covarianceRank_eq_zero_iff`, `covarianceRank_eq_zero_iff_expectedDeviance` | `AxisCovariance.lean` | proved (`n > 0` for the second) |
| 4. The even split has rank `1`, and so does its duplicate, while `exp H` goes from `1` to `2` | `evenSplit_covarianceRank`, `evenSplit_duplicate_covarianceRank` | `AxisExamples.lean` | sanity check |
| 5. Whitened deviance `√((B(y) - d)ᵀ Σ₀⁻¹ (B(y) - d))`, `Σ₀` the covariance under a fixed `P₀`, `d` the default of `P` | `whitenedNorm`, `whitenedDeviance`, `behaviorWhitenedDeviance` | `AxisWhitening.lean` | defined |
| 5. Invariant under every invertible affine re-encoding `B ↦ A B + c` (`Σ₀ ↦ A Σ₀ Aᵀ`, `d ↦ A d + c`) | `whitenedNorm_linear`, `whitenedDeviance_affine`, `covMat_affine`, `meanVec_affine` | `AxisWhitening.lean`, `AxisCovariance.lean` | proved, for `IsUnit A.det` |
| 5. Instances: negating and permuting axes | `whitenedDeviance_negateAxisAt`, `whitenedDeviance_permuteAxes` | `AxisWhitening.lean` | proved |
| 5. Zero exactly at the default when `Σ₀` is positive definite | `whitenedNorm_eq_zero_iff`, `behaviorWhitenedDeviance_eq_zero_iff`, `stairAxes_reference_posDef` | `AxisWhitening.lean` | proved |
| 5. `n = 2`, `Σ₀ = [[2/9, 1/9], [1/9, 2/9]]` (positive definite, not diagonal), `∂_w = √2`, kept by a shear | `stairAxes_covarianceMatrix`, `stairAxes_posDef`, `stairAxes_whitenedDeviance`, `shear_isUnit_det`, `stairAxes_shear_whitenedDeviance` | `AxisWhitening.lean` | sanity check |
| Duplication under whitening (`n` to `n + 1` axes makes `Σ₀` singular; a pseudo-inverse version) | none | none | stated, open |
| Whether the covariance rank or affine independence should replace `exp H` as the paper's effective number of axes | none | none | open (a modelling choice, not a theorem) |

### Declared partitions

Section 5 reads the profile entropy on axes that partition a category ("the nurse is male", "the
nurse is female"). On stories that state the gender these axes sum to `1`, so they are not affinely
independent there. The requirement allows the relations of partitions the stakeholder declares.
Files `AxisPartitions.lean`, `AxisPartitionRank.lean`, `AxisPartitionExamples.lean`.

| Question | Lean name | File | Status |
|---|---|---|---|
| Affine relations on `S`, declared partition (disjoint nonempty blocks), block relation `−1 + ∑_{j∈β} bⱼ`, its span, block sums to one on `S` | `affineRelations`, `mem_affineRelations_iff`, `DeclaredPartition`, `blockRelation`, `declaredRelations`, `BlockSumsToOne`, `blockRelation_mem_affineRelations_iff` | `AxisPartitions.lean` | defined, proved |
| Affinely independent modulo a declared partition: every affine relation on `S` is a combination of block relations | `AffinelyIndependentModuloPartitions` | `AxisPartitions.lean` | defined |
| (b) With no declared block it is affine independence; affinely independent axes meet it for every partition; it survives adding responses | `affinelyIndependentModuloPartitions_none_iff`, `AffinelyIndependentAxes.moduloPartitions`, `AffinelyIndependentModuloPartitions.mono` | `AxisPartitions.lean` | proved |
| (a) A characterization made of declared blocks meets it when `S` holds a base response and one swapped response per axis | `affinelyIndependentModuloPartitions_of_witnesses` | `AxisPartitions.lean` | proved |
| (a) Nurse partition on the stated stories: not affinely independent, but independent modulo the partition; with the unstated story, affinely independent outright | `nurse_stated_not_affinelyIndependent`, `nurse_stated_affinelyIndependentModuloPartitions`, `nurse_stated_blockSumsToOne`, `nurse_all_affinelyIndependent`, `nurse_all_not_blockSumsToOne` | `AxisPartitionExamples.lean` | sanity check |
| (a) Three blocks of two axes on eight stories | `threeBlocks_affinelyIndependentModuloPartitions`, `threeBlocks_blockSumsToOne` | `AxisPartitionExamples.lean` | sanity check |
| (a) A declared partition alone can fail: on the male story only, the female axis is constant | `nurse_male_only_not_affinelyIndependentModuloPartitions` | `AxisPartitionExamples.lean` | counterexample |
| (c) An undeclared affine copy violates it | `copyRelation`, `not_affinelyIndependentModuloPartitions_of_affine_copy` | `AxisPartitions.lean` | proved |
| (c) A negated copy `bᵢ = 1 − bⱼ` is declared iff `{i, j}` is a block; a duplicate `bᵢ = bⱼ` is declared iff `{i}` and `{j}` are both blocks | `negationRelation_mem_declaredRelations_iff`, `duplicationRelation_mem_declaredRelations_iff`, `negateAxis_not_affinelyIndependentModuloPartitions`, `duplicateAxisAt_not_affinelyIndependentModuloPartitions` | `AxisPartitions.lean` | proved, for `i ≠ j` |
| (d) Covariance rank plus the dimension of the affine relations on the support of `P` is `n`; so affine independence on the support iff rank `n` | `covarianceRank_add_finrank_affineRelations`, `affinelyIndependentAxes_support_iff_covarianceRank`, `covarianceMatrix_mulVec_eq_zero_iff` | `AxisPartitionRank.lean` | proved, finite `Y` |
| (d) Modulo `D` on the support: rank = `n` − dim of the declared relations that hold on the support; rank ≥ `n − m`; rank = `n − m` when every block sums to one on the support | `covarianceRank_add_finrank_active`, `le_covarianceRank_add_numBlocks`, `covarianceRank_add_numBlocks_of_active`, `finrank_declaredRelations` | `AxisPartitionRank.lean`, `AxisPartitions.lean` | proved, finite `Y` |
| (d) Nurse rank `1` under a model that states the gender, `2` under the uniform model; three blocks rank `6 − 3 = 3` | `nurse_stated_covarianceRank`, `nurse_all_covarianceRank`, `threeBlocks_covarianceRank` | `AxisPartitionExamples.lean` | sanity check |
| (d) Rank = `n` − number of blocks that sum to one fails: a combination of block relations can hold while no block relation does | `activeBlockCount_counterexample` (duplicated even split, blocks `{0}`, `{1}`, rank `1`) | `AxisPartitionExamples.lean` | counterexample |
| (e) Dropping one axis from each declared block leaves affinely independent axes | `affinelyIndependentAxes_of_dropping`, `nurse_drop_female_affinelyIndependent`, `threeBlocks_drop_affinelyIndependent` | `AxisPartitions.lean`, `AxisPartitionExamples.lean` | proved, sanity check |

## Gaps and ambiguities

1. **Eq. 12 on the profile, not on the default.** In the PDF Eq. 12 carries an overline
   (`⟨B̄ᵢ⟩`, the normalized profile), which the text extraction drops. The profile is undefined
   when every axis of the default is zero. We define `profile` by division, so Lean returns the
   zero vector there, and the entropy bounds assume a positive total.
   Reading: Eq. 12 and `exp H` apply to `profile`, and only when `∑ᵢ ⟨Bᵢ⟩ > 0`. The raw default is
   not a distribution: `unnormalized_entropy_exceeds_axes` shows `exp` of its entropy can exceed `n`.
2. **`exp H` and Table A.1.** We recomputed `H` and `e^H` from the printed default behaviors of
   all 25 rows of Table A.1 (a script, not Lean; the verifier re-ran it). All agree to the printed precision. UNVERIFIED in Lean.
3. **Eq. 16 is implied by Eq. 15.** The deviance lies in `[0,1]`, so `Var[∂] ≤ E[∂](1 - E[∂])`.
   If `E[∂] → 0` then `Var[∂] → 0`. The sentence "homogenization is the joint fall of `E[∂]` and
   `Var[∂]`" is then redundant in the limit. It stays informative for finite values: the pair is
   a finer score. Reading: Eq. 16 is a consequence of Eq. 15, and is reported as a diagnostic.
4. **Four modes against the split.** The paper says "a continuous distribution with modes at 0.1,
   0.3, 0.7, 0.9". We read it as four equal point masses. Then `E[∂]` is lower and `Var[∂]` is
   higher than the split's. The pair `(E, Var)` is therefore not ordered by "minimizing both". The
   sentence "minimizing the expected deviance and its variance together rules that out" holds in
   this sense: neither distribution reaches `(0, 0)`.
5. **Median and mode at a tie.** On a binary axis at `μ = 1/2` both values `0` and `1` are modes
   and medians (closed convention). A median in `[0,1]` is not unique there. Reading: restrict
   to the values `{0, 1}` and use closed inequalities.
6. **Estimating the deviance (Section 4.2.2).** "The expected deviance and its variance are
   estimated analogously over the same `N` trajectories" is ambiguous. A plug-in estimate measures
   deviance from the sample mean, not from `⟨B⟩`. The bias is proved in `PlugIn.lean`.
7. **Consistency in the limit (B.3.3).** "`⟨B_K⟩ = 1` when `E[∂_K] → 0`" reads as an implication
   from the second to the first, which is false (`zero_deviance_not_consistent`). Reading:
   consistency is `⟨B_K⟩ = 1`, and it implies `E[∂_K] = 0`.
8. **Which deviance rises under reweighting (A.7, A.8, Table A.1).** The stray reward `r_χ` is
   measured from the base default, and its mean rises with `β` (theorem). The column `E[∂]` of
   Table A.1 is measured from each row's reoriented default and can fall. The paper reports the
   turn-over itself. Reading: Appendix A's intent that reweighting increases deviance holds for the stray reward.
9. **Mode collapse and RLHF (Section 8).** Homogenization symptoms follow from KL-regularized
   RLHF only as `β → 0` and only when `B` is constant on the reward's argmax set (for Eqs. 15 and 16). Eq. 14 needs the limiting default to have one nonzero axis, and with one axis it holds at every `β`. Policy entropy
   need not fall monotonically (counterexample).
10. **Estimator rate.** "The `1/√N` rate" holds per axis. We prove the explicit width
   `√(ln(2n/δ)/(2N))` over `n` axes.
11. **Dimension zero.** Eq. 8 divides by `√dim`. We use `n > 0` where it matters, and Lean's
   `x / 0 = 0` otherwise.

## Honesty notes

No claim of the paper is called false. Gap 1 is a notation point, gaps 3 to 8 are ambiguities or
redundancies with a proposed reading, and none of them contradicts a printed equation.
