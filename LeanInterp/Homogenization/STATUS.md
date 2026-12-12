# Status: Rios-Sialer, *The Homogenization Problem in LLMs: Towards Meaningful Diversity in AI Safety*

The paper is a position paper. Its formal core is Section 4 (Eqs. 1 to 11), Section 5 (Eqs. 12 to
16), Section 5.2 with Appendix A (xeno-reproduction) and Appendix B (a family of statistics,
deviance as relative entropy, the dynamics of meaning and populations of agents). Sections 1 to 3
and 6 to 12 and Appendices C to E are prose, experiments and judge prompts, and are out of scope.
We use the nurse numbers of Section 6 and the toy tree of Fig. B.14 as test data.

Source. The formalization follows the LaTeX source of the paper repository `papers/homo` at commit
`4cfcb8a82370dcd54ec1537514df41d4419c6a36` (2026-12-11), with equation, table and section numbers
from its compiled `build/facct.aux`. Earlier rows were made from the PDF of 2026-12-10, which lacks
Appendix B.9. We checked every appendix reference in this file against that commit. The order is
B.1 trees of strings, B.2 contextuality, B.3 theoretical touchpoints, B.4 linguistic metrics, B.5
generalizing the default, B.6 generalized diversities, B.7 dynamics of meaning, B.8 illustrative
example, B.9 populations of agents (new), B.10 behavior-axis specification. Numbers that existed
in the old PDF (B.3.1, B.3.3, B.7.5, Eqs. B.2, B.11 to B.17, Fig. B.14, Table A.1) are unchanged.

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
| Non-unique mode; `q → -∞` with `r = ∞` | none | none | stated, open |
| Rényi deviance (Eqs. B.14 to B.17) | see Appendix B.6 below | `Renyi.lean` | proved where it holds; one misprint (E1) |
| Plug-in deviance is biased (gap 6) | `plugInDeviance_expectation`, `plugIn_biased`, `plugIn_fair_coin`; general `N`: `expectation_plugInMeanDeviance_binary`, `plugIn_bernoulli_general`, `plugIn_two_draws_agree` | `PlugIn.lean`, `MeasurementBinary.lean` | proved for a binary axis: mean `(1 - 1/N) E[∂]` for every `N ≥ 1`; at `N = 2` half of the true value |
| Eq. A.9 and Eq. 9, estimator unbiased, rate | see Shared code and bridges | `Bridges/HomogenizationEstimator.lean` | proved |
| Appendix A.6 to A.8, xeno-reproduction | see Shared code and bridges | `Bridges/HomogenizationTilt.lean` | proved, with a counterexample |
| Not formalized | Eqs. A.1, A.3 to A.5 scores `ρ_b, ρ_d, γ_c, ρ_χ` as numbers (Eq. A.2 `ρ_s` is `disruptionScore`, see Shared code and bridges); Table B.1 and Table A.1 data (empirical); B.7 figures from the simplified per-prefix pipeline (sampled). The B.7 and B.8 definitions and claims are in the Appendix B.7 section below | none | out of scope |

## Measuring the deviance from samples and through a noisy judge (our addition to Section 4.2.2)

Files `Measurement.lean`, `MeasurementBinary.lean`, `MeasurementNoise.lean`,
`MeasurementNoiseMean.lean`. `E[∂²]` is `meanSqDeviance` (Appendix B.9.1). Draws are independent
(`iidPMF`, the product law on `Fin N → Y`); the noise is a finite distribution drawn
independently per scored response, with mean zero on every axis (`JudgeNoise`).

| Claim | Lean name | Status |
|---|---|---|
| Pairwise identity `E[∂²] = (1/2) E[RMS(B(y) - B(y'))²]`, `y, y'` independent from `P` | `meanSqDeviance_eq_half_pair`, `expectation_pair_rms_sq` | proved (any score function) |
| Draws `i ≠ j` of `iidPMF` have the product law | `expectation_iidPMF_pair`, `expectation_iidPMF_mul` | proved |
| U-statistic `(1/(N(N-1))) ∑_{i≠j} (1/2) RMS(B(y_i) - B(y_j))²` is unbiased for `E[∂²]` | `pairUStatistic`, `expectation_pairUStatistic`, `expectation_pairUStatistic_score` | proved, `N ≥ 2` |
| Plug-in `E[∂²]` (deviance from the sample mean) is `(1 - 1/N)` times the U-statistic on every sample, so its mean is `(1 - 1/N) E[∂²]` | `plugInMeanSqDeviance_eq`, `expectation_plugInMeanSqDeviance`, `expectation_plugInMeanSqDeviance_score` | proved (identity for every `N`, mean for `N ≥ 1`) |
| On a binary axis `E[∂] = 2 E[∂²]`, also for the plug-in estimates | `expectedDeviance_eq_two_meanSqDeviance`, `plugInMeanDeviance_eq_two_mul` | proved |
| Coin `P(1) = 1/3`, `N = 2`: U-statistic mean `2/9 = E[∂²]` computed over the four samples; plug-in mean `1/9` | `twoDraw_example`, `pairUStatistic_evenSplit_two` | sanity check |
| Independent score parts add their mean squared deviances | `meanSqDevianceOf_prodPMF_add`, `covariance_prodPMF_add` | proved |
| Judge noise: `E[∂̃²] = E[∂²] + (1/n) ∑ σ_i²`; the observed default is the true default | `observedMeanSqDeviance_eq`, `observedDefault_eq` | proved |
| Two independent judgments per response: `(1/2) E[RMS(B̃₁(y) - B̃₂(y))²] = (1/n) ∑ σ_i²`, so `E[∂̃²]` minus it is `E[∂²]` | `expectedJudgmentGap_eq`, `observedMeanSqDeviance_sub_gap` | proved |
| A clipped judge `clip(B + ε)` breaks the identity: even split, noise `±1/2`: `1/8` observed against `1/2` predicted | `clipped_identity_fails` | counterexample |
| The clipped judge breaks the correction: gap `1/16`, corrected `1/16` against `E[∂²] = 1/4` | `clipped_correction_fails` | counterexample |
| A fully homogenized model (`E[∂²] = 0`) looks diverse: `E[∂̃²] = (1/n) ∑ σ_i²`, positive when one axis has noise | `homogenized_looks_diverse` | proved |
| Noise `±1/10` on a homogenized model: `E[∂̃²] = 1/100`, `E[∂̃] = 1/10` | `homogenized_example` | sanity check |
| `E[∂̃] ≤ √(E[∂²] + (1/n) ∑ σ_i²)` | `observedExpectedDeviance_le_sqrt` | proved (Jensen) |
| `|E[∂̃] - E[∂]| ≤ E[RMS(ε)] ≤ √((1/n) ∑ σ_i²)` | `abs_observedExpectedDeviance_sub_le`, `meanNoiseSize_le`, `observedExpectedDeviance_mem` | proved (triangle inequality) |
| No exact formula for `E[∂̃]`: two noises of variance `1/100` give `1/10` and `1/20` on the same model | `observedExpectedDeviance_not_determined` | counterexample |

## Judge error: how much bias and variance the measurements tolerate (our addition to Section 4.2.2 and Appendix E)

Files `JudgeError.lean`, `JudgeErrorBinary.lean`, `JudgeErrorRanking.lean`,
`JudgeErrorExamples.lean`, `JudgeErrorConvergence.lean`, `JudgeErrorTV.lean`,
`JudgeErrorHoeffding.lean`. Not a claim of the paper. Appendix E's judges answer each axis with a
`0`/`1` verdict, and a response's score is the share of judges that said yes. A judge is a channel
(`Judge`: a finite law of outputs per response and a score vector per output). Its bias
`b(y) = m(y) - B(y)` and variance `v(y)` may depend on the response. Binary rates
`e₀ = P(say 1 | true 0)`, `e₁ = P(say 0 | true 1)` depend only on the true score.

| Claim | Lean name | Status |
|---|---|---|
| Law of total variance for a channel; variance of a sum | `covariance_bind_self`, `covariance_add_self` | proved |
| Judged default `μ̃ = μ + E[b]` | `judgedDefault_eq` | proved |
| `E[∂̃²] = E[∂²] + (1/n) ∑ᵢ (Var[bᵢ] + 2 Cov[Bᵢ, bᵢ] + E[vᵢ])` (exact) | `judgedMeanSqDeviance_eq`, `judgedMeanSqDeviance_eq_total`, `meanSqDevianceOf_judgeMean_eq` | proved |
| Constant bias cancels in `E[∂̃²]` and shifts the default; an unbiased judge adds only `E[v]` | `judgedMeanSqDeviance_of_constBias`, `judgedMeanSqDeviance_of_unbiased` | proved |
| Additive noise with bias `b(y)` and variance `σ²(y)` is a judge with that bias and variance; with `b = 0` and one noise law it is `MeasurementNoise.lean`'s model | `additiveJudge`, `judgeBias_additiveJudge`, `judgeVariance_additiveJudge`, `judgedMeanSqDeviance_additiveJudge`, `additiveJudge_recovers_observed` | proved |
| A deterministic judge has no variance; its `E[∂̃²]` is that of its scores | `deterministicJudge_mean_variance`, `judgedMeanSqDeviance_deterministic` | proved |
| The judge hides diversity: the even split (`E[∂²] = 1/4`) judged as constant `1/2` shows `0` | `judge_hides_diversity` | counterexample |
| The judge invents diversity: a homogenized pair (`E[∂²] = 0`) judged `0`/`1` shows `1/4` | `judge_invents_diversity` | counterexample |
| A noise-free threshold judge reverses the ranking: true `1/100 < 9/400`, judged `1/4 > 0` | `thresholdJudge`, `threshold_judge_reverses` | counterexample |
| Clipping is a response-dependent bias `1/4 - B/2` with variance `1/16`; the identity gives the observed `1/8` of `clipped_identity_fails` | `clippedJudge`, `judgedLaw_clippedJudge`, `clippedJudge_bias`, `clippedJudge_variance`, `clippedJudge_decomposition` | proved (explains the earlier counterexample) |
| Binary judge misclassifies at `e₀`, `e₁`; observed prevalence `p̃ = e₀ + (1 - e₀ - e₁) p` (any axis in `[0,1]`) | `ErrorRates`, `binaryJudge`, `binaryJudge_errors`, `judgedDefault_binaryJudge` | proved |
| `E[∂̃] = 2 p̃ (1 - p̃)`; on a binary axis `E[∂̃] - E[∂] = 2 (p̃ - p)(1 - p̃ - p)`; symmetric judge `E[∂̃] = d² E[∂] + (1 - d²)/2`, `d = 1 - 2e` | `judgedExpectedDeviance_binaryJudge`, `judgedExpectedDeviance_sub_binary`, `judgedExpectedDeviance_symmetric` | proved |
| Rogan-Gladen `p̂ = (p̃ - e₀)/(1 - e₀ - e₁)` recovers `p` when `e₀ + e₁ ≠ 1`, and then `2 p̂ (1 - p̂) = E[∂]` on a binary axis | `roganGladen`, `roganGladen_judgedDefault`, `corrected_expectedDeviance` | proved |
| `e₀ + e₁ = 1`: the verdict law is the same coin for every model; `p = 0` and `p = 1/2` look identical | `judgedLaw_uninformative`, `uninformative_not_identifiable` | proved; counterexample |
| `|p̃ - p| ≤ max(e₀, e₁)`; on a binary axis `|E[∂̃] - E[∂]| ≤ 2 max(e₀, e₁) ≤ 2 (e₀ + e₁)`; `p = 0` gives `E[∂̃] = 2 e₀ (1 - e₀)`, close to the bound when `e₀ ≥ e₁` is small (remark, not a theorem) | `abs_judgedDefault_sub_le`, `abs_judgedExpectedDeviance_sub_le`, `judgedExpectedDeviance_homogenized` | proved |
| Non-degenerate rates `e₀ = 1/10`, `e₁ = 1/5` | `exampleRates_sanity` | sanity check |
| A symmetric judge with `e ≠ 1/2` (also `e > 1/2`) preserves the strict order and ties of `E[∂]` between any two binary models | `symmetric_preserves_order` | proved |
| An asymmetric judge (`e₀ = 1/5`, `e₁ = 0`), the same for both models, reverses the order: true `8/25 < 3/8`, judged `288/625 > 8/25` | `asymmetric_judge_reverses` | counterexample |
| A model-dependent judge reverses the order whenever `0 < p < e ≤ 1/2`: homogenized model with error `e` against prevalence `p` judged perfectly | `modelDependent_reverses`, `modelDependent_example` | counterexample family |
| Gap identity `E[∂̃₂] - E[∂̃₁] = D₂ g - (D₂ - D₁)(1/2 - E[∂₁])`, `D = (1 - 2e)²`; order kept if `D₂ - D₁ ≤ 2 D₂ g`; for a homogenized model 1 a reversal happens iff `D₂ - D₁ > 2 D₂ E[∂₂]` | `judgedExpectedDeviance_sub_sub`, `order_kept_of_small_difference`, `reversal_iff_of_homogenized`, `ranking_sanity` | proved; sanity check |
| Sample average of `N` independent draws: unbiased, variance `Var/N` | `expectation_iidPMF_single`, `expectation_sampleAverage`, `covariance_sampleAverage` | proved |
| `N` responses, `k` judgments each: estimate of the default has mean `μ + E[b]`, variance `(Var[m] + E[v]/k)/N`, mean squared error `E[b]² + Var[m]/N + E[v]/(N k)` | `judgmentLaw`, `judgedDefaultEstimate`, `expectation_judgedDefaultEstimate`, `covariance_judgedDefaultEstimate`, `meanSqError_judgedDefaultEstimate` | proved (`N, k ≥ 1`) |
| The bias is an error floor: MSE `≥ E[b]²` for every `N, k ≥ 1`, and MSE `→ E[b]²` as `N → ∞` | `bias_sq_le_meanSqError`, `tendsto_meanSqError_judgedDefaultEstimate` | proved |
| Corrected `E[∂²]` estimate (U-statistic of averaged judgments minus `1/k` times mean within-response U-statistic) is unbiased for `E[∂²] + (1/n) ∑ (Var[b] + 2 Cov[B, b])`, so for `E[∂²]` when the judge is unbiased | `correctedMeanSqDeviance`, `expectation_correctedMeanSqDeviance`, `expectation_correctedMeanSqDeviance_of_unbiased` | proved (`N, k ≥ 2`) |
| Noise `±1/2` on the even split, `N = k = 2`: naive mean `3/8`, corrected mean `1/4 = E[∂²]` | `correction_example` | sanity check |
| Variance of the corrected `E[∂²]` estimate | none | stated, open (needs fourth moments over overlapping pairs) |
| Hoeffding through a judge with scores in `[0, 1]`: `P(|est - (μ + E[b])| ≥ ε) ≤ 2 exp(-2 N ε²)`; each of the events "misses `μ` by at least `|E[b]| + ε`" and "comes within `|E[b]| - ε` of `μ`" has probability at most that bound | `averagedJudgment_mem`, `judgedEstimate_deviation_le`, `judgedEstimate_floor` | proved (reuses `Bridges.abs_sampleMean_deviation_le`) |
| Binary judge `e₀ = 1/10`, `e₁ = 1/5` on a fair coin: `E[b] = -1/20`, independent samples exist | `judgedEstimate_floor_example` | sanity check |
| Data processing: TV between judged laws is at most TV between response laws; the same for KL when `P ≪ Q` | `totalVariationDist_judgedLaw_le`, `klDiv_judgedLaw_le` | proved (KL reuses `KLChain.klDiv_pushforward_le`) |
| Scores in `[0, 1]`: judged defaults differ by at most `TV(P, Q)`, judged `E[∂̃²]` by at most `3 TV(P, Q)`; binary judges satisfy the hypothesis | `abs_expectation_sub_le_tv`, `abs_judgedDefault_sub_le_tv`, `abs_judgedMeanSqDeviance_sub_le_tv`, `binaryJudge_value_mem` | proved |
| The deviance gap is not attenuated: two models with `E[∂²] = 0` judged `0` and `1/4` | `widenJudge`, `judge_widens_deviance_gap` | counterexample |

## Appendix B.3.2: Is-It-Valid classification

File `Bridges/HomogenizationHallucination.lean`. Kalai et al.'s setting is `Hallucination.Setting`.

| Paper | Lean name | Status |
|---|---|---|
| The IIV axis `B_IIV(c, r) = 1[r ∈ V_c]` on prompt-response pairs, under `µ(c) p̂(r \| c)` | `iivScore`, `iivCharacterization`, `iivCharacterization_isBinary`, `jointVector`, `jointPMF` | defined |
| `⟨B_IIV⟩ = 1 - err` | `defaultBehavior_iiv` | proved, for a model with no mass outside `V_c ∪ E_c` (`IsResponseDist`) |
| `E[∂_IIV] = 2 err (1 - err)` (B.3.1 applied to IIV) | `expectedDeviance_iiv` | proved |
| The plausibility hypothesis is needed | `Implausible.iiv_needs_plausible` | counterexample (`⟨B_IIV⟩ = 0`, `1 - err = 1`); a hypothesis note, not a paper error |
| Kalai's uniform example: default `1/4`, `E[∂] = 3/8` | `example_defaultBehavior_iiv`, `example_expectedDeviance_iiv` | sanity check |
| The IIV score is a `membershipBehavior`, so BehaviorDynamics applies | `iivScore_eq_membershipBehavior` | proved |
| "graded notions of hallucination" | none | out of scope (prose) |

## Appendix B.6: deviance as relative entropy (Eqs. B.14 to B.17)

File `Renyi.lean`.

| Paper | Lean name | Status |
|---|---|---|
| Eqs. B.14, B.15, generalized orientation and deviance | `generalizedOrientation`, `generalizedDeviance` | defined |
| Subtraction and `rms` recover Eq. 11 | `generalizedDeviance_sub_rms` | proved |
| "`orient` maps a pair of behavior vectors to `[0,1]^k`" | `orientation_not_mem_unitCube` | counterexample: the subtraction that recovers Eq. 11 leaves `[0,1]^k` (error E1) |
| Eq. B.16, Rényi divergence over `supp(p)` | `supp`, `renyiDivergence` | defined |
| Eq. B.17, excess and deficit deviances | `excessDeviance`, `deficitDeviance` | defined |
| The `q → 1` limit is `KL(p ‖ r)` (the reading of Eq. B.26) | `tendsto_renyiDivergence_one` | proved, under `RenyiHyp` (`p` a probability vector, `r > 0` on `supp p`) |
| `q → ∞`: both deviances become plain ratios, `max_i p_i / r_i` | `tendsto_exp_renyiDivergence_atTop`, `tendsto_excessDeviance_atTop`, `tendsto_deficitDeviance_atTop` | proved, under `RenyiHyp` |
| Hypotheses non-degenerate | `halfHalf_renyiHyp`, `halfHalf_limits`, `halfChar_deviance_limits` | sanity check (limits `2` and `3/2` on a concrete characterization) |
| "The divergence is not symmetric" | `renyiDivergence_not_symm` | proved (`log(4/3)` against `log(5/4)` at `q = 2`) |
| The deficit of a one-hot response | `deficitHyp_fails_oneHot` | counterexample to `RenyiHyp`: the deficit is infinite in real arithmetic (gap 13). The paper now states `r > 0` on `supp(p)` before Eq. B.17 (papers/homo commit 9853ed7) |

## Appendix B.7: dynamics of meaning (and the forking claims of B.8)

File `Dynamics.lean`, on a tree of prefixes `List A` with any local default `d`. Toy-tree
instances in `Bridges/HomogenizationDynamics.lean` (namespace `Bridges.FigB14`).

| Paper | Lean name | Status |
|---|---|---|
| Eq. B.18, deviance preorder | `DevianceLE`, `devianceLE_isTotalPreorder` | defined, proved (total preorder) |
| Eqs. B.20 to B.22, pull, drift, potential | `pull`, `drift`, `potential` | defined |
| Table B.2, boundary values | `pull_zero`, `pull_length`, `drift_zero`, `drift_length_eq_potential_zero`, `potential_length` | proved; `pull_length` and `potential_length` assume the default of a finished text is its score, `drift_zero` that the bare prompt scores `0` |
| "The potential at the prompt is the sum of the later steps of the pull" (B.9.2) | `potential_eq_sum_pull_steps` | proved |
| Eq. B.23, dominant axis | `dominantAxes`, `mem_dominantAxes`, `dominantAxes_nonempty` | defined as the argmax set (gap 16) |
| Eq. B.24, current | `current`, `append_mem_current_iff`, `self_mem_current`, `take_mem_current` | defined, proved |
| Eq. B.25, sink | `IsSink`, `IsSink.append_mem`, `isSink_iff` | defined; proved: a sink iff the dominant axes are constant on the subtree |
| "Once the trajectory has crossed in, the dominant axis is locked" | `IsSink.locks_scores` | proved: every finished extension scores highest on the sink's dominant axes, when the default of a finished text is its score |
| Currents on a small tree; the toy tree's dominant axes match Table B.4, and `don't block` leaves the prompt's current | `toyCurrentDefault`, `toyCurrent_sanity`, `FigB14.toy_dominantAxes`, `FigB14.toy_current_excludes_dontBlock` | sanity check |
| Eqs. B.26, B.27, forking magnitude and forking token | `forkingMagnitude`, `IsForkingToken`, `trajectoryForking` | defined (gap 17) |
| B.8: `Δ(b) ≤ -ln P_edge(b)` for one-hot defaults | `forkDefault`, `forkingMagnitude_le_neg_log` | proved |
| B.8: the estimate (Eq. B.28) is exact when no axis has weight after two branches | `forkingMagnitude_eq_neg_log`, `branchEstimate`, `branchEstimate_eq` | proved |
| Hypotheses at the last and the first fork of the toy tree | `lastFork_hypotheses`, `firstFork_hypotheses` | sanity check |
| Pull is a martingale (link to BehaviorDynamics) | `pullProcess_isMartingale` | proved (B.9.2 below) |
| How likely a non-dominant axis is to take over: `≤ n p` given a prefix with share `p` (`2p` for two axes), for axes whose scores add up to `1` and `P > 0`, sharp; `0` inside a sink | `Bridges.dominant_takeover_le`, `Bridges.two_axes_takeover_le`, `Bridges.sink_takeover_eq_zero`, `Bridges.dominant_takeover_attained` | proved (`Bridges/HomogenizationTakeover.lean`; rows in `Bridges/STATUS.md`) |


## Appendix B.9: from one model to a population of agents

### B.9.1 Deviance as variance (`PopulationsVariance.lean`)

| Paper | Lean name | Status |
|---|---|---|
| Eq. B.29, `E[∂²] = Var[∂] + E[∂]² = (1/n) ∑ Var[B_i]` | `meanSqDeviance`, `axisVariance`, `meanSqDeviance_eq_variance_add_sq`, `meanSqDeviance_eq_avg_axisVariance` | proved (`n > 0` for the second) |
| `Var[∂] ≤ E[∂²] ≤ E[∂]` | `devianceVariance_le_meanSqDeviance`, `meanSqDeviance_le_expectedDeviance` | proved |
| "In the limit, the variance condition follows from the mean condition" | `tendsto_devianceVariance_of_tendsto_expectedDeviance` | proved (existing) |
| One-hot characterization; its default is a probability vector equal to its profile | `IsOneHot`, `IsOneHot.defaultBehavior_isProbabilityVector`, `IsOneHot.profile_defaultBehavior` | defined, proved |
| A binary axis has variance `μ(1 - μ)` | `IsOneHot.axisVariance_eq` | proved |
| Eq. B.30, `n E[∂²] = 1 - ∑ ⟨B_i⟩²` | `giniSimpson`, `IsOneHot.meanSqDeviance_eq` | proved (`n > 0`) |
| `∑ ⟨B_i⟩²` is the inverse order-two Hill number | `hillNumber` (`Bridges/HomogenizationMagnitude.lean`) | definitional; not restated |
| "the two symptoms ... vanish together" | `giniSimpson_le_shannonEntropy`, `shannonEntropy_le_sqrt_giniSimpson`, `IsOneHot.symptoms_vanish_together` | proved: `GS ≤ H ≤ 2n√(2 GS)`, and `H(profile) → 0` iff `E[∂] → 0` along any filter |
| The two-name characterization is one-hot | `twoNames`, `twoNames_isOneHot` | sanity check |

### B.9.2 Budgets along one generation (`PopulationsBudgets.lean`)

Standing hypotheses: `P` a probability vector with full support on finished texts, one prompt at
time `0`, scores fixed by the prefix of length `N`.

| Paper | Lean name | Status |
|---|---|---|
| Pull as conditional expectation on a `PrefixFiltration` | `pullProcess`, `promptDefault`, `pullProcess_zero`, `pullProcess_terminal` | defined, proved |
| Eq. B.31, pull is a martingale; no expected direction | `pullProcess_isMartingale`, `pullProcess_no_drift` | proved |
| Eq. B.32, deviance budget | `deviance_budget` | proved (`n > 0`) |
| Eq. B.33, entropy budget, one-hot | `entropy_budget`, `pullProcess_sum_one`, `entropy_budget_forkingMagnitude` | proved, also stated with `forkingMagnitude` of Eq. B.26 |
| Non-degenerate instance: two fair flips | `bothHeadsAxes`, `budgets_hypotheses` | sanity check |
| Table B.7 on the toy tree: positions `3591/2000000`, `6783/200000`, `161/10000`, total `103621/2000000 = E[∂²] = GS/3` | `FigB14.toy_hypotheses`, `toy_deviance_budget_positions`, `toy_deviance_budget_total` | proved, exact rationals |
| Table B.7, entropy total `= H(⟨B⟩(x_0))` | `FigB14.toy_entropy_budget` | proved; per-position entries `0.032, 0.204, 0.084` checked by script only, UNVERIFIED in Lean |

### B.9.3 A population of agents (`PopulationsGroup.lean`)

| Paper | Lean name | Status |
|---|---|---|
| Eq. B.34, group default | `groupDefault` | defined |
| Eq. B.35, Total, Within, Between; `Total = Within + Between` | `totalSpread`, `withinSpread`, `betweenSpread`, `totalSpread_eq` | proved, no hypotheses |
| Round zero: `Between_0 = 0` and the group default is the single-model default | `groupDefault_const`, `betweenSpread_const`, `roundZero_example` | proved |
| A population with both terms nonzero (`Within = 1/8`, `Between = 1/16`) | `mixedPair`, `mixedPair_default`, `mixedPair_within_between` | sanity check |

### B.9.4 Conventions from sampling error (`PopulationsDrift.lean`, `PopulationsDriftLaw.lean`)

States are vectors `x : Fin M → Fin n → ℝ`. Speaker and listener are independent and uniform,
and an agent may meet itself (a no-op). The distinct-pair model is not formalized.

| Paper | Lean name | Status |
|---|---|---|
| Eq. B.36, listener update; group default moves by `η(ŷ - x_L)/M` | `listenerUpdate`, `groupMean`, `groupMean_listenerUpdate` | defined, proved |
| Soft channel: group default conserved in expectation | `soft_groupMean_conserved` | proved |
| Soft channel: Between shrinks in expectation | `stateSpread`, `betweenSpread_eq_stateSpread`, `soft_stateSpread_change`, `soft_stateSpread_le`, `soft_stateSpread_example` | proved: change `-(2η/M)(1 - η(1 - 1/M))` times the spread, `≤ 0` for `η ∈ [0,1]` |
| Sampled channel: mean of `b` one-hot draws; unbiased; `E‖ŷ - x_S‖² = (1 - ∑ x_S,i²)/b` | `sampleWeight`, `sampledMessage`, `sampled_mean`, `sampled_sqError`, `sampled_sqError_example` | proved (`b > 0`) |
| Concentration `κ = ∑ m̄ᵢ²` | `concentration`, `concentration_listenerUpdate` | defined, proved |
| Eq. B.37, drift law | `sampledConcentration`, `drift_law`, `drift_law_average`, `drift_law_example` | proved exactly, for each speaker-listener pair and under any weights on pairs |
| "the bracket is `n` times the expected squared deviance of the speaker" | `drift_law_oneHot`, `drift_law_oneHot_hypotheses` | proved, one-hot characterization |
| Identical agents: `E[Δκ] = η²(1 - κ)/(b M²)` | `drift_identical` | proved |
| Eq. B.38, exponential relaxation | `relaxedConcentration`, `relaxedConcentration_zero`, `hasDerivAt_relaxedConcentration`, `relaxedConcentration_timeScale`, `relaxedConcentration_timeScale_example` | proved: the curve solves `κ' = (η²/(bM))(1 - κ)` with `κ(0) = 1/n`. The derivation "while the agents stay close" is a diffusion approximation, out of scope |
| "A convention takes on the order of `bM/η²` rounds" | `relaxedConcentration_timeScale` | proved: at `t = bM/η²`, `1 - κ = (1 - 1/n)/e` |
| Pure copying: the group default is a martingale (one step) | `sampled_groupMean_conserved` | proved |
| Lottery: name `i` wins with probability equal to its initial share | `lottery_eq_initial_share` (`PopulationsBudgets.lean`), `lottery_hypotheses` | proved, assuming the group default is a martingale absorbed into one-hot states by a fixed round `T` (hypothesis added: the voter model is absorbed almost surely, not by a fixed round). The paper now adds "when every run reaches a convention by a fixed round" (papers/homo commit 9853ed7) |
| Eq. B.39, `Γ_h`, `M_c`, logistic win probability | `selectionParameter`, `criticalSize`, `favoredWinApprox`, `favoredWinApprox_zero`, `favoredWinApprox_mem_Ioo` | defined; the diffusion approximation itself is out of scope |
| "Below `M_c` the convention is a lottery": `\|Γ_h\| < 1` iff `M < M_c` | `abs_selectionParameter_lt_one_iff`, `selection_example` | proved (`b, η > 0`, `h ≠ 0`) |
| "With pure copying the agents become one-hot, and the tilt stops acting" | `pureCopy_oneHot`, `tiltVec`, `tiltVec_single`, `tiltVec_example` | proved |

### B.9.5 Defaults at every memory state (`PopulationsNorms.lean`)

| Paper | Lean name | Status |
|---|---|---|
| A policy table: the default behavior at every memory | `MemoryPolicy` | defined (two names, one-name memory) |
| A population simulated from the table; collective bias | `chainShare`, `chainShare_mem` | defined: a chain of speakers, each hearing the previous one (our minimal reading) |
| Copying reproduces the individual bias (lottery regime) | `chainShare_copy` | proved |
| A group can amplify, create from neutrality, or reverse the bias | `chainShare_amplify`, `chainShare_emergence`, `chainShare_reverse` | proved on explicit tables (`21/25 > 3/5`; `1 - 2^{-(k+1)}` from `1/2`; `11/25 < 1/2 < 3/5`) |
| The collective bias strengthens with group size | `chainShare_emergence_strictMono`, `tendsto_chainShare_emergence` | proved for the emergence table |
| "The default behavior at the prompt alone cannot predict the collective outcome" | `collectiveBias_not_determined_by_empty` | proved |
| The empirical thresholds (2 to 10 000 agents), mean-field stability analysis | none | out of scope (empirical) |

### B.9.6 Orchestrated agents (`PopulationsGroup.lean`)

| Paper | Lean name | Status |
|---|---|---|
| Eq. B.40, rescaled score, realized mean, realized variance | `rescaleScore`, `rescaleScore_mem`, `realizedMean`, `realizedVariance` | defined |
| Table B.8, conformity, polarization, inertia | `Conformity`, `Polarization`, `Inertia` | defined |
| Eq. B.41, `E[V_t] = (1 - 1/M) Within + Between` | `sum_prod_mul_prod`, `expectedRealizedVariance`, `expected_realizedVariance` | proved, one axis, workers independent given the broadcast (product weights), `M > 0` |
| Polarization iff the binary entropy of the realized mean falls | `polarization_iff_binEntropy_lt`, `polarization_example` | proved, means in `[0,1]` |
| "An exponential relaxation produces inertia" | `inertia_of_exponential`, `inertia_example` | proved, `1 - c e^{-λt}` with `c ≠ 0`, `λ > 0` |
| Readings of the experiments of Ganesh et al.; "resampling feeds the within term" | none | out of scope (conjecture) |

### B.9.7 When a regularity is a norm (`PopulationsNorms.lean`)

| Paper | Lean name | Status |
|---|---|---|
| Table B.9, the three tests; axiomatic norm | `RegularityTest`, `SocialMaintenanceTest`, `MultipleEquilibriaTest`, `IsAxiomaticNorm`, `isAxiomaticNorm_example` | defined, sanity check |
| Eq. B.42, convention budget `1 - ∑ qᵢ² = ∑_t E‖Q_{t+1} - Q_t‖²₂` | `winsIndicator`, `convention_budget` (`PopulationsBudgets.lean`) | proved, every run ending on a convention fixed by round `T` |
| The third test is a positive Gini-Simpson index of conventions (left side of Eq. B.42) | `multipleEquilibria_iff_giniSimpson_pos` | proved |
| "The third test holds when `\|Γ_h\| ≪ 1` and fails when `\|Γ_h\| ≫ 1`" | `one_sub_favoredWinApprox`, `multipleEquilibria_logistic`, `tendsto_logisticLoss_atTop` | proved under the logistic formula: the strict test holds at every finite `Γ_h`, and the losing share tends to `0` (gap 14). The paper now reads "fails against a fixed tolerance on `1 - max_i q_i`" (papers/homo commit 9853ed7) |

### B.9.8 Xeno-reproduction in a population (`Bridges/HomogenizationPopulationsXeno.lean`)

| Paper | Lean name | Status |
|---|---|---|
| On two names, a response deviates by the share of the other name | `localDeviance_twoNames_zero`, `localDeviance_twoNames_one` | proved |
| Eq. B.43, log-odds shift `-β s` | `logOdds_tilt_twoNames`, `logOdds_tilt_twoNames_sanity` | proved, both shares positive; sanity check at shares `1/4`, `3/4` |
| "its size is bounded by `β`" | `abs_shift_le` | proved, `β ≥ 0` |
| "`β = 2` cancels the imbalance to first order" | `hasDerivAt_logOddsShift` | proved: slope `2 - β` at `s = 0` |
| "A larger `β` overshoots to the other name" | `reweightedShare`, `reweightedShare_lt_half`, `reweightedShare_lt_half_sanity` | proved for `β > 2`, `0 < s < (β-2)/(β-1)` |
| At a convention the off-convention odds gain about `e^β` | `offOdds_tilt_twoNames` | proved: the factor is exactly `e^{β s}` |
| Temperature divides the log-odds | `logOdds_temper` | proved |
| Table B.10 values | none | checked by script, all 12 agree to 3 decimals; UNVERIFIED in Lean |
| The reweighting trades regularity for variety of conventions | none | out of scope (conjecture) |

### B.9.9 The vocabulary of statistical mechanics (`Bridges/HomogenizationPopulationsXeno.lean`)

| Paper | Lean name | Status |
|---|---|---|
| `κ = (1 + s²)/2` for two names; `1/n ≤ κ ≤ 1` | `concentration_twoNames`, `inv_card_le_sum_sq`, `sum_sq_le_one`, `sum_sq_uniform` | proved |
| Eq. B.44, Gibbs variational principle | `trajectoryTilt_isUniqueMaximizer` (`Bridges/HomogenizationXenoConnection.lean`) | proved (existing), base model with full support |
| Eq. B.45, `d/dβ E_β[r] = Var_β[r]` | `tiltVar`, `hasDerivAt_tiltMean` | proved |
| "when `Var[∂] → 0`, the reweighting cannot move the model" | `tilt_eq_self_of_variance_eq_zero`, `tiltPMF_eq_self_of_devianceVariance_eq_zero` | proved at `Var[∂] = 0` exactly |
| Table B.12, the first-order prediction lies below the reported value | `firstOrder_prediction_can_exceed` | counterexample to the general order (not a paper claim: the paper reports it on data) |
| `r = 0` is uniform over the support | `tendsto_escortWeight_zero` | proved as the limit `r → 0⁺` (gap 15) |
| Dictionary rows, phases, classes of dynamics, limits of the dictionary | none | out of scope (analogy). Precise readings: the "voter martingale" is `sampled_groupMean_conserved` (B.9.4); the "absorbing state" is `IsSink` (B.7) and the absorbed martingale of B.9.7 |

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
| B.3.3 in the limit: a generator with finite error on `K` has membership deviance `E[∂_K] → 0` along its run; breadth is the `limsup` of the default behavior of a coverage axis; breadth and the deviance on a chosen content axis do not determine each other | `tendsto_runDeviance_membership_of_finiteError`, `coverage_eq_densityRatio`, `collapse_without_homogenization`, `homogenization_without_collapse` (`Bridges/ConsistencyHomogenization*.lean`) | theorem, counterexamples |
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
| The IIV axis of Kalai et al. (B.3.2) is a one-axis characterization with default `1 - err`, and a `membershipBehavior` | `defaultBehavior_iiv`, `iivScore_eq_membershipBehavior` | theorem (`Bridges/HomogenizationHallucination.lean`) |
| The pull of B.7 is `BehaviorDynamics.condExp`; the budgets of B.9.2 and B.9.7 reuse `IsMartingale.sum_sq_increments` and `forking_mass_eq` | `pullProcess_isMartingale`, `deviance_budget`, `entropy_budget`, `convention_budget` | theorem (`PopulationsBudgets.lean`) |
| Toy tree of Fig. B.14 as a `PrefixFiltration`; Table B.7 | `FigB14.toyFiltration`, `toy_deviance_budget_total`, `toy_entropy_budget` | theorem (`Bridges/HomogenizationDynamics.lean`) |
| Eqs. B.43 to B.45 on the tilt of `HomogenizationTilt` | `logOdds_tilt_twoNames`, `hasDerivAt_tiltMean` | theorem (`Bridges/HomogenizationPopulationsXeno.lean`) |
| When the reweighting of Eq. A.8 overshoots: on a binary axis `E_β[∂]` peaks at `β*`, is back at its base value at `2β*` and tends to `0`; `E_β[∂²]` falls only when `ρ_s` rises; its large-`β` limit is `0` exactly when the maximizers of the stray reward share one behavior vector | `binary_overshoot`, `meanSqDeviance_tilt_monotoneOn`, `xeno_limit_meanSq_eq_zero_iff` | theorem (`Bridges/HomogenizationOvershoot*.lean`) |
| RLHF at finite strength for any reward: `d/dβ E_β[∂²] = Cov_β(∂_β², R)`; the sign of `Cov_{P₀}(∂₀², R)` decides the first step; `E_β[∂²] → 0` as `β → ∞` iff all reward maximizers share one behavior vector (full-support base, `n > 0`); RLHF can first diversify | `hasDerivAt_meanSqDeviance_tilt`, `exists_meanSqDeviance_tilt_gt`, `exists_meanSqDeviance_tilt_lt`, `tendsto_meanSqDeviance_tilt_atTop_zero_iff`, `rlhf_diversifies` | theorem; counterexample (`Bridges/HomogenizationRLHFDiversity.lean`) |
| Modular and emergent homogenization (Section 8): with a reward of the targeted axes only, the protected law is fixed for every reward and strength iff protected and targeted behavior are independent under `P₀`; with dependence the protected spread tends to the within-maximizer spread and can collapse; some reward homogenizes the targeted axes and spares the protected ones in the limit iff the protected behavior is not a function of the targeted one on the support (affine independence is not enough); spillover is bounded by a covariance and by the oscillation of the conditional mean times TV; per-axis variance budgets; role mediation; gating by context; anchoring of the protected default (not enough) or of two moments (enough) | `modularity_iff_independent`, `modular_homogenization`, `emergent_homogenization`, `exists_modular_reward_iff`, `squareAxes_no_modular_reward`, `abs_expectation_tiltPMF_sub_le`, `abs_expectation_tilt_sub_le_condMean`, `abs_axisVariance_sub_le_tv`, `tilt_protected_change_of_within_role_independent`, `tendsto_withinPromptSpread_gated`, `anchoring_mean_not_diversity`, `exists_anchoredMaximizer_preserving_meanSq` | theorem and counterexamples (`Bridges/HomogenizationModular*.lean`, `HomogenizationSpillover*.lean`, `HomogenizationEmergent.lean`, `HomogenizationGated.lean`; a question not in the paper) |

Import depth: the core folder is at most 9 local modules deep. The bridges reach 10 (the
estimator, through `ExternalSLT`).

## Pooled prompts: Simpson's paradox for homogenization (`Simpson.lean`)

Not a claim of the paper. An evaluation that pools prompts measures every response from the
global default of Eq. 7. We ask what that pooled number measures.

| Question | Lean name | Status |
|---|---|---|
| Within-prompt and between-prompt spread of a pooled law `U.bind llm` | `withinPromptSpread`, `betweenPromptSpread` | defined |
| Law of total variance: pooled `E[∂²]` = within + between | `meanSqDeviance_bind_eq` | proved, no hypotheses beyond finite types |
| Pooled `E[∂²]` is at least the weighted average of the per-prompt values (a single prompt can exceed the pool) | `withinPromptSpread_le_meanSqDeviance_bind` | proved |
| With `M` equally weighted agents the pooled `E[∂²]` is the `Total` of Eq. B.35 (so `totalSpread_eq` is the uniform case) | `meanSqDeviance_bind_uniform` | proved (`M > 0`) |
| Every prompt homogenized (`E[∂_x] = 0`), pooled `E[∂] = 1/2`, `E[∂²] = 1/4` | `simpson_homogenized_prompts` | counterexample (two prompts, binary axis) |
| Model A more diverse than model B at every prompt (`E[∂]`: `12/25` vs `9/50`; `E[∂²]`: `6/25` vs `9/100`), less diverse pooled (`12/25` vs `1/2`; `6/25` vs `1/4`) | `simpson_reversal`, `simpson_reversal_split` | counterexample (biases `(2/5, 2/5)` and `(1/10, 9/10)`, equal prompt weights) |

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
| Duplication under whitening (`n` to `n + 1` axes makes `Σ₀` singular; a pseudo-inverse version) | `pinvWhitenedDeviance`, `behaviorPinvWhitenedDeviance_duplicateAxisAt` | `AxisWhiteningPinv.lean` | proved (see the section below), for `P₀ y ≠ 0` and `P ≪ P₀` |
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

### A graded, encoding-free effective number of axes

Not a claim of the paper. The covariance rank ignores the encoding but only sees the support of the
model. We fix a reference model `P₀` with covariance `Σ₀` and whiten the model's covariance `Σ_P`
with the pseudo-inverse `Σ₀⁺`. The whitened spread is `M = W Σ_P Wᵀ` with `W = Λ^{+1/2} Uᵀ`, which is
`Σ₀^{+1/2} Σ_P Σ₀^{+1/2}` up to the orthogonal change of basis `U` (a remark; Lean defines only `M`). `P ≪ P₀` means every response
with positive probability under `P` has positive probability under `P₀`; it holds for every `P`
when `P₀` is uniform (`absCont_uniformResponses`). Files `AxisPseudoInverse.lean`,
`AxisEffective.lean`, `AxisEffectiveBounds.lean`, `AxisWhiteningPinv.lean`,
`AxisEffectiveExamples.lean`.

| Question | Lean name | File | Status |
|---|---|---|---|
| Pseudo-inverse `Σ₀⁺ = U Λ⁺ Uᵀ` of a positive semidefinite matrix; `Σ₀ Σ₀⁺ Σ₀ = Σ₀`; `Σ₀⁺ = Σ₀⁻¹` when invertible | `whitening`, `pseudoInverse`, `pseudoInverse_eq`, `mul_pseudoInverse_mul_self`, `pseudoInverse_eq_inv` | `AxisPseudoInverse.lean` | defined, proved |
| Whitened spread `M`, whitened variance `tr M = tr(Σ₀⁺ Σ_P)`, effective number of axes `(tr M)² / tr(M²)` (participation ratio; `0` when `M = 0`) | `whitenedSpread`, `whitenedVariance`, `participationRatio`, `axisWhitenedVariance`, `effectiveAxisCount`, `whitenedVariance_eq_trace`, `trace_whitenedSpread_sq` | `AxisPseudoInverse.lean`, `AxisEffective.lean` | defined |
| Both traces depend on `Σ₀` only through any generalized inverse, when `ker Σ₀ ⊆ ker Σ_P` | `KernelLE`, `eq_mul_mul_of_kernelLE`, `trace_mul_of_genInverse`, `trace_sq_of_genInverse` | `AxisPseudoInverse.lean` | proved |
| `P ≪ P₀` gives `ker Σ₀ ⊆ ker Σ_P`; a covariance matrix is positive semidefinite | `kernelLE_covMat`, `covMat_posSemidef`, `covMat_eq_zero_iff` | `AxisEffective.lean` | proved |
| Invariant under every affine re-encoding `B ↦ A B + c` with a left inverse `L A = 1` (invertible maps, permutations, negations, duplications) | `whitenedVariance_conj`, `participationRatio_conj`, `axisWhitenedVariance_affine`, `effectiveAxisCount_affine`, `effectiveAxisCount_duplicateAxisAt`, `effectiveAxisCount_negateAxisAt`, `effectiveAxisCount_permuteAxes`, `axisWhitenedVariance_duplicateAxisAt`, `axisWhitenedVariance_negateAxisAt`, `axisWhitenedVariance_permuteAxes` | `AxisPseudoInverse.lean`, `AxisEffective.lean` | proved, for `P ≪ P₀` |
| At `P = P₀` both equal `rank Σ₀` (the covariance rank under `P₀`; `n` when `Σ₀` has full rank) | `whitenedVariance_self`, `participationRatio_self`, `axisWhitenedVariance_self`, `effectiveAxisCount_self`, `effectiveAxisCount_self_eq_covarianceRank` | `AxisPseudoInverse.lean`, `AxisEffective.lean` | proved |
| Both are `0` iff every response in the support of `P` scores the default (iff `E[∂] = 0` for `n > 0`) | `whitenedVariance_eq_zero_iff`, `participationRatio_eq_zero_iff`, `axisWhitenedVariance_eq_zero_iff`, `effectiveAxisCount_eq_zero_iff`, `effectiveAxisCount_eq_zero_iff_expectedDeviance` | `AxisPseudoInverse.lean`, `AxisEffective.lean` | proved, for `P ≪ P₀` |
| The effective number lies in `[1, covarianceRank P B]` off homogenization, and below `rank Σ₀` and `n` | `one_le_effectiveAxisCount`, `effectiveAxisCount_le_covarianceRank`, `effectiveAxisCount_le_rank_reference`, `effectiveAxisCount_le_numAxes`, `one_le_participationRatio`, `participationRatio_le_rank_spread`, `rank_whitenedSpread_le_left`, `rank_whitenedSpread_le_right` | `AxisEffectiveBounds.lean` | proved (`P ≪ P₀` for the lower bound) |
| The effective number does not see the scale of `Σ_P`, so it jumps at homogenization: along a tilt to a point mass it tends to `8/5`, and it is `0` at the point mass | `participationRatio_smul`, `effectiveAxisCount_jumps` | `AxisPseudoInverse.lean`, `AxisEffectiveExamples.lean` | proved; counterexample to "the participation ratio is graded" |
| The whitened variance can exceed the number of axes: one axis, `P₀ = (9/10, 1/10)`, uniform `P`, value `25/9` | `evenSplit_axisWhitenedVariance_exceeds` | `AxisEffectiveExamples.lean` | counterexample to "the whitened variance is bounded by the number of axes" |
| Graded count `min(tr(Σ₀⁺ Σ_P), (tr M)²/tr(M²))`: invariant (incl. duplication), `rank Σ₀` at `P = P₀`, in `[0, rank Σ₀]`, at most the covariance rank of `P` and the whitened variance, `0` iff homogenized | `gradedAxisCount`, `gradedAxisCount_affine`, `gradedAxisCount_duplicateAxisAt`, `gradedAxisCount_negateAxisAt`, `gradedAxisCount_permuteAxes`, `gradedAxisCount_self`, `gradedAxisCount_mem_Icc`, `gradedAxisCount_le_covarianceRank`, `gradedAxisCount_le_axisWhitenedVariance`, `gradedAxisCount_eq_zero_iff` | `AxisEffectiveBounds.lean` | defined, proved (`P ≪ P₀` for invariance and the zero case) |
| Even split: effective number `1`, kept by duplication (`exp H` goes `1 → 2`); whitened variance `1` on the duplicate | `evenSplit_effectiveAxisCount`, `evenSplit_duplicate_effectiveAxisCount`, `evenSplit_duplicate_axisWhitenedVariance` | `AxisEffectiveExamples.lean` | sanity check |
| Tilt on three responses, two one-hot axes, `P_β = (1 − 2ε, ε, ε)`, `ε = 1/(e^β + 2)`: covariance rank `2` for every `β`; whitened variance `6ε(2 − 3ε)`; effective number `2(2 − 3ε)²/((2 − 3ε)² + (1 − 3ε)²)`; both `2` at `β = 0`, continuous in `β`; as `β → ∞`, `P_β(0) → 1`, whitened variance `→ 0`, effective number `→ 8/5`; graded count continuous, `2` at `β = 0`, `→ 0` | `oneHotPair`, `tiltModel`, `tiltShare`, `tiltExample_covarianceRank`, `tiltExample_axisWhitenedVariance`, `tiltExample_effectiveAxisCount`, `tiltExample_at_zero`, `tiltExample_continuous`, `tiltExample_limits`, `tiltExample_gradedAxisCount` | `AxisEffectiveExamples.lean` | sanity check |
| Continuity of the graded count in `P` for every reference and characterization (proved only along the tilt) | none | none | stated, open |
| Whitened deviance with `Σ₀⁺`; equals the `Σ₀⁻¹` version when `Σ₀` is invertible | `pinvWhitenedNorm`, `pinvWhitenedDeviance`, `behaviorPinvWhitenedDeviance`, `pinvWhitenedDeviance_eq_whitenedDeviance` | `AxisWhiteningPinv.lean` | defined, proved |
| The orientation lies in the range of `Σ₀` | `mulVec_pseudoInverse_centered` | `AxisWhiteningPinv.lean` | proved, for `P₀ y ≠ 0` and `P ≪ P₀` |
| Invariant under affine re-encoding with a left inverse; duplicating, negating, permuting axes | `pinvWhitenedDeviance_affine`, `behaviorPinvWhitenedDeviance_duplicateAxisAt`, `behaviorPinvWhitenedDeviance_negateAxisAt`, `behaviorPinvWhitenedDeviance_permuteAxes` | `AxisWhiteningPinv.lean` | proved, for `P₀ y ≠ 0` and `P ≪ P₀` |
| Zero exactly at the default, with no positive definiteness | `pinvWhitenedDeviance_eq_zero_iff` | `AxisWhiteningPinv.lean` | proved, for `P₀ y ≠ 0` and `P ≪ P₀` |
| Even split, response `true`: `∂⁺ = 1`, and `1` on the duplicate, where the `Σ₀⁻¹` version is `0` | `evenSplit_pinvWhitenedDeviance`, `evenSplit_duplicate_pinvWhitenedDeviance`, `evenSplit_duplicate_whitenedDeviance_eq_zero` | `AxisEffectiveExamples.lean` | sanity check; counterexample for the `Σ₀⁻¹` version |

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
   deviance from the sample mean, not from `⟨B⟩`. The bias is proved in `PlugIn.lean` and, for
   every `N`, in `Measurement.lean` and `MeasurementBinary.lean`. Reading: estimate `E[∂²]` by the
   pairwise U-statistic, which is unbiased (`expectation_pairUStatistic_score`).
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
12. **Kalai's plausibility hypothesis (B.3.2).** `⟨B_IIV⟩ = 1 - err` needs the model to put no
   mass outside `V ∪ E`, as in Kalai et al. (`iiv_needs_plausible`).
13. **Infinite deficit (B.6).** The deficit deviance `e^{H_q(⟨B̄⟩ ‖ B̄(y))}` is infinite for
   `q > 1` when the response profile is zero on an axis where the default is positive, as for every
   one-hot response against a default with two positive axes. Lean's `0^x = 0` would drop the
   term. The theorems assume `r > 0` on `supp p` (`RenyiHyp`). The paper now states this condition
   before Eq. B.17 (papers/homo commit 9853ed7).
14. **The third norm test at finite `Γ_h` (B.9.7).** Under the logistic formula of Eq. B.39 both
   names win a positive share at every finite `Γ_h`, so the strict test `1 - maxᵢ qᵢ > 0` always
   passes. Reading: the verdict "fails when `|Γ_h| ≫ 1`" uses a tolerance on `1 - maxᵢ qᵢ`. The paper
   now states the tolerance (papers/homo commit 9853ed7).
15. **`r = 0` in the escort distribution (B.5, B.9.9).** B.9.9 calls it uniform over the support.
   With `0^0 = 1` the escort at `r = 0` is uniform over all of `Y` (`escortMean_one_zero`). Reading:
   the limit `r → 0⁺`, which is uniform over the support (`tendsto_escortWeight_zero`).
16. **Ties in the dominant axis (B.7).** Eq. B.23 writes an argmax. We use the argmax set, so a
   current preserves the set of dominant axes.
17. **Infinite forking magnitude (B.7).** Eq. B.26 is infinite when the next profile is positive on
   an axis where the previous one is zero. Along the pull of a model this cannot happen with full
   support (`condExp_succ_eq_zero`).
18. **Minimal readings of the population claims (B.9).** Speaker and listener are independent and
   uniform, with self-pairs. The lottery assumes absorption by a fixed round, which the paper now
   states (papers/homo commit 9853ed7). The memory claims of B.9.5 are shown on a chain of
   speakers. Eqs. B.38 and B.39 are diffusion approximations: we prove the properties of their
   formulas, not the approximations.

## Errors in the paper

E1. **The range of `orient` (B.6).** The text says "`orient` maps a pair of behavior vectors to
   `[0,1]^k`" and then "Subtraction and the dimension-normalized `ℓ2` norm recover the original
   deviance". Subtraction leaves `[0,1]^k`: with two names and the point mass on the first, the
   second name has orientation `-1` on the first axis (`orientation_not_mem_unitCube`). The range
   should read `[-1,1]^k`. This is a misprint and affects no equation. The paper now reads
   `[-1,1]^k` (papers/homo commit 221db66).

## Honesty notes

One sentence of the paper is a misprint (E1). No equation is called false. Gap 1 is a notation
point. Gaps 3 to 8 and 12 to 18 are ambiguities, redundancies or added hypotheses with a proposed
reading, and none of them contradicts a printed equation.
