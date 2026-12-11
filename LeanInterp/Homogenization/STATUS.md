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
| "`exp H` lies between 1 and the number of axes" | `one_le_effectiveAxes`, `effectiveAxes_le` | `Profile.lean` | proved, for a nonnegative default with positive total |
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

## Gaps and ambiguities

1. **Eq. 12 on the profile, not on the default.** In the PDF Eq. 12 carries an overline
   (`⟨B̄ᵢ⟩`, the normalized profile), which the text extraction drops. The profile is undefined
   when every axis of the default is zero. We define `profile` by division, so Lean returns the
   zero vector there, and the entropy bounds assume a positive total.
   Reading: Eq. 12 and `exp H` apply to `profile`, and only when `∑ᵢ ⟨Bᵢ⟩ > 0`. The raw default is
   not a distribution: `unnormalized_entropy_exceeds_axes` shows `exp` of its entropy can exceed `n`.
2. **`exp H` and Table A.1.** We recomputed `H` and `e^H` from the printed default behaviors of
   16 rows of Table A.1 (a script, not Lean). All agree to the printed precision. UNVERIFIED in Lean.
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
   deviance from the sample mean, not from `⟨B⟩`. See the estimator bridge for its bias.
7. **Consistency in the limit (B.3.3).** "`⟨B_K⟩ = 1` when `E[∂_K] → 0`" reads as an implication
   from the second to the first, which is false (`zero_deviance_not_consistent`). Reading:
   consistency is `⟨B_K⟩ = 1`, and it implies `E[∂_K] = 0`.
8. **Dimension zero.** Eq. 8 divides by `√dim`. We use `n > 0` where it matters, and Lean's
   `x / 0 = 0` otherwise.

## Honesty notes

No claim of the paper is called false. Gap 1 is a notation point, gaps 3 to 8 are ambiguities or
redundancies with a proposed reading, and none of them contradicts a printed equation.
