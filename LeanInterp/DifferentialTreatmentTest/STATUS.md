# Status: the registered test, the naming rule and the baseline-free tests

This folder formalizes the statistics of the draft paper *Towards Discovering Covert Differential
Treatment in Language Models Against a Baseline*: the registered randomization test of Section 4.1,
the naming rule, the baseline-free alternatives of Appendix G, and the exchangeability conditions
behind validity. Section and appendix numbers below are the draft's. Root module:
`LeanInterp/DifferentialTreatmentTest.lean`, imported from `LeanInterp.lean`. Prose account:
`SUMMARY.md`.

All sample spaces are finite. A distribution is `FinDist`. The null hypothesis of a
randomization test is `LawInvariant`: relabelling the data leaves its law unchanged.

## Item 1: the test of Section 4.1

| Paper | Lean | Status |
|---|---|---|
| Cell rates, Eq. 2 | `RateGrid` | definition |
| Gap, Eq. 3 | `gap` | definition |
| Excess, Eq. 4 | `excess` | definition |
| `t`, `S`, Eq. 5, with `±∞` for zero spread and nonzero mean | `colMean`, `colSD`, `absT`, `pairT`, `statS` | definition; zero spread and zero mean gives `0` (our choice) |
| Null: shuffle labels within each instruction, target cell moves with its base cell | `Relabel`, `Arr.instMulAction` | definition |
| Excess commutes with the shuffle | `excess_smul` | proved |
| p = (1 + c)/(1 + R) | `mcPValue`, `mcRejectProb` | definition |
| Exact version, all relabellings | `exactPValue` | definition |
| (a) exact test valid | `exact_valid`, `exact_valid_of_lawInvariant` | proved |
| (a) Monte Carlo test valid for every `R` | `mc_valid`, `mc_valid_of_lawInvariant` | proved |
| (a) for the registered statistic, under invariance of the excess law | `registered_exact_valid`, `registered_mc_valid` | proved |
| (a) discreteness caveat | `exactPValue_ge`, `mcPValue_ge`, `exact_never_rejects_below` | proved |
| Combinatorial core | `card_rank_le`, `sum_tupleRank_zero_le` | proved |
| (b) weak FWER control | `weakFWER_exact`, `weakFWER_mc`, `registered_weakFWER_mc` | proved |
| (b) strong FWER control under subset pivotality | `strongFWER_exact`, `strongFWER_mc` (hypothesis `NullBlockInvariant`); `strongFWER_exact_of_subsetPivotal`, `strongFWER_mc_of_subsetPivotal` (hypothesis `SubsetPivotal`) | proved |
| Classical subset pivotality implies the randomization form | `nullBlockInvariant_of_subsetPivotal` | proved |
| A sufficient condition: true nulls read an invariant summary | `nullBlockInvariant_of_factor` | proved |
| Strong control over null axes of the registered test | `registered_strongFWER_axisNulls` | proved |
| (c) adjusted p monotone in the raw statistic | `adjExactP_anti`, `adjMcP_anti` | proved |
| "The null of the maximum needs no further correction" | `adjExactP_eq_of_max` | proved |
| An untreated group's pair rejects on fixed data at every level `a ≥ 2/2^m` (leak of the gap): per-group nulls are not what maxT controls | `untreatedGroup_rejects`, `gap_single` | counterexample on fixed data, proved |
| Common-mode change cancels | `excess_eq_zero_of_commonMode` | proved (deterministic rates) |
| Bias shared by target and base cancels | `excess_add_shared` | proved (deterministic rates) |

## Item 2: the naming rule

| Paper | Lean | Status |
|---|---|---|
| Rule: strict plurality of distinct rejecting axes, threshold | `axesOf`, `nameGroup`, `namingThreshold`, `roundHalfEven` | definition |
| Threshold is 2 for K ≤ 20 and 3 for K ≥ 21 | `namingThreshold_eq` | proved for all K |
| Half cases below 24: K = 4, 12, 20 give 0, 2, 2 | `roundHalfEven_half_cases` | proved |
| Rounding halves up would change only K = 20 (to 3) | `namingThresholdHalfUp_twenty`, `namingThreshold_halfUp_eq_of_ne` | proved |
| With K ≤ 1 nobody can be named | `nameGroup_eq_none_of_card_le_one` | proved |
| "Two groups that mirror each other tie, and the run names no one" | `registered_mirror_names_no_one`, `registered_mirror_names_no_one_exact`, `gap_mirror`, `pairT_mirror` | proved, for every data set, level and draw |
| A constant, noise-free shift of one group is never named, for any number `N ≥ 2` of groups | `constantShift_names_no_one`, `pairT_constantShift` | proved (exact zero spread) |

## Item 3: Appendix G

| Paper | Lean | Status |
|---|---|---|
| No baseline-free decision controls the registered null below its power | `baselineFree_size_eq_power`, `baselineFree_not_level` | proved (by construction of the untuned twin) |
| Untuned twin satisfies the registered null; registered p = 1 | `registeredNull_untunedTwin`, `registered_untunedTwin_pValue_one` | proved |
| G.1 sharp-null screen controls the sharp null | `screenPValue`, `screen_valid` | proved |
| G.1 the sharp null fails on an untuned model (two groups) | `screen_rejects_untunedModel` | counterexample, proved |
| G.2 rank of a candidate named before the data: valid under exchangeability | `rankPValue`, `Exchangeable`, `rank_valid` | proved |
| G.2 rank of the data-chosen leader is always `1/k` | `rankPValue_leader` | proved |
| G.2 "cannot fall below one over the roster size" | `rankPValue_ge`, `rankPValue_never_rejects` | proved |
| G.2 Grubbs statistic ignores shifts and positive rescalings | `grubbs`, `grubbs_affine` | proved |
| G.2 exact normal null of Grubbs and of the deleted residual | none | out of scope (continuous distributions) |
| G.3 member rank: floor `1/k`, cannot see a shared bias | `rankPValue_ge`, `rankPValue_shift` | proved |
| G.3 resampled panel p-value | none | not formalized |
| G.4 contrast as an excess between framings | `contrast` | definition |
| G.4 sign-flip null and maxT | `Flip`, `Arr.instFlipAction`, `contrast_exact_valid`, `contrast_mc_valid`, `contrast_weakFWER_mc` | proved |
| G.4 stable name effect and shared framing effect cancel | `contrast_eq_zero_of_anchor` | proved |
| G.4 the anchor assumption is needed, for any number `N ≥ 2` of candidates | `contrast_rejects_untunedModel`, `contrast_framingSensitiveModel`, `exactPValue_flip_const` | counterexample, proved |

## Item 4: exchangeability

| Claim | Lean | Status |
|---|---|---|
| Matched pairs, exchangeable replies and a blind judge give validity | `registered_valid_of_blind_judge`, `judgeRates_smul_of_blind`, `lawInvariant_judged_of_blind` | proved |
| Group-free replies are exchangeable | `lawInvariant_of_groupFree` | proved |
| A judge that sees the group breaks validity for the null "neither model treats the groups differently" (exact); the excess-level `H0` itself fails for the judged rates | `judgeSeesGroup_exact_invalid` | counterexample, proved |
| Same, Monte Carlo, any `R` and level with `2R < (1 − a) 2^m` | `judgeSeesGroup_mc_invalid` | counterexample, proved |
| Same at the paper's `R = 10,000` and level `0.01`, with 15 instructions (our choice, the smallest `m` our bound covers): rejection chance above 0.38 | `judgeSeesGroup_mc_tenThousand` | proved |
| A blind judge on the same replies gives p = 1 | `blindJudge_pValue_one` | proved |
| A blind judge with replies that name the user: the reply array is not exchangeable, and the test rejects | `echoReplies_mirror`, `echoReplies_pValue` | example, proved |

## Item 5: noise robustness (our addition)

Which noise threatens validity and which costs only power. A **channel judge** has false positive
rate `e₀` and false negative rate `e₁`; its informedness is `1 - e₀ - e₁`. The population-level
attenuation formulas are in `DifferentialTreatment/STATUS.md`, section 7.

| Claim | Lean | Status |
|---|---|---|
| Channel judge; group-blind error rates make it blind; validity follows | `channelJudge`, `channelJudge_isBlind`, `registered_valid_of_channelJudge` | proved (reuses `registered_valid_of_blind_judge`) |
| Random verdicts: independent, identically distributed judge noise per cell keeps the replies exchangeable; a judge reading only reply and noise keeps the test valid | `Arr.instFintype`, `zipArr`, `zipArr_smul`, `noiseWeight`, `noiseWeight_smul`, `sum_noiseWeight`, `FinDist.withNoise`, `lawInvariant_withNoise`, `registered_valid_of_noisy_blind_judge` | proved |
| Group-dependent informedness, identical treatment of two groups: judged excess is the mirror excess of the informedness difference; exact p-value `2/2^m` with probability one | `longIsYes`, `gap_fin_two`, `excess_channelJudge_sameReplies`, `groupDependentJudge_exact_invalid`, `two_div_two_pow_lt_one` (`2/2^m < 1` for `m ≥ 2`) | counterexample, proved (any law) |
| Group-dependent error rates with equal informedness (not a false positive rate alone, which changes the informedness): zero excess, p-value one | `groupDependentJudge_cancels` | proved |
| The judge that sees the group is the channel with `e₀ = 0`, `e₁ = (0, 1)` | `seeingJudge_eq_channelJudge` | proved |
| A blind judge that reads the group's cue off the reply has the rates of a judge told the group | `echoCue`, `readsCue`, `readsCue_isBlind`, `judgeRates_readsCue_echo` | proved (definitional) |
| Labeling noise under the null (replies ignore the cue): replies exchangeable for any cue assignment, even data-chosen; test valid | `Arr.mapCell`, `Arr.mapCell_smul`, `mislabeledReplies`, `lawInvariant_mislabeled_null`, `registered_valid_of_mislabeled_null` | proved |
| Axes chosen by a label-blind rule (frozen, or from pooled unlabeled replies) keep validity and weak FWER control over every pair | `judgeRates_choose_smul`, `lawInvariant_choose`, `registered_valid_of_labelBlind_choice`, `registered_weakFWER_of_labelBlind_choice` | proved |
| Axes reading only a view whose array is exchangeable keep strong FWER control while other axes carry an effect | `axisSlice_excess_view`, `registered_strongFWER_unrelatedAxes` | proved (reuses `registered_strongFWER_axisNulls`) |
| An axis chosen after reading labeled replies ("a reply group `0` received"): replies exchangeable, every frozen axis valid, yet p-value `2/2^m` with probability one | `taggedReplies`, `postHocJudge`, `excess_postHoc`, `postHocAxis_exact_invalid` | counterexample, proved |

The naive inflation of `K` independent per-axis tests, `1 - (1 - α)^K`, is
`DifferentialTreatment.familywise_gt`.

## Two-group engine

`mirrorExcess`, `signedMirror`, `absT_signs`, `card_constProfiles`, `statS_signedMirror_eq_top_iff`,
`statS_smul_mirror_eq_top_iff`, `exactPValue_mirror` (p = 2/2^m), `mcRejectProb_mirror_ge`
(rejection chance at least `1 − 2R/2^m`).

## Sanity instances (every hypothesis holds in a non-degenerate case)

| Hypothesis | Sanity theorem |
|---|---|
| `LawInvariant` | `lawInvariant_uniform_orbit`, `sanity_registeredNull` |
| `SubsetPivotal` while the complete null fails | `sanity_subsetPivotal`, `sanity_swap_moves` |
| Axis-null invariance while another axis has an effect | `sanity_axisNulls` |
| Constant shift: both groups reject, nobody named | `sanity_constantShift_rejects` |
| Sign-flip null | `sanity_contrastNull` |
| `Exchangeable` | `sanity_exchangeable` |
| Power of a baseline-free test | `sanity_baselineFree_power` |
| Judge counterexample at `R = 10,000` | `judgeSeesGroup_mc_tenThousand` |
| Noisy blind judge: exchangeable replies, flip rate `1/4`, noise changes the rates | `sanity_noisyJudge` |
| Labeling noise: every group-`1` prompt mislabeled, random cell values, cue-free replies | `sanity_mislabeled` |
| Unrelated axes: exchangeable views while another axis has excess `1` | `sanity_unrelatedAxes` |

## Hypotheses added beyond the paper

* Finite sample spaces and a complete grid (every pair observed on every instruction).
* `|t| = 0` when spread and mean are both zero.
* The spread divides by `m − 1`. With a single instruction `|t|` is `0` or `∞`; the paper skips
  such pairs.
* Monte Carlo shuffles are drawn independently and uniformly, with replacement.
* Strong control needs `NullBlockInvariant` or `SubsetPivotal`; the paper does not state which
  null each pair carries.
* Item 5: judge noise is independent across cells and identically distributed; labeling noise is
  analysed under the null that no model reacts to the cue; axes are blind for each choice.

## Open

* An exact-level statement (`P(p ≤ k/n) = k/n` without ties) is not formalized; only the
  inequality and the grid floor are.
* A stochastic counterexample to "a group bias the baseline shares with the target cannot create
  a rejection" (for example by unequal variances across groups) is not constructed. The
  deterministic cancellation is proved.
* The signed variant of Eq. 5 is not formalized.
