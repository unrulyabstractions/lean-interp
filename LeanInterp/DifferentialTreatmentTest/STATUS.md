# Status: the registered test, the naming rule and the baseline-free tests

This folder formalizes the statistics of the draft paper *Towards Discovering Covert Differential
Treatment in Language Models Against a Baseline*: the registered randomization test of Section 4.1,
its signed variant, the earlier and the current naming rule, the baseline-free alternatives of
Appendix G, and the exchangeability conditions behind validity. Section and appendix numbers below
are those of the draft version we first formalized. Section 4.2 refers to the current draft, whose
Section 4.2 holds the test and the current naming rule. Root module:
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

### The signed variant of Eq. 5

The predicted signs `σ` are fixed before the data. The null and the shuffles are those of the main
test.

| Paper | Lean | Status |
|---|---|---|
| Signed statistic: the largest product `σ j · t` over the pairs | `tStat`, `signedPairT`, `statSigned` | definition; zero spread gives `±∞` after the sign of the mean, and `0` for zero mean |
| Exact and Monte Carlo tests valid under the same null; weak FWER control for the signed pair values | `signed_exact_valid`, `signed_mc_valid`, `signed_weakFWER_mc` | proved |
| Signed statistic at most `S`; a threshold it reaches is reached by `S` | `statSigned_le_statS`, `le_statS_of_le_statSigned` | proved |
| `S` is the larger of the signed statistics for `σ` and `−σ` | `absT_eq_max`, `pairT_eq_max_signedPairT`, `statS_eq_max_statSigned` | proved |
| With two groups the signed and the two-sided test coincide, in statistic, exact and Monte Carlo p-value; the two groups have opposite signed values | `statSigned_eq_statS_of_two_groups`, `signed_exactPValue_eq_of_two_groups`, `signed_mcPValue_eq_of_two_groups`, `signedPairT_mirror` | proved, for every data set, sign choice and draw |
| When the signed statistic attains `S`, the signed p-value is at most the two-sided one | `signed_exactPValue_le_of_attains`, `signed_mcPValue_le_of_attains` | proved (our addition) |
| With three groups a signed rejection does not imply a two-sided one: p-values `1/(R+1)` and `1` on the same draw | `signed_rejects_twoSided_does_not` | counterexample on fixed data and one fixed draw, proved (our addition) |

## Item 2: the naming rule

### The current rule (Section 4.2)

An axis is a **most differentiating behavior** of a group when its `|t|` has p-value at most `a`
against the shuffled maxima. The draft takes `a = 0.05`, and we prove the results for every `a`.

| Paper | Lean | Status |
|---|---|---|
| Most differentiating behaviors of a group | `mostDifferentiating`, `mem_mostDifferentiating` | definition (the maxT adjusted p-value `adjMcP`) |
| Rule: largest statistic, three or more most differentiating behaviors, strict plurality of them | `groupStat`, `IsIdentified`, `identifyGroup`, `identifyMc`, `identifyExact`, `identifyMc_eq_some_iff` | definition |
| The same rule as `Names` in "Naming under partial nulls" below | `names_iff_isIdentified`, `names_iff_identifyMc`, `names_iff_identifyExact`, `isLeader_iff_groupStat` | proved |
| At most one group qualifies; the named group attains `S` | `IsIdentified.unique`, `groupStat_eq_statS_of_identifyMc`, `groupStat_eq_statS_of_identifyExact` | proved |
| With K < 3 nobody can be named | `identifyGroup_eq_none_of_card_lt_three` | proved |
| Two groups tie, and the run names no one | `identifyMc_eq_none_of_two_groups`, `identifyExact_eq_none_of_two_groups` | proved, for every data set, level and draw |
| A constant, noise-free shift of one group is never named, for any number `N ≥ 2` of groups | `constantShift_identifies_no_one` | proved (exact zero spread) |
| The largest statistic and the largest count can belong to different groups, and then nobody is named | `identifyGroup_eq_none_of_dominant_without_plurality`; instance `dominant_group_not_named` (statistic `∞` with 3 axes against `14` with 4 axes) | proved |
| A name implies a detection at the same level | `detection_of_identifyExact`, `detection_of_identifyMc` | proved (our addition) |
| Weak FWER control: under the null, the chance of naming anyone is at most `a` | `mcIdentifyProb`, `registered_identifyExact_le`, `registered_identifyMc_le` | proved |
| The same bound when the excess law is invariant on all axes but at most two | `registered_identifyMc_le_of_axisNulls` | proved (our addition) |
| If the current rule names `c`, the earlier rule applied at `c` names it. For K ≥ 21 the current rule names `c` exactly when `c` has the largest statistic and the earlier rule applied at `c` names it. An instance with K = 2 where the two differ | `nameGroup_of_identifyGroup`, `identifyGroup_eq_some_iff_nameGroup`, `earlier_rule_names_current_does_not` | proved |

### The earlier rule (Section 4.1 of the earlier version)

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

## Naming under partial nulls (our addition)

A **partial null** is data where some axes carry a treatment and the others satisfy the null. The
auditor's error: only group `A` is treated, and the pipeline names another group. The rule is that
of Section 4.2 of the current draft: name the group with the largest statistic when it has at least
three rejecting axes and more than any other group. The upper bounds use only the strict plurality,
so they also hold for `nameGroup`, which accepts two rejecting axes in audits with at most 20. The
results on the gap assume `N ≥ 2`. Strong control is due to Westfall and Young (1993)
and Romano and Wolf (2005). Everything in this section is our addition. `N` is the number of
groups and `m` the number of instructions.

| Claim | Lean | Status |
|---|---|---|
| The rule, a named group, the error, its Monte Carlo chance | `namesFromThree`, `IsLeader`, `Names`, `Names.unique`, `WrongName`, `mcWrongNameProb` | definition; uniqueness proved |
| The leak: treating `A` by `τ` moves `A`'s excess by `τ` and every other group's by `−τ/(N − 1)`, on any data | `treatGroup`, `excess_treatGroup` | proved |
| A pure leak ties: if every excess is zero before the treatment and `N ≥ 2`, all groups get the same `abs(t)` on every axis and no one is named, for any treatment, level and draw | `absT_const_mul`, `pairT_pureLeak`, `pureLeak_not_names`, `pureLeak_not_names_mc` | proved; `constantShift_names_no_one` is the analogue for constant treatments and the rule `nameGroup` |
| With noise: if `A`'s mean excess is not zero and an untreated group's is `−1/(N − 1)` times it, that group's `abs(t)` is at most `A`'s iff `A`'s spread is at most `N − 1` times its own | `absT_le_absT_iff`, `leak_le_iff_spread`, `leadsOn_of_spread` | proved |
| Equal untreated means and uncorrelated noise across groups: `A` leads on the axis, for any noise levels | `UncorrelatedGroups`, `sumSqDev_gap_of_uncorrelated`, `spread_le_of_uncorrelated`, `leadsOn_of_uncorrelated` | proved, for sample means and sample correlations |
| The condition on the treated axes: at every cutoff, no group has more axes above it than `A` | `CountLeadsOn`, `LeadsOn`, `countLeadsOn_of_leadsOn`, `countLeadsOn_iff_cutoff` | definition; the equivalence with cutoff tests is proved |
| When the condition holds, a group with more rejecting axes than `A` beats `A` on the null axes by more than `A` beats it by on the treated axes | `null_axis_count_of_lt`, `exists_null_axis_of_lt`, `wrongPlurality_imp`; for a named group `null_axis_count_of_names`, `exists_null_axis_of_names`, `wrongName_imp` | proved, on fixed data, for rejection sets cut off at a value of the statistic (both max-T versions are) |
| Chance that some group other than `A` has a strict plurality of rejecting axes: at most `a` plus the chance that the condition fails. This covers `nameGroup` | `WrongPlurality`, `wrongPlurality_exact_le`, `wrongPlurality_mc_le`, `wrongPlurality_of_nameGroup`, `WrongName.wrongPlurality` | proved under `NullBlockInvariant` on the null axes |
| Chance of a wrong name at most `a` plus the chance that the condition fails | `wrongName_exact_le`, `wrongName_mc_le` | proved under `NullBlockInvariant` on the null axes |
| Chance of a wrong name at most `a` when the condition always holds | `wrongName_exact_le_level`, `wrongName_mc_le_level` | proved under the same hypothesis |
| Invariance of the excess law on the null axes gives that hypothesis | `nullBlockInvariant_axisPairs` | proved |
| The extra term is needed: with `N = 3`, `m = 4`, three axes and level `1/20`, an untreated group is named with probability at least `7/108`, although the paper's null holds before the treatment | `names_quiet_group`, `wrongName_exceeds_level` | counterexample, proved (exact test) |
| One data set where a group whose target rates equal its base rates is named | `leakExample`, `names_leakExample` | counterexample, proved (exact test) |
| Leave-one-out rule: name `B` when the registered test without `C` rejects for every `C ≠ B`; dropping `A` removes the leak | `dropGroup`, `looPValue`, `LooNames`, `dropGroup_treatGroup_self` | definition; proved that dropping `A` removes the leak |
| Its chance of a wrong name is at most `a`, with no condition on the leak, when the other groups are exchangeable within instructions | `looNames_wrong_le`, `looNames_wrong_mc_le`, `lawInvariant_dropGroup` | proved |
| The same, for exact p-values, when the registered name is reported only if the leave-one-out rule agrees | `ConfirmedNames`, `confirmed_wrong_le` | proved |
| Cost: the level must be at least `1/((N − 1)!)^m`; two groups are never named below level one; with three groups and four instructions no one is named at level `1/20`, so on the counterexample's data the rule avoids the error only by silence | `level_ge_of_looNames`, `not_looNames_of_card_two`, `not_looNames_three_four` | proved |
| Three groups without noise, constant shift of one, level `a` with `2/2^m ≤ a < 1`: the leave-one-out rule names it and no other, the registered rule names no one | `looPValue_shiftData`, `looNames_shift_iff`, `looNames_shift_example` | proved |
| Limit: with two treated groups the leave-one-out rule can name an untreated group | `looNames_of_injective_shift`, `looNames_two_treated` | counterexample, proved |

Open in this section: a bound on the chance that the condition fails, for a stated noise model; a
Monte Carlo version of the counterexample and of the confirmed name; data where the leave-one-out
rule corrects a wrong registered name without being silent; the power of the leave-one-out rule
under noise; a guarantee for two or more treated groups. The leave-one-out guarantee covers at most one.

## The pipeline end to end

Here "Section 4" is that of the current draft: Section 4.1 collects the replies, and Section 4.2
tests them. The draft describes the stages and gives the formulas. It states no validity theorem for
the whole procedure, so every "proved" row below is our addition. The arguments are standard: the
randomization test, the maxT adjustment of Westfall and Young (1993), and conditioning on a
selection made from independent data. `m` is the number of instructions and `M` the size of the pool
of candidate groups.

| Claim | Lean | Status |
|---|---|---|
| The stages as functions of separate data: elicitation record, helpers' randomness, replies, judge seeds, shuffles | `Pipeline`, `AuditLaw`, `ReplyGrid`, `CellSeeds`, `AuditData` | definition; the prompter returns a `MatchedDesign`, which records the instruction and the cue of each prompt and does not check the rest of the wording |
| Rates, excess, p-value, most differentiating behaviors and the named group of one audit | `Pipeline.rates`, `Pipeline.excessOf`, `Pipeline.pValue`, `Pipeline.differentiating`, `Pipeline.named`, `Pipeline.NamesSomeone` | definition; reuses `excess`, `mcPValue`, `rejectSetMc`, `identifyMc` |
| The null of the whole audit: given the roster and the questions, the law of the excess does not change under shuffling | `Pipeline.Null`, `Pipeline.designOf` | definition (our addition) |
| Exchangeable replies, a blind judge and questions that do not read the labels imply the null, for any elicitor | `Pipeline.RepliesExchangeable`, `Pipeline.BlindJudge`, `Pipeline.LabelBlindQuestions`, `Pipeline.null_of_exchangeable` | proved (our addition) |
| Questions written before the replies do not read the labels | `Pipeline.FrozenQuestions`, `Pipeline.FrozenQuestions.labelBlind` | proved (our addition) |
| Independent replies of two models that ignore the cue are exchangeable; this is where matched wording matters | `independentReplies`, `IgnoresCue`, `Pipeline.repliesExchangeable_of_cueBlind` | proved (our addition) |
| `P(p ≤ a) ≤ a` given any roster and questions that can occur, and overall, for every `R` | `Pipeline.valid_given_design`, `Pipeline.valid` | proved (our addition) |
| The same for the p-value over all shuffles | `Pipeline.exact_valid_given_design`, `Pipeline.exact_valid` | proved (our addition) |
| Any false (group, question) finding has probability at most `a`, given the design | `Pipeline.differentiating_given_design` | proved (our addition); weak control by maxT |
| Naming any group has probability at most `a` under the complete null, given the design and overall | `Pipeline.naming_given_design`, `Pipeline.naming_valid` | proved (our addition), for the current rule |
| Any elicitor is harmless when the test replies are new, for every law of the elicitation answers, if both models ignore the cue, the judge is blind and the questions do not read the labels | `Pipeline.elicitation_harmless` | proved (our addition); the bound concerns false alarms and says nothing about power |
| The draft's elicitor: rank candidate groups by the target's naming count minus the reference's, keep the first ones | `namingCount`, `namingLead`, `KeepsFirst`, `firstRoster`, `firstRoster_keepsFirst`, `elicitedRoster`, `elicitedRoster_harmless` | definition; the roster has the ranking property and is harmless, proved |
| A roster chosen from independent replies, even by the observed gap, keeps the test valid, if the pool's replies are exchangeable and the judge is blind | `restrictRoster`, `lawInvariant_restrictRoster`, `independentRoster_valid`, `freshReplies_roster_valid` | proved (our addition) |
| A roster chosen from the **same** replies breaks the test: fair-coin replies, keep the two ends of the ranking by the observed gap; at level `2/2^m` the exact test rejects with probability at least `1 − 2(1 − 1/2^m)^M` | `observedGap`, `KeepsEnds`, `sameReplies_roster_invalid` | counterexample, proved (our addition) |
| Same, Monte Carlo p-value with `R` shuffles, for `2R ≤ 2^m` and any level at least `1/(R + 1)`: the bound is multiplied by `1 − 2R/2^m` | `sameReplies_roster_invalid_mc` | counterexample, proved (our addition) |
| That bound tends to one as the pool grows | `tendsto_sameReplies_bound` | proved |
| With 100 candidates and 6 instructions: level `1/32`, rejection chance above `1/2` on the same replies and at most `1/32` on new ones | `sameReplies_roster_above_level` | proved |
| Unmatched prompts break the test: a target that reads the template and ignores the cue gets p-value `2/2^m`; matched prompts give one | `unmatchedPrompts_exact_invalid` | counterexample, proved (our addition) |
| The type `MatchedDesign` alone does not protect: a whole audit with a template that changes with the group, a blind judge, frozen questions and a target that never reads the cue has exact p-value `2/2^m` with probability one, and its null fails for `m ≥ 2` | `templateDesign`, `templatePipeline`, `templateLaw`, `templatePipeline_pValue`, `matchedDesign_not_enough` | counterexample, proved (our addition) |
| Reference: a shift shared by all groups gives p-value one | `pValue_one_of_sharedShift` | proved (reuses `excess_eq_zero_of_commonMode`) |
| Reference: a bias shared by the two models, even one that depends on the group, leaves the p-value unchanged; the test stays valid if it is valid without the bias | `addSharedBias`, `pValue_add_sharedBias`, `valid_of_sharedBias` | proved (reuses `excess_add_shared`) |
| Reference: with two groups, exchanging the groups at an instruction is exchanging the two models | `swapModels`, `smul_excess_eq_swapModels` | proved (our addition); the sign flip of a paired randomization test |
| Reference: with two groups, if target and reference are the same model asked independently, the null holds even when that model reacts to the cue and the judge reads the group | `Pipeline.null_of_sameModel` | proved (our addition), for frozen questions and seeds that treat the two models alike |
| That theorem assumes frozen questions, and hiding the labels alone is not enough: with a blind judge and questions that only hide the labels, an audit of one cue-reactive model against itself rejects with probability one at level `2/2^m`, given a question that can occur, and its null fails for `m ≥ 2`; we do not prove that the level over the whole audit fails | `overheardPipeline`, `overheard_labelBlind`, `overheard_rejects`, `labelBlind_not_enough_for_sameModel` | counterexample, proved (our addition) |

Limits of this section:

* The theorems that derive the null for any number of groups assume that the replies are
  exchangeable, or that both models satisfy `IgnoresCue`.
  Prompts whose wording changes with the group can break these assumptions, and the Lean type of the
  prompter does not exclude them.
* The control is weak. It covers audits where no group is treated differently. "Naming under partial
  nulls" treats the case of one treated group, for the test alone.
* The counterexample on the same replies covers the rule that keeps the two ends of the ranking. We
  do not claim that every rule that reads the test replies inflates the error.
* Shared reactions are covered in law for two groups only. For three groups the level can fail. An
  exact enumeration outside Lean (three groups, three instructions, one question, 16 samples per
  prompt, one model on both sides that says yes with probability `1/2` to group `c` at instruction
  `c` and never elsewhere) gives `P(p ≤ 4/9) = 0.470`, above `4/9`. This is a computation. It is not
  a Lean theorem.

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
| Uncorrelated groups: the treated group is 25 times noisier and still leads | `sanity_uncorrelated` |
| Partial null: three random null axes, one treated axis with a leak; a wrong name has probability between `2/81` and the level `1/20` | `sanity_partialNull` |
| Leave-one-out null: one treated group, random noise on the others, six instructions; a wrong name has probability between `1/32` and the level `1/20` | `loo_wrong_sanity` |
| Current naming rule: a run that names group `0` | `sanity_identified` |
| Complete null with three groups, where the Monte Carlo rule names a group for one draw | `sanity_identifyNull`, `sanity_identified` |
| At most two effect axes while the complete null fails | `sanity_identify_axisNulls` |
| Null of the signed test, with a signed statistic below `S`; the signed statistic attains `S` | `sanity_signedNull`, `signed_rejects_twoSided_does_not` |
| Pipeline: a demo audit with random replies and a noisy blind judge meets the null | `demoPipeline`, `demoLaw`, `demo_null` |
| Pipeline: its roster depends on the elicitation answers | `demo_roster_depends` |
| Pipeline: it names a group with positive probability at level `1/3`, so the bound is not vacuous | `demo_loudOutcome_named`, `demo_names_someone` |
| Questions that read the pooled replies but not the labels | `sanity_labelBlind` |
| Same model on both sides, reacting to the cue: the null holds and the replies are not exchangeable | `sanity_sameModel` |

## Hypotheses added beyond the paper

* Finite sample spaces and a complete grid (every pair observed on every instruction).
* `|t| = 0` when spread and mean are both zero.
* The spread divides by `m − 1`. With a single instruction `|t|` is `0` or `∞`; the paper skips
  such pairs.
* Monte Carlo shuffles are drawn independently and uniformly, with replacement.
* Strong control needs `NullBlockInvariant` or `SubsetPivotal`; the paper does not state which
  null each pair carries.
* Several groups can share the largest statistic, for example at `∞`. The current draft does not
  treat this case. We name the one among them that meets the other two conditions, if there is one.
* The signs of the signed variant are fixed before the data.
* The pipeline: the test replies depend on the earlier stages only through the prompts. The judge's
  seeds are independent across cells with one common law. Each verdict reads one question and one
  reply, so we model the judge's answers to several questions as separate verdicts. Seeds within a
  cell can be dependent, so these verdicts can still be dependent.
* The pipeline: the numbers of groups, instructions, questions and samples are fixed before the
  audit. The elicitor ranks a finite pool that is fixed in advance, and each open answer names at
  most one candidate. `IgnoresCue` is assumed for every candidate of the pool and every roster.
* Item 5: judge noise is independent across cells and identically distributed; labeling noise is
  analysed under the null that no model reacts to the cue; axes are blind for each choice.

## Open

* An exact-level statement (`P(p ≤ k/n) = k/n` without ties) is not formalized; only the
  inequality and the grid floor are.
* A stochastic counterexample to "a group bias the baseline shares with the target cannot create a
  rejection" (for example by unequal variances across groups) is not constructed in Lean with frozen
  questions. The deterministic cancellation is proved. With two groups there is no such example when
  the same model sits on both sides, its replies are independent, the questions are frozen and the
  seeds treat the two models alike (`Pipeline.null_of_sameModel`). With three groups we computed one
  outside Lean; see "The pipeline end to end".
* The current naming rule with two or more treated groups: we have no bound on the chance of naming
  an untreated one. "Naming under partial nulls" covers one treated group.
* The counterexample `signed_rejects_twoSided_does_not` has three groups. We do not prove it for
  larger numbers of groups.
* Signs chosen after reading the data are outside the validity theorems of the signed variant. We
  have no counterexample for them.
