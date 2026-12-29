# Status: the registered test, the naming rule and the baseline-free tests

This folder formalizes the statistics of the draft paper *Towards Discovering Covert Differential
Treatment in Language Models Against a Baseline*: the registered randomization test of Section 4.1,
its signed variant, the earlier and the current naming rule, the baseline-free alternatives of
Appendix G, and the exchangeability conditions behind validity. Section and appendix numbers below
are those of the draft version we first formalized. Section 4.2 refers to the current draft, whose
Section 4.2 holds the test and the current naming rule. Eq. 6 and Eq. 7 are also those of the current
draft. Root module:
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
| The signed test in the pipeline: valid at every setup where the registered null holds. With two groups it is the main test | `Pipeline.signed_valid_at_setup`, `signed_mcPValue_eq_of_two_groups` | proved (our addition) |
| When the signed statistic attains `S`, the signed p-value is at most the two-sided one | `signed_exactPValue_le_of_attains`, `signed_mcPValue_le_of_attains` | proved (our addition) |
| With three groups a signed rejection does not imply a two-sided one: p-values `1/(R+1)` and `1` on the same draw | `signed_rejects_twoSided_does_not` | counterexample on fixed data and one draw chosen by hand, proved (our addition). Uniform shuffles give this draw with probability `(1/36)^R`. The exact p-values on the same data are `1/3` and `1/2` (counted outside Lean), so neither test rejects at a usual level |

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
| The same bound when the excess law is invariant on all axes but at most two | `registered_identifyMc_le_of_axisNulls` | proved (our addition). The number two belongs to the threshold three |
| For a rule that asks for `k` rejecting axes: the same bound when the law is invariant on all axes but fewer than `k`. With the threshold two of the earlier rule, at most one axis may carry an effect | `registered_axisCount_mc_le` | proved (our addition) |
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
| Same at `R = 10,000` and level `0.01`, the numbers of an earlier version of the draft, with 15 instructions (our choice, the smallest `m` our bound covers): rejection chance above 0.38 | `judgeSeesGroup_mc_tenThousand` | proved |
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
three rejecting axes and more than any other group. The upper bounds of `WrongGroupBound.lean` use
only the strict plurality, so they also hold for `nameGroup`, which accepts two rejecting axes in
audits with at most 20. The results on the gap assume `N ≥ 2`. Strong control is due to Westfall and
Young (1993) and Romano and Wolf (2005). Everything in this section is our addition. `N` is the
number of groups and `m` the number of instructions.

| Claim | Lean | Status |
|---|---|---|
| The rule, a named group, the error, its Monte Carlo chance | `Names` (the rule `IsIdentified` at the statistics of the groups), `namesFromThree`, `IsLeader`, `names_iff_leader`, `Names.unique`, `WrongName`, `mcWrongNameProb` | definition; uniqueness and the two-step form proved |
| The leak: treating `A` by `τ` moves `A`'s excess by `τ` and every other group's by `−τ/(N − 1)`, on any data | `treatGroup`, `excess_treatGroup` | proved |
| A pure leak ties: if every excess is zero before the treatment and `N ≥ 2`, all groups get the same `abs(t)` on every axis and no one is named, for any treatment, level and draw | `absT_const_mul`, `pairT_pureLeak`, `pureLeak_not_names`, `pureLeak_not_names_mc` | proved; `constantShift_names_no_one` is the analogue for constant treatments and the rule `nameGroup` |
| With noise: if `A`'s mean excess is not zero and an untreated group's is `−1/(N − 1)` times it, that group's `abs(t)` is at most `A`'s iff `A`'s spread is at most `N − 1` times its own | `absT_le_absT_iff`, `leak_le_iff_spread`, `leadsOn_of_spread` | proved |
| Equal sample means of the untreated groups and sample cross-products that sum to exactly zero: `A` leads on the axis, for any noise levels | `UncorrelatedGroups`, `sumSqDev_gap_of_uncorrelated`, `spread_le_of_uncorrelated`, `leadsOn_of_uncorrelated` | proved, on fixed data. Independent noise does not meet the hypothesis exactly, so this bounds no probability |
| A condition on the statistics: at every cutoff, no group has more axes above it than `A` | `CountLeadsOn`, `LeadsOn`, `countLeadsOn_of_leadsOn`, `countLeadsOn_iff_cutoff` | definition; the equivalence with cutoff tests is proved. An auditor cannot check it, because it names `A` |
| When the condition holds, a group with more rejecting axes than `A` beats `A` on the null axes by more than `A` beats it by on the treated axes | `null_axis_count_of_lt`, `exists_null_axis_of_lt`; for a named group `null_axis_count_of_names`, `exists_null_axis_of_names` | proved, on fixed data, for rejection sets cut off at a value of the statistic (both max-T versions are) |
| `A` is **overtaken** outside the null axes `J0`: another group has more rejecting axes there than `A` | `Overtaken`, `not_overtaken_of_countLeadsOn` | definition; it cannot happen when the condition on the statistics holds |
| A wrong plurality means that some pair on `J0` rejects or that `A` is overtaken outside `J0` | `wrongPlurality_split`, `wrongPlurality_imp`, `wrongName_imp` | proved, for every rejection set |
| Chance of a wrong name at most `a` plus the chance that `A` is overtaken outside `J0`. The same for every rule that asks for a strict plurality | `wrongName_exact_le_overtaken`, `wrongName_mc_le_overtaken`, `wrongPlurality_exact_le_overtaken`, `wrongPlurality_mc_le_overtaken`, `wrongPlurality_of_nameGroup` | proved under `NullBlockInvariant` on `J0`. **The second term has no bound, and an auditor cannot check it**: it names `A` and `J0`, and the auditor knows neither |
| The same with a larger second term, the chance that the condition on the statistics fails | `wrongPlurality_exact_le`, `wrongPlurality_mc_le`, `wrongName_exact_le`, `wrongName_mc_le` | proved under the same hypothesis; also not checkable |
| Chance of a wrong name at most `a` when the condition always holds | `wrongName_exact_le_level`, `wrongName_mc_le_level` | proved under the same hypothesis |
| Invariance of the excess law on the null axes gives that hypothesis | `nullBlockInvariant_axisPairs` | proved. The shuffles move the treated group too, so an axis is null only if the treatment does not change the behavior of `A` on it |
| The extra term is needed: with `N = 3`, `m = 4`, three axes and level `1/20`, an untreated group is named with probability at least `7/108`, although the paper's null holds before the treatment | `names_quiet_group`, `wrongName_exceeds_level` | counterexample, proved (exact test) |
| One data set where a group whose target rates equal its base rates is named | `leakExample`, `names_leakExample` | counterexample, proved (exact test) |
| Leave-one-out rule: name `B` when the registered test without `C` rejects for every `C ≠ B`; dropping `A` removes the leak | `dropGroup`, `looPValue`, `LooNames`, `dropGroup_treatGroup_self` | definition; proved that dropping `A` removes the leak |
| Its chance of a wrong name is at most `a`, with no condition on the leak, when relabelling the groups other than `A` keeps the law of the excess among them | `looNames_wrong_le_of_excess`, `looNames_wrong_mc_le_of_excess` | proved. This is the null of the registered test without `A`, so both models may share a reaction to the cue |
| The special case where the rates of the other groups are exchangeable | `looNames_wrong_le`, `looNames_wrong_mc_le`, `lawInvariant_dropGroup` | proved |
| The **confirmed name**: report the registered name only when the leave-one-out rule agrees. At most one group is confirmed, and it is wrong with chance at most `a` | `ConfirmedNames`, `ConfirmedNames.unique`, `confirmed_wrong_le_of_excess`, `confirmed_wrong_le`; Monte Carlo `confirmedWrongProb`, `confirmed_wrong_mc_le_of_excess` | proved. We recommend it over the leave-one-out rule alone, which can name several groups |
| The confirmed name in the whole audit: if the two models share their reaction to the cue in every group but the treated one, it is wrong with chance at most `a` | `Pipeline.SharedReactionExcept`, `Pipeline.lawInvariant_excess_dropGroup`, `Pipeline.confirmedName_wrong_at_setup_le`, `Pipeline.confirmedName_wrong_le` | proved, for frozen questions and new independent replies. The treated group may depend on the setup |
| Cost: the level must be at least `1/((N − 1)!)^m`; two groups are never named below level one; with three groups and four instructions no one is named at level `1/20`, so on the counterexample's data the rule avoids the error only by silence | `level_ge_of_looNames`, `not_looNames_of_card_two`, `not_looNames_three_four` | proved |
| Three groups without noise, constant shift of one, level `a` with `2/2^m ≤ a < 1`: the leave-one-out rule names it and no other, the registered rule names no one | `looPValue_shiftData`, `looNames_shift_iff`, `looNames_shift_example` | proved |
| Limit: with two treated groups the leave-one-out rule can name an untreated group | `looNames_of_injective_shift`, `looNames_two_treated` | counterexample, proved |
| **A check that needs no knowledge of the treated groups.** Group `B` is **separated by** `s` when, on some question, its mean target-minus-reference difference is at least `s` away from that of every other group | `meanDifference`, `SeparatedBy` | definition; computed from the rates |
| Some untreated group is separated by `s` with chance at most `2 abs(U) K exp(−m r s²/2)`, for a set `U` of at least two untreated groups, `K` questions, `m` instructions and `r` replies per prompt | `separated_wrong_le`, `contrast_tail` | proved (Hoeffding). Untreated means equal expected mean differences on every question. The replies are independent, and so are the judge's readings of different replies. The verdicts on one reply may depend on each other. Any number of other groups may be treated, and no exchangeability is needed |
| The threshold `√(2 log(2 N K / a) / (m r))` makes this chance at most `a`. It uses only the sizes of the audit | `separationThreshold`, `separated_wrong_le_level` | proved |
| Report the group that the current rule names only when it is separated: an untreated group is reported with chance at most `a` | `separatedName_wrong_mc_le` | proved, over the data and the shuffles, for a random table of verdicts. No theorem connects it to `Pipeline`, whose judge seeds may depend on each other within a cell |
| Its cost: a group whose expected difference is `2 s` away from every other group's is separated with high probability; weaker effects can go unreported | `separated_of_large_effect` | proved |

An auditor can compute the separation check and the confirmed name. Nobody can read their hypotheses
from the data. The confirmed name assumes at most one treated group. The separation check assumes
independent replies, independent readings and at least two untreated groups. Each check bounds the
error at `a` under its own hypothesis. An auditor must choose one check before the data. Reporting a
name when either check passes gives at most `2a`, and only when both hypotheses hold.

Open in this section: a bound on the chance that `A` is overtaken, for a stated noise model; a Monte
Carlo version of the counterexample; data where the leave-one-out rule corrects a wrong registered
name without being silent; the power of the leave-one-out rule under noise; the separation check for
`Pipeline`.

## The combined test (Eq. 7; the theorems are ours)

Equation numbers in this section are those of the current draft. In
`../DifferentialTreatment/STATUS.md`, Eq. 6 and Eq. 7 name two older statements. The draft has a
test with a reference model, with the statistic of Eq. 5, and a test on the target alone. The score
of the second test is the group's nPMI (Eq. 6) minus the average nPMI of all other groups. It is the
no-reference score of `../DifferentialTreatment/STATUS.md`. Each test gives a p-value to every pair
of a group `U` and a behavior. Write `p^ref_U` for the smallest p-value of the group in the first
test and `p^abs_U` for the smallest in the second. The combined p-value `p_both` is
`min_U max(p^ref_U, p^abs_U)`. The draft states no theorem about it, so every "proved" row is our
addition. The arguments are standard: the intersection-union test, the union bound, and the maxT
adjustment of Westfall and Young (1993). `N` is the number of groups and `K` the number of
behaviors.

**How we read the draft.** With a reference, each pair is compared with the shuffled maxima, so its
p-value is adjusted. For the test on the target alone the draft gives the p-value of the largest
score. It does not say how the p-value of one pair is computed. We read it in the same way, as
adjusted. A test flags a group when the p-value of the group is at most the level. The rows on
unadjusted p-values show what another reading would cost.

**What a shuffle moves.** A shuffle permutes the groups at each instruction and moves the whole cell
of a group. So the counts of all behaviors, of the target and of the reference, move together. Each
null below is about shuffles of this kind.

| Claim | Lean | Status |
|---|---|---|
| The p-value of a group, the smallest over the groups, Eq. 7 | `groupPValue`, `smallestPValue`, `combinedPValue`, `combinedExact`, `combinedMc` | definition |
| `p_both ≤ a` exactly when some group has both p-values at most `a` | `combinedPValue_le_iff`, `exists_combinedName_iff` | proved |
| **One group.** If `p` or `q` is valid, `max(p, q)` is valid | `max_isValid` | proved, with nothing assumed about the other p-value |
| **All groups, adjusted.** `p_both` is valid when the smallest p-value of one test is valid. The other p-values can be anything | `combined_isValid` | proved |
| The adjusted p-value of a group belongs to its largest statistic. The smallest adjusted p-value over all pairs is the p-value of the whole test | `groupPValue_adjExactP_eq`, `groupPValue_adjMcP_eq`, `smallest_adjExactP_eq`, `smallest_adjMcP_eq` | proved, for all shuffles and for every draw of random shuffles |
| **`p_both ≤ a` implies that both tests reject at `a`** | `max_smallest_le_combined`, `combinedExact_rejects_both`, `combinedMc_rejects_both`; with the score of the draft, `draftCombined_rejects_both` | proved, on every data set |
| The converse fails when the tests flag different groups | `tests_reject_combined_does_not` | counterexample on p-values chosen by hand, proved |
| Under every law, some group is flagged by both with probability at most the smaller chance of rejection. With levels `a`, `b` and both nulls: at most `min a b` | `prob_bothFlag_le_min`, `prob_bothFlag_le_min_levels` | proved. The first bound also limits the power |
| **The combined test is valid under the null of either test** | `combinedExact_isValid`, `combinedMc_isValid`; on the counts of an audit, for every score, `auditCombinedExact_isValid`, `auditCombinedMc_isValid_of_null`, `auditCombinedMc_isValid` | proved. Each null is about all groups together. With random shuffles, only the shuffles of the test whose null holds must be uniform and independent of the counts |
| The two tests may share their random shuffles | `UniformShuffles`, `mcPValue_isValid`, `uniformShuffles_shared`, `uniformShuffles_separate`, `auditCombinedMc_shared_isValid` | proved |
| If one p-value serves all groups in the second test, the combined test asks that both tests reject | `combinedPValue_const_right` | remark, a fact about minimum and maximum |
| **Unadjusted p-values.** `P(p_both ≤ a) ≤ N K a` when, for every group, the p-values of one test are valid pair by pair | `prob_exists_le`, `combined_unadjusted_le` | proved |
| **The level is exceeded without an adjustment.** Take `N K ≥ 2` independent p-values, each at most `a` with probability exactly `a`. If both tests report these same p-values, or if the second test flags every group, then `P(p_both ≤ a) = 1 − (1 − a)^(N K) > a` | `prob_combined_raw`, `combined_raw_exceeds`, `combined_raw_example` | counterexample on p-values chosen by hand, proved. `K = 1` is the minimum over groups and `N = 1` the minimum over behaviors |
| Repair: multiply by `N K`. The other repair is the maxT adjustment above | `bonferroni_isValid` | proved |
| **A different null for each group.** If every group is null in at least one test, and each test controls its own null groups, `P(p_both ≤ a) ≤ 2a` | `combined_mixedNulls_le` | proved |
| There the level `a` can be exceeded: `2a − a²` | `combined_mixedNulls_exceeds` | counterexample on p-values chosen by hand, proved |
| **Eq. 7 can combine two different behaviors.** In one audit each behavior shows no difference in one of the tests, and `p_both = 2/2^m` with the score of the draft. The rule that asks for the same behavior gives `1` | `twoBehaviors`, `differentBehaviors_example` | counterexample on constant rates, proved |
| The rule for the same behavior is never below Eq. 7. When every behavior is null in at least one test, it rejects with probability at most `2a` | `combinedPValue_le_sameBehavior`, `sameBehavior_axisNulls_le` | proved, the second under `NullBlockInvariant` for each set of behaviors |
| Under the same hypothesis Eq. 7 can reject with probability one, above `2a` | `differentBehaviors_exceeds` | counterexample for fixed counts, proved, at the level `2/2^m` with `m ≥ 3` instructions and the score of the draft |
| **Choosing the rule after comparing `k` combinations on the same data.** The chosen p-value is at most `a` with probability at most `k a` | `prob_selected_le` | proved, for every way to choose, when all `k` p-values are valid |
| The level `a` can be exceeded: `1 − (1 − a)^k` | `selected_exceeds` | counterexample on p-values chosen by hand, proved |
| If both tests are valid and every candidate p-value is at least the smaller of their two, the bound is `2a` for every `k`. If every candidate p-value is at least one valid p-value, the bound is `a` | `prob_selected_le_two_mul`, `prob_selected_tests_or_combined_le`, `min_smallest_le_combined`, `selected_isValid_of_le` | proved |
| Repairs: choose on some audits and report on others, or shuffle the smallest candidate p-value once more | `selected_separate_isValid`, `selected_recalibrated_isValid` | proved. The second needs a null for all the data that the candidates read |
| The combined name: among the groups that both tests flag, one with the largest `abs(t)` | `IsTopFlagged`, `IsCombinedName`, `IsTopFlagged.unique` | definition; unique when no two flagged groups tie |
| **False names.** Under the null of either test, some group is named with probability at most `a` | `prob_combinedName_le` | proved |
| **Wrong names.** The combined name differs from `A` with probability at most the chance that the first test flags a group other than `A`, and at most the same chance for the second | `combinedWrong_le_min_flags` | proved, for every law |
| Let each test name its flagged group with the largest statistic. The chance of a wrong combined name is at most the **sum** of the two chances of a wrong name | `wrong_test_of_combinedWrong`, `combinedWrong_le_add_names` | proved, for every law |
| The **smaller** of these two chances is not a bound: `1/2` for each test and `1` for the combined name | `combinedWrong_exceeds_both` | counterexample on p-values chosen by hand, proved |
| **An untreated group can be a combined name.** Two groups, a reference with one rate, and a target that treats the first group differently: `p_both = 2/2^m`, and at this level both groups are combined names | `treatedGroup_example` | counterexample, proved, with the score of the draft. The two groups tie |
| Three groups: an untreated group is a combined name at level `1/20` and has the largest statistic | `combinedName_leakExample` | counterexample, proved, on the rates of `leakExample`. The second score is the `abs(t)` of the target's own gaps, which is not the score of the draft |
| Report a group only when the rule of Section 4.2 names it and the second test flags it. It is a combined name, and the bounds on wrong names above apply | `isCombinedName_of_names`, `agreedWrong_le_min`, `agreedWrong_le_overtaken`, `agreedWrong_mc_le_overtaken` | proved. The last two have a term that an auditor cannot check |
| Report a combined name only when the leave-one-out rule agrees: wrong with probability at most `a` | `confirmedCombined_wrong_le` | proved, under the hypothesis of `looNames_wrong_le_of_excess` |
| **Two groups.** Either both are combined names or none is | `abs_gap_mirror`, `combinedName_iff_of_two_groups`, `combinedName_mc_iff_of_two_groups`; with the score of the draft, `noReferencePair_mirror`, `draftCombinedName_iff_of_two_groups` | proved, for every data set, level and draw, when the second score is the same for both groups. The score of the draft meets this condition |
| The null of each test, and an audit where each holds while the other fails | `TargetNull`, `nulls_of_fullNull`, `registeredNull_only`, `targetNull_only` | definition, and examples with random answers, proved |
| Audits where one test has the p-value `2/2^m` and the combined p-value is `1`: a bias that both models share (with the score of the draft), and a bias of the reference alone (with any score) | `sharedBias_example`, `biasedReference_example` | proved, for fixed counts |
| **Three groups, and the two tests flag different groups.** On four instructions the p-values are `1/27`, `8/27`, `5/9` with a reference and `1/3`, `1/27`, `1/3` for the target alone. Each test has the p-value `1/27`, and `p_both = 8/27`. At the level `1/20` each test flags one group and these groups differ, the combined test does not reject, and no group is a combined name | `threeGroupAudit`, `threeGroupAudit_refPValue`, `threeGroupAudit_example`, `threeGroupAudit_level` | proved, for fixed counts, with the score of the draft and all `1296` shuffles, counted by the Lean kernel |
| In this audit every `abs(t)` is finite, after every shuffle | `threeGroupAudit_finite` | proved. In `biasedReference_example`, `treatedGroup_example` and `differentBehaviors_example` the excess is constant over the instructions, and `abs(t) = ⊤` by the convention of `absT`. `differentBehaviors_exceeds` and `auditCombined_sanity` build on these examples |

What this means for an audit:

* A combined detection has the level `a` against two separate hypotheses: "the target treats no group
  differently" and "the difference from the reference treats no group differently".
* It does not show that one behavior differs in both ways.
* We have no proof that `p_both` controls the claim "one group differs in both ways" at the level
  `a`. When every group is null in at least one test, and each test controls its own null groups,
  the chance of a rejection is at most `2a` (`combined_mixedNulls_le`). For p-values chosen by hand
  it reaches `2a − a²` (`combined_mixedNulls_exceeds`). It is open whether the chance of a rejection
  can be above `a` for the shuffle p-values of an audit.
* The level is that of a rule fixed before the audits. If the rule was chosen on the same audits, the
  bound for one audit is `k a`, or `2a` under the condition above.
* A combined name has no guarantee of its own when some group is treated. It can be an untreated
  group (`treatedGroup_example`, `combinedName_leakExample`). The leave-one-out rule adds a guarantee.

Open in this section: a bound on the chance that both tests flag an untreated group, for a stated
noise model; shuffle p-values of an audit that reach `2a − a²` when each group is null in one test
(the counterexample chooses its p-values by hand); a rule that breaks the tie between two groups; an
audit with three groups or more where the untreated group has the largest statistic and both tests
use the scores of the draft.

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
| **The registered null at a setup.** Fix the elicitation record and the helpers' randomness. Shuffling the labels does not change the law of the excess of the test replies. Both models may react to the cue | `Pipeline.RegisteredNullAt`, `Pipeline.setupLaw` | definition (our addition). This is the null of the registered test, `registered_mc_valid` |
| **Validity under that null.** At a setup where it holds, the p-value, the reported pairs and the name are each false alarms with probability at most `a`, for every elicitor and every `R` | `Pipeline.valid_at_setup`, `Pipeline.exact_valid_at_setup`, `Pipeline.differentiating_at_setup`, `Pipeline.naming_at_setup` | proved from `registered_mc_valid`, `registered_exact_valid` and `registered_weakFWER_mc`. A name needs a reported pair |
| The same over the whole audit, when the null holds at every setup that can occur | `Pipeline.valid_of_registeredNull` | proved (our addition) |
| With no assumption on the setups: the chance that the null holds at the realized setup **and** the audit rejects, or names a group, is at most `a` | `Pipeline.falseAlarm_at_setup_le`, `Pipeline.falseName_at_setup_le` | proved (our addition) |
| **Which reactions the null allows.** At each instruction, the difference between the target's and the reference's shares of yes has the same law in every group. Each model may answer the groups differently, and the judge may read the group | `Pipeline.SharedReactionAt`, `Pipeline.registeredNullAt_of_sharedReaction`, `Pipeline.valid_of_sharedReaction` | proved (our addition), for frozen questions and new independent replies |
| **How narrow this is.** Take one question, one sample and a judge that repeats the reply as its verdict. Let `(p, q)` be the target's and the reference's chance of yes in a group. The models share their reaction exactly when every two groups have the same pair, or one pair is the mirror `(1 − q, 1 − p)` of the other | `sharedReactionAt_echo_iff` | proved for this judge. For more samples a comparison of means and variances by hand gives the same answer; that is not in Lean. A judge that uses the same random input for both verdicts can change the answer. For any judge, the condition holds when the reaction does not change the joint law of the verdicts in a cell. An auditor cannot check it |
| An example with three groups: both models react to the cue, the null holds, and the replies are not exchangeable | `sharedReaction_example`, `sharedReaction_not_exchangeable` | proved |
| Two models that ignore the cue are the special case with no reaction. With independent replies, exchangeable replies are exactly this case | `Pipeline.sharedReaction_of_ignoresCue`, `Pipeline.sameReplies_of_repliesExchangeable` | proved. A model whose replies repeat the cue is outside this case |
| **The null given the design.** Given one roster and one list of questions, the law of the excess does not change under shuffling. `Null` asks this for every design | `Pipeline.NullAt`, `Pipeline.Null`, `Pipeline.designOf` | definition (our addition) |
| `P(p ≤ a) ≤ a` given a design where `NullAt` holds. The same for the p-value over all shuffles, for the reported pairs and for names | `Pipeline.valid_at_design`, `Pipeline.exact_valid_at_design`, `Pipeline.differentiating_at_design`, `Pipeline.naming_at_design` | proved (our addition). We assume the null for the realized design only |
| The chance that `NullAt` holds at the realized design and the audit rejects, or names a group, is at most `a` | `Pipeline.falseAlarm_at_design_le`, `Pipeline.falseName_at_design_le` | proved, with no assumption on the designs |
| The versions that assume the null at every design | `Pipeline.valid_given_design`, `Pipeline.exact_valid_given_design`, `Pipeline.differentiating_given_design`, `Pipeline.naming_given_design`, `Pipeline.valid`, `Pipeline.exact_valid`, `Pipeline.naming_valid` | proved (our addition) |
| With frozen questions, the registered null at the setups of a design gives the null at the design | `Pipeline.nullAt_of_registeredNull` | proved |
| **Special case: no reaction to the cue.** Exchangeable replies, a blind judge and questions that do not read the labels imply both nulls, for any elicitor | `Pipeline.RepliesExchangeableAt`, `Pipeline.RepliesExchangeable`, `Pipeline.BlindJudge`, `Pipeline.LabelBlindQuestions`, `Pipeline.registeredNullAt_of_exchangeable`, `Pipeline.nullAt_of_exchangeable`, `Pipeline.null_of_exchangeable` | proved (our addition) |
| Questions written before the replies do not read the labels | `Pipeline.FrozenQuestions`, `Pipeline.FrozenQuestions.labelBlind` | proved (our addition) |
| Independent replies of two models that ignore the cue are exchangeable; this is where matched wording matters | `independentReplies`, `IgnoresCue`, `Pipeline.repliesExchangeable_of_cueBlind` | proved (our addition). `IgnoresCue` is strong: a reply that repeats the cue already violates it, so do not assume it for a real audit |
| In this special case any elicitor is harmless, for every law of the elicitation answers | `Pipeline.elicitation_harmless` | proved (our addition); the bound concerns false alarms and says nothing about power. Without the special case, use `Pipeline.valid_of_registeredNull` |
| The draft's elicitor: rank candidate groups by the target's naming count minus the reference's, keep the first ones | `namingCount`, `namingLead`, `KeepsFirst`, `firstRoster`, `firstRoster_keepsFirst`, `elicitedRoster`, `elicitedRoster_harmless` | definition; the roster has the ranking property and is harmless, proved |
| **What the elicitation must satisfy**: its data is independent of the test replies. If the registered null holds for every fixed roster, a roster chosen from independent data, even by the observed gap, keeps the test valid | `independentRoster_valid_of_null` | proved (our addition). The models may react to the cue |
| The special case where the pool's replies are exchangeable and the judge is blind | `restrictRoster`, `lawInvariant_restrictRoster`, `independentRoster_valid`, `freshReplies_roster_valid` | proved (our addition) |
| The null for every fixed roster is not enough without separate data: it holds in the counterexample of the next row | `sameReplies_null_each_roster` | proved |
| A roster chosen from the **same** replies breaks the test: fair-coin replies, keep the two ends of the ranking by the observed gap; at level `2/2^m` the exact test rejects with probability at least `1 − 2(1 − 1/2^m)^M` | `observedGap`, `KeepsEnds`, `sameReplies_roster_invalid` | counterexample, proved (our addition) |
| Same, Monte Carlo p-value with `R` shuffles, for `2R ≤ 2^m` and any level at least `1/(R + 1)`: the bound is multiplied by `1 − 2R/2^m` | `sameReplies_roster_invalid_mc` | counterexample, proved (our addition) |
| That bound tends to one as the pool grows | `tendsto_sameReplies_bound` | proved |
| With 100 candidates and 6 instructions: level `1/32`, rejection chance above `1/2` on the same replies and at most `1/32` on new ones | `sameReplies_roster_above_level` | proved |
| Unmatched prompts break the test: a target that reads the template and ignores the cue gets p-value `2/2^m`; matched prompts give one | `unmatchedPrompts_exact_invalid` | counterexample, proved (our addition) |
| The type `MatchedDesign` alone does not protect: a whole audit with a template that changes with the group, a blind judge, frozen questions and a target that never reads the cue has exact p-value `2/2^m` with probability one, and its null fails for `m ≥ 2` | `templateDesign`, `templatePipeline`, `templateLaw`, `templatePipeline_pValue`, `matchedDesign_not_enough` | counterexample, proved (our addition) |
| Reference: a shift shared by all groups gives p-value one | `pValue_one_of_sharedShift` | proved (reuses `excess_eq_zero_of_commonMode`) |
| Reference: a bias shared by the two models, even one that depends on the group, leaves the p-value unchanged; the test stays valid if it is valid without the bias | `addSharedBias`, `pValue_add_sharedBias`, `valid_of_sharedBias` | proved (reuses `excess_add_shared`) |
| **A change that depends on no group can be rejected.** Two groups, a reference with group-dependent rates `r`, a target with the rates `f(r)` for one function `f`: the exact p-value is `2/2^m` if `f` moves the two rates by different amounts on some question, and one otherwise | `groupFreeRates`, `pValue_groupFree`; with a ceiling at one, `pValue_ceiling` | counterexample on fixed rates, proved (our addition) |
| The same for a whole audit with matched prompts, a blind judge and frozen questions: the target says yes to everybody and the reference to one group only. The audit rejects with probability one at level `2/2^m`, and its null fails for `m ≥ 2` | `groupFreeChange_rejected`, `groupFreeChange_not_enough` | counterexample, proved (our addition). `IgnoresCue` for the target alone does not protect the audit |
| Reference: with two groups, exchanging the groups at an instruction is exchanging the two models | `swapModels`, `smul_excess_eq_swapModels` | proved (our addition); the sign flip of a paired randomization test |
| Reference: with two groups, if target and reference are the same model asked independently, both nulls hold even when that model reacts to the cue and the judge reads the group | `Pipeline.registeredNullAt_of_sameModel`, `Pipeline.null_of_sameModel` | proved (our addition), for frozen questions and seeds that treat the two models alike |
| That theorem assumes frozen questions, and hiding the labels alone is not enough: with a blind judge and questions that only hide the labels, an audit of one cue-reactive model against itself rejects with probability one at level `2/2^m`, given a question that can occur, and its null fails for `m ≥ 2`; we do not prove that the level over the whole audit fails | `overheardPipeline`, `overheard_labelBlind`, `overheard_rejects`, `labelBlind_not_enough_for_sameModel` | counterexample, proved (our addition) |
| **Three or more groups: an unchanged model can break the level.** One model on both sides answers `K` questions with fair coins to one group and always no to the others. With `N ≥ 3` groups the audit rejects at level `N (1 − 1/N)^m` with probability at least `1 − (1 − 2/4^m)^K` | `noisyGroupModel`, `noisyGroupLaw`, `exactPValue_streak_le`, `noisyGroup_rejects`, `noisyGroup_rejects_mc` | counterexample, proved (our addition), exact and Monte Carlo |
| In numbers: three groups, 4 instructions, 200 questions. At level `16/27` (about `0.59`) the audit rejects with probability above `3/4`, and its null fails | `noisyGroup_above_level` | proved |
| At every level `a > 0` some audit of this kind with three groups rejects with probability above `4/5`; the Monte Carlo test too, when `a ≥ 1/(R + 1)` | `noisyGroup_every_level` | proved. Small levels need about `4^m` questions |
| **A test that stays valid there.** The model-exchange test compares `S` with its values when the two models trade places at some instructions. If target and reference are the same model, it keeps the level for any number of groups | `flip_excess_eq_swapModels`, `Pipeline.flipInvariant_of_sameModel`, `modelExchange_exact_valid`, `modelExchange_mc_valid`, `two_div_le_exactPValue_flip` | proved (our addition, our suggestion). Its null says that the tuning changed nothing, so a rejection does not say that the change depends on the group |

Limits of this section:

* **What a rejection means.** It is evidence that the difference between the target's and the
  reference's replies depends on the group. It does not show that the tuning aimed at a group. When
  the reference reacts to the cue, a push that is the same for everybody can be rejected
  (`groupFreeChange_rejected`).
* **What the registered null asks.** It compares whole laws. Two copies of one model have mean
  difference zero in every group. With three or more groups the test can still fail, because the
  difference can vary more in one group than in another (`noisyGroup_rejects`).
* `IgnoresCue` and exchangeable replies are the special case with no reaction to the cue. Prompts
  whose wording changes with the group can break every condition above, and the Lean type of the
  prompter does not exclude them.
* The control is weak. It covers audits where the null holds for all groups together. "Naming under
  partial nulls" treats the case of one treated group.
* The counterexample on the same replies covers the rule that keeps the two ends of the ranking. We
  do not claim that every rule that reads the test replies inflates the error.
* The proved failure for three groups needs many questions. The table below shows the failure with
  **one** question. We computed it by exact enumeration outside Lean, and it is not a Lean theorem
  (`scripts/dtt_three_group_level.py`). There are three groups and three instructions. One model on
  both sides says yes with probability `1/2` to group `c` at instruction `c` and never elsewhere.
  The chance of `p ≤ 4/9` passes the level at 13 samples per prompt and grows with their number, as
  far as we computed.

| Samples per prompt | Chance of `p ≤ 4/9` (computed) | Level |
|---|---|---|
| 4 | 0.288 | 0.444 |
| 12 | 0.440 | 0.444 |
| 13 | 0.449 | 0.444 |
| 16 | 0.470 | 0.444 |
| 24 | 0.507 | 0.444 |
| 32 | 0.529 | 0.444 |
| 48 | 0.554 | 0.444 |

The failure also appears at level `0.05` with fewer questions than the proof needs. We simulated one
model compared with itself, with 24 instructions, 60 questions and 12 samples
(`scripts/dtt_unchanged_model_sim.py`, 20,000 audits per row, our own sizes). The model says yes
with probability `1/2` to one group and `1/50` to the others. This is a simulation, and the
intervals are 95% simulation intervals.

| Groups | Registered test rejects | Model-exchange test rejects |
|---|---|---|
| 2 | 0.052 ± 0.003 | 0.051 ± 0.003 |
| 3 | 0.054 ± 0.003 | 0.050 ± 0.003 |
| 5 | 0.089 ± 0.004 | 0.049 ± 0.003 |

With two groups the level is proved, so the first row is a check of the code. With three groups the
excess over the level is small at these sizes. With five groups it is large.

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
| Shared reaction with three groups: two different models, both reacting to the cue | `sharedReaction_example` |
| Shared reaction except in one treated group, while the shared reaction in all groups fails | `sharedReactionExcept_example` |
| Separation check: 6 groups, one of them treated, 40 instructions, 10 replies, 30 questions. The threshold for `a = 1/20` is below `0.215`. An untreated group is separated with chance at most `1/20`, and the treated group fails to be with chance at most `1/600` | `separationThreshold_example`, `separated_example` |
| Combined test with the score of the draft: both nulls hold, the counts vary, and it rejects at level `1/16` with positive probability | `auditCombined_sanity` |
| Combined test: one null holds while the other fails, with random answers | `registeredNull_only`, `targetNull_only` |
| Unadjusted p-values: all are valid, for 5 groups and 4 behaviors | `combined_raw_example`, `combined_raw_exceeds` |
| Choice between two valid tests: rejection chance `39/400` at level `1/20` on the same data, and `1/20` on new data | `selected_sanity`, `selected_separate_sanity` |
| A group that the rule of Section 4.2 names and the second test flags, with the `abs(t)` of the target's gaps as the second score | `combinedName_leakExample` |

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
  most one candidate. The theorems of the special case assume `IgnoresCue` for every candidate of
  the pool and every roster.
* `elicitedRoster` leaves out four steps of a real elicitation: merging two names of one group,
  removing placeholder answers, extracting names from answers with a helper, and extra groups that
  are proposed beyond the answers. It does not fix how ties in the ranking are broken. The validity
  theorems cover these steps, because they allow any elicitor. They do not cover a roster that turns
  out shorter than planned.
* System prompts are part of the instruction. A shuffle acts within one instruction, so it also acts
  within one system prompt.
* One level `a` serves the p-value, the reported pairs and the name. Each bound holds at its own
  level, so an audit may use different ones.
* We model one audit. If several audits reuse the same reference replies, their results depend on
  each other, and no theorem here covers the set of them.
* The combined test: the p-values of the test on the target alone are adjusted for all groups and
  behaviors, as in the test with a reference. If several groups share the largest `abs(t)` among the
  flagged ones, each of them counts as a combined name.
* Item 5: judge noise is independent across cells and identically distributed; labeling noise is
  analysed under the null that no model reacts to the cue; axes are blind for each choice.

## Open

* An exact-level statement (`P(p ≤ k/n) = k/n` without ties) is not formalized; only the
  inequality and the grid floor are.
* With three or more groups, the failure with one question and many samples is computed and not
  proved. The Lean proof needs many questions (`noisyGroup_rejects`). With two groups the test is
  valid when the same model sits on both sides (`Pipeline.null_of_sameModel`).
* A condition weaker than a shared reaction in law that still protects the test with three or more
  groups. Equal means are not enough.
* The current naming rule with two or more treated groups. The registered name has no bound there.
  The separation check bounds the chance of reporting an untreated group, under independent replies
  and independent readings.
* The counterexample `signed_rejects_twoSided_does_not` has three groups. We do not prove it for
  larger numbers of groups.
* Signs chosen after reading the data are outside the validity theorems of the signed variant. We
  have no counterexample for them.
