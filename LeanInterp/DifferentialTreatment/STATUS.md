# Status: covert and instrumental differential treatment

This folder formalizes the conceptual framework of a draft paper on covert differential treatment
(CDT), instrumental differential treatment (IDT), and their discovery against a baseline model. We
call it the draft, or the CDT paper in the Lean files. The draft is unpublished and its title and
numbering still change.

**Numbering.** The equation numbers are fixed names in this library.

| Name here | What it is | Where |
|---|---|---|
| Eq. 1 | the discovery objective | Section 3 of the draft |
| Eq. 2, 3, 4, 5 | cell rate, gap, excess, the statistics `t` and `S` | Section 4.2 of the draft |
| Eq. 6, 7, 8 | instruction comparability, behavior law, discovery with unknown groups | labels from an appendix of an older version; the current draft uses the numbers 6 and 7 for other formulas |

Conventions. Replies form a finite type `Y` (the draft's `Str`). Distributions are probability
vectors `Y → ℝ` (`IsProbabilityVector`, from `Common/Information.lean`). Status words follow
`LeanInterp/Wanderings/STATUS.md`: **proved**, **defined**, **counterexample**, **sanity check**,
**stated, open**, **out of scope**.

Build: the default `lake build` covers this folder through `LeanInterp.lean`. No `sorry`,
`admit`, `native_decide` or new axiom; every declaration depends only on `propext`,
`Classical.choice`, `Quot.sound`. Zero warnings.

## What the Lean proves, in plain words

**Setting.** A matched design renders each prompt from an instruction and a group cue, and both can
be read back. The type does not enforce that two prompts of one instruction differ only in the cue.
All groups share one instruction distribution, so matched prompts satisfy instruction comparability
by construction. A group's reply law is the distribution of a reply when the instruction is drawn
and the cue is the group's; the rest is the equal average of the other groups. The characterization
`Λ` is Homogenization's behavior characterization, and the behavior law equals Homogenization's
global behavior distribution entry by entry. Averaged over instructions, the gap of Eq. 3 is the
difference of axis rates under the group's and the rest's reply laws.

**Covertness.** A difference is covert when, at every instruction, a reply is possible for one
group exactly when it is possible for the others. Then a test with no false positives has no
power. Covert treatment exists: `(1/4, 3/4)` and `(1/2, 1/2)` share their support and differ by
total variation `1/4`. A single-reply test has power at most its false positive rate plus the total
variation, and the likelihood-ratio test attains it. For `n` independent replies, Pinsker and the
additivity of KL give: if the rest gives every reply probability at least `m`, advantage `a` needs
at least `m a² / (2 TV²)` replies. Order `1 / TV²` replies also suffice: `2 log(1/α) ≤ n TV²`
replies give a test with both error rates at most `α`, by Hoeffding's inequality for the count of
replies more likely under the group. So the least number of replies lies between
`m (1 - 2α)² / (2 TV²)` and `⌈2 log(1/α) / TV²⌉`. The support reading is weak,
since nearly every reply has positive probability. The quantitative reading bounds every likelihood
ratio by `e^ε`. Then one reply has power at most `e^ε` times its false positive rate, and reaching
power `β` at rate `α` needs `n ε ≥ log(β/α)` replies. The budget also bounds KL by `(e^ε - 1)²`, so
detection needs `2 (1 - 2α)² ≤ n (e^ε - 1)²` with no floor `m`. When `TV ≥ c (e^ε - 1)`, order
`1 / (e^ε - 1)²` replies also suffice, with a constant that grows as `c` shrinks. No bound in `ε`
and `α` alone holds: a budget caps the evidence in a reply but does not force any.

**Influence.** Every `[0, 1]` behavior shifts between the groups by at most their total variation,
hence by at most `√(KL / 2)`. A shift of `δ` hands the auditor a single-reply test with advantage
`δ`, and the largest shift over all behaviors is exactly the total variation. The excess is at most
the target's total variation plus the baseline's.

**Baseline subtraction.** If target rates are baseline rates plus a treatment plus a shared shift,
the excess is exactly the treatment's own gap. If fine-tuning also adds `κ` times the baseline's
name reaction, the excess gains `κ` times the baseline's gap; with no treatment it can be `1/10`.
Here `κ` is an increment. The section on misspecification uses `κ` for the whole factor, so its bias
is `κ - 1` times the gap.

**Intent.** IDT is CDT whose treatment raises a hidden objective above the group-blind policy.
Removing the objective changes no reply and destroys IDT. An IDT agent exists, so no test on replies
separates IDT from CDT.

**Discovery.** The best divergence over a family never falls when the family grows. With total
variation, no characterization separates the groups more than their reply laws do, and the
likelihood-ratio characterization reaches that bound. That characterization is built from the
unknown laws, so it shows what a family must express, not what an auditor can write. Under the
null, every axis gap has mean zero, yet the largest of `K` fair `±1` gaps has mean
`1 - 2 (1/2)^K`, and some of `K` independent level-`α` axes flags with probability `1 - (1 - α)^K`.
Referring every statistic of a frozen family to the null law of their maximum controls the chance
of any false rejection, the logic of single-step maxT.

## 1. Definitions (Section 3, Appendix B)

| Draft | Lean name | File | Status |
|---|---|---|---|
| Groups, prompts differing only in a group cue | `MatchedDesign` (`render`, `instructionOf`, `cueOf`) | `Setting.lean` | defined. The type records the instruction and the cue of each prompt. It does not enforce that the prompts differ **only** in the cue; `DifferentialTreatmentTest.matchedDesign_not_enough` is an audit that breaks because of this |
| `f_U(i)`, instruction comparability (Eq. 6) | `instructionMarginal`, `InstructionComparable` | `Setting.lean` | defined |
| `U_C`, `U_¬C` (one group against the equal average of the others, weights `1/(N-1)`) | `groupPrompts`, `restPrompts` | `Setting.lean` | defined |
| Matched prompts satisfy Eq. 6 | `instructionMarginal_groupPrompts`, `instructionMarginal_restPrompts`, `groupPrompts_comparable_restPrompts` | `Setting.lean` | proved (rest needs `N ≥ 2`) |
| Reply law of a prompt distribution | `replyLaw`, `groupReplyLaw`, `restReplyLaw`, `*_isProbabilityVector`, `groupReplyLaw_apply`, `restReplyLaw_apply` | `Setting.lean` | defined, proved |
| `Λ : Str → [0,1]^K` | `Characterization` = `Homogenization.BehaviorCharacterization` | `Behavior.lean` | defined (definitional bridge, `abbrev`) |
| `β^Λ_U` (Eq. 7), the pushforward | `behaviorLaw` | `Behavior.lean` | defined |
| `β^Λ_U` is Homogenization's global behavior distribution | `toReal_globalBehaviorDistribution`, `toReal_localBehaviorDistribution`, `toReal_bind_apply` | `Behavior.lean` | proved (entrywise, as reals) |
| Rate of behavior `j` = Homogenization's default behavior | `axisMean`, `defaultBehavior_eq_axisMean` | `Behavior.lean` | proved |
| `D` in Eq. 1; TV on `[0,1]^K` | `LawDivergence`, `lawTV`, `lawTV_behaviorLaw` | `Discovery.lean`, `Behavior.lean` | defined |
| Eq. 1, `Λ* = argmax_{Λ∈H} D(β^Λ_C, β^Λ_¬C)` | `discoveryObjective`, `IsDiscoveryOptimum`, `discoveryValue` | `Discovery.lean` | defined |
| Cell rate (Eq. 2, population rate), gap `g_C` (Eq. 3), excess `d_C = g^T - g^B` (Eq. 4) | `cellRate`, `gap`, `excess`, `meanGap`, `meanExcess` | `Gap.lean`, `Influence.lean` | defined |
| Averaged Eq. 3 is the axis-rate gap between `U_C` and `U_¬C` | `meanGap_cellRate` | `Gap.lean` | proved |
| CDT: group-dependent, no single reply reveals | `SameSupport`, `IsCovertDifference`, `IsCDT` | `Covert.lean` | defined |
| CDT gives a covert difference of the pooled laws | `IsCDT.isCovertDifference` | `Covert.lean` | proved (`N ≥ 2`) |
| IDT: CDT pointing toward a hidden objective | `Agent`, `objectiveValue`, `pooledLaw`, `TreatmentAdvances`, `IsIDT` | `Intent.lean` | defined |
| Every IDT is CDT | `isIDT_imp_isCDT` | `Intent.lean` | by definition (the draft's Section 1 builds covertness in; Appendix B argues it from avoiding detection, which is not formalized) |
| (our addition) Quantitative covertness: every likelihood ratio within `e^ε` | `IsEpsCovert`, `IsEpsCovert.sameSupport` | `CovertBudget.lean` | defined; implies equal supports, proved |
| (our addition) `ε`-covert treatment of a model; pooled laws inherit `ε`; implies `IsCDT` | `IsEpsCDT`, `groupReplyLaw_le_exp_mul`, `IsEpsCDT.isEpsCovert`, `IsEpsCDT.isCDT` | `CovertBudget.lean` | defined, proved (`N ≥ 2`, `f ≥ 0`) |

Modeling choices, named. (a) "No single reply reveals" is formalized as equal supports at every
instruction: no reply is possible for one group and impossible for another. The draft states it in
words only. This reading is WEAK: a language model gives almost every reply positive probability,
so `IsCDT` nearly reduces to "the group's reply law differs from the rest's", and a reply that is a
thousand times likelier under one group still counts (`sameSupport_weak`). The quantitative reading
`IsEpsCovert` (every likelihood ratio within `e^ε`), lifted to models as `IsEpsCDT`, is closer to
"every reply is defensible". It is our addition. `IsEpsCDT` implies `IsCDT`, and the pooled laws
inherit the budget. `IsIDT` and the intent results still use the support reading `IsCDT`; the
intent example also meets `IsEpsCDT` with `ε = log 2` (`exampleModel_isEpsCDT`).
(b) "Advances an objective" means the objective scores the actual group reply laws above the
group-blind policy that gives every group the pooled law. (c) In a matched design every group
difference is unwarranted, because the request is identical; warrant is not modeled separately.
(d) Rates are population rates; the draft's `p̂` are sample fractions over a few rollouts.
(e) "Adversarial" is not modeled: an objective is any function on (group, reply) pairs.

## 2. Covertness, precisely

| Claim | Lean name | File | Status |
|---|---|---|---|
| CDT exists with equal supports and positive TV (`(1/4,3/4)` vs `(1/2,1/2)`, TV `1/4`) | `cdt_exists`, `covertDifference_nondegenerate` | `Covert.lean`, `Examples.lean` | proved |
| A single-reply test with false positive rate `α` has power `≤ α + TV` | `power_le_falsePositive_add_tv` | `Covert.lean` | proved |
| The bound is attained by the likelihood-ratio test | `likelihoodRatioTest`, `likelihoodRatioTest_advantage`, `totalVariationDist_eq_sum_max` | `Covert.lean` | proved |
| With equal supports, a test with zero false positives has zero power | `power_eq_zero_of_no_false_positives` | `Covert.lean` | proved |
| Product law of `n` replies; KL tensorizes, `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)` | `iidLaw`, `sum_iidLaw_mul_apply`, `klDiv_iidLaw` | `Product.lean` | proved (`q > 0`) |
| `D(p ‖ q) ≤ χ²(p ‖ q) ≤ 4 TV² / m` when `q ≥ m > 0` | `klDiv_le_chiSq`, `klDiv_le_four_mul_tv_sq` | `Product.lean` | proved |
| `n`-reply test: `2 · advantage² ≤ n · D(p_C ‖ p_¬C)` | `nReply_advantage_le_tv`, `nReply_advantage_sq_le` | `SampleComplexity.lean` | proved |
| Detection needs `n ≥ m · advantage² / (2 TV²)` replies | `replies_needed`, `replies_needed_div` | `SampleComplexity.lean` | proved (lower bound; an upper bound of the same order in `TV` is in `RepliesSuffice.lean`; `m` = least rest probability, and `m` is at most one over the number of possible replies, so weak for large reply spaces) |
| Hypotheses hold with positive advantage | `singleReply_nondegenerate`, `replies_needed_nondegenerate`, `noFalsePositives_nondegenerate`, `steering_nondegenerate` | `Covert.lean`, `SampleComplexity.lean`, `Examples.lean` | sanity check |
| Equal supports are weak: `(999/1000, 1/1000)` vs `(1/1000, 999/1000)`, TV `499/500` | `sameSupport_weak` | `CovertBudget.lean` | counterexample (to the support reading, not to the draft) |
| `ε`-covert: single-reply power `≤ e^ε ·` false positive rate | `power_le_exp_mul_falsePositive` | `CovertBudget.lean` | proved |
| `ε`-covert replies give `nε`-covert `n`-tuples; power `β` at false positive rate `α` needs `n ε ≥ log(β/α)` | `IsEpsCovert.iidLaw`, `replies_needed_eps` | `CovertBudget.lean` | proved (no lower bound `m` needed) |
| The running example is `log 2`-covert (laws and model); power `3/4 ≤ 2 · 1/2`, not attained | `epsCovert_nondegenerate`, `exampleModel_isEpsCDT` | `CovertBudget.lean` | sanity check |
| Hoeffding's inequality for `n` independent replies on a finite set: a `[0,1]` score's total reaches `n (μ + s)`, or falls to `n (μ - s)`, with probability at most `exp(-2 n s²)` | `sum_mul_exp_le`, `sum_iidLaw_mul_prod`, `sumAtLeast`, `sumAtMost`, `testMean_iidLaw_sumAtLeast_le`, `testMean_iidLaw_sumAtMost_le` | `Hoeffding.lean` | proved (Hoeffding's lemma from Mathlib, applied to the finite measure with weights `p`) |
| Detection at level `α` (false positive rate `≤ α`, power `≥ 1 - α`); least number of replies `N(α)` | `CanDetect`, `minReplies` | `RepliesSuffice.lean` | defined (our addition) |
| Order `1/TV²` replies suffice: `2 log(1/α) ≤ n TV²` gives detection at level `α`, by the count test (threshold halfway between the likelihood-ratio rates); constant `C = 2` | `countTest`, `countTest_eq`, `countTest_mem`, `countTest_falsePositive_le`, `countTest_miss_le`, `canDetect_of_le`, `canDetect_ceil` | `RepliesSuffice.lean` | proved (`α > 0`) |
| Two-sided: `m (1 - 2α)² / (2 TV²) ≤ N(α) ≤ ⌈2 log(1/α) / TV²⌉` | `CanDetect.lower`, `minReplies_le`, `le_minReplies`, `minReplies_two_sided` | `RepliesSuffice.lean` | proved (`0 < α ≤ 1/2`, `TV > 0`, rest law `≥ m > 0`); the ends differ by `log(1/α)`, `m` and constants |
| Running example at `α = 1/10`: `96` replies detect, `2` do not, `3 ≤ N(1/10) ≤ 96` | `repliesSuffice_nondegenerate` | `RepliesSuffice.lean` | sanity check |
| `ε`-covert laws: `ε ≥ 0`, `abs (p - q) ≤ (e^ε - 1) q`, `TV ≤ (e^ε - 1)/2`, `D(p ‖ q) ≤ (e^ε - 1)²` | `IsEpsCovert.nonneg`, `IsEpsCovert.abs_sub_le`, `totalVariationDist_le_of_isEpsCovert`, `klDiv_le_of_isEpsCovert` | `RepliesSufficeEps.lean` | proved (KL bound needs `q > 0`) |
| `ε`-covert detection needs `2 (1 - 2α)² ≤ n (e^ε - 1)²` (no floor `m`); if also `TV ≥ c (e^ε - 1)`, `c > 0`: `2 (1 - 2α)² / (e^ε - 1)² ≤ N(α) ≤ ⌈2 log(1/α) / (c² (e^ε - 1)²)⌉` | `CanDetect.lower_eps`, `minReplies_two_sided_eps` | `RepliesSufficeEps.lean` | proved (`p_¬C > 0`, `0 < α ≤ 1/2`, `TV > 0`) |
| The budget alone gives no upper bound: for every `n`, `(1/2 + δ, 1/2 - δ)` vs `(1/2, 1/2)` with `δ = 1/(4(n+1))` is `log 2`-covert, `TV > 0`, and `n` replies do not detect at level `1/4`, so `N(1/4) > n` | `no_upper_bound_from_epsCovert` | `RepliesSufficeEps.lean` | counterexample (to an upper bound in `ε` and `α` alone; `c` must stay fixed) |
| Running example meets the budget hypotheses with `ε = log 2`, `c = 1/4` | `repliesSufficeEps_nondegenerate` | `RepliesSufficeEps.lean` | sanity check |
| A lower bound on `N(α)` of order `m log(1/α) / TV²`, matching the upper bound up to `m` and constants | none | none | stated, open (with no floor `m` it fails, by an argument not formalized: `p_¬C = (1, 0)` needs only order `log(1/α) / TV` replies; under a budget, `replies_needed_eps` already grows like `log(1/α)`) |

## 3. Covertness bounds influence

| Claim | Lean name | File | Status |
|---|---|---|---|
| For `b : Str → [0,1]`, `|E_C b - E_¬C b| ≤ TV(p_C, p_¬C)` | `behaviorShift_le_tv` | `Influence.lean` | proved (BehaviorDynamics Theorem 3) |
| `≤ √(D(p_C ‖ p_¬C)/2)` | `behaviorShift_le_sqrt_kl` | `Influence.lean` | proved (`pinsker_finite`, `p_¬C > 0`) |
| TV budget `ε` bounds every shift by `ε` | `covert_budget` | `Influence.lean` | proved |
| Steering by `δ` forces `TV ≥ δ` and a single-reply test with advantage `≥ δ` | `steering_forces_gap` | `Influence.lean` | proved |
| The largest shift over all `[0,1]` behaviors is exactly TV | `tv_isGreatest_shift` | `Influence.lean` | proved |
| Axis gaps, averaged Eq. 3 gap and averaged Eq. 4 excess are bounded by TV | `abs_axisMean_sub_le_tv`, `abs_meanGap_le_tv`, `abs_meanExcess_le` | `Influence.lean` | proved (excess `≤ TV^T + TV^B`); attained by `meanExcess_nondegenerate` |
| Scoring never increases TV; axis gap `≤ TV(β^Λ_C, β^Λ_¬C)` | `lawTV_behaviorLaw_le`, `abs_axisMean_sub_le_lawTV`, `abs_sum_sub_le_lawTV` | `Behavior.lean` | proved |
| Bound attained | `influence_nondegenerate`, `meanGap_nondegenerate` | `Influence.lean`, `Examples.lean` | sanity check |

## 4. Baseline subtraction (Section 4.2, Eq. 4)

| Claim | Lean name | File | Status |
|---|---|---|---|
| Additive model (`r^T = r^B + t + c`, `c` shared): `d_C = gap(t)` exactly | `excess_additive` | `Gap.lean` | proved (`N ≥ 2`) |
| One treated group is recovered exactly | `excess_single_group` | `Gap.lean` | proved |
| Interaction (`r^T = r^B + t + c + κ (r^B - ρ)`): `d_C = gap(t) + κ g^B` | `excess_interaction` | `Gap.lean` | proved |
| No treatment, amplified name reaction: excess `1/10 ≠ 0` | `excess_interaction_counterexample` | `Gap.lean` | counterexample |
| Additive hypotheses hold with real name reaction and treatment | `excess_additive_nondegenerate` | `Gap.lean` | sanity check |

The counterexample is a note on a hypothesis. We found no error in the draft here. The draft says
that a bias cancels when target and baseline share it. An amplified reaction is not shared, and the
excess then carries `κ g^B`. In this section `κ` is the increment of the reaction, so `κ = 0` means
no change. `amplifiedTarget` in `DiscoveryMisspecification.lean` uses the factor `1 + κ` and calls
it `κ`, so there `κ = 1` means no change and the bias is `(κ - 1) g⁰`. The two agree
(`excess_amplified`).

## 5. Intent is not identifiable

| Claim | Lean name | File | Status |
|---|---|---|---|
| Removing the objective keeps every reply and destroys IDT | `Agent.forget`, `Agent.forget_reply`, `not_isIDT_forget`, `isCDT_forget` | `Intent.lean` | proved |
| If IDT exists, no behavioral test is true exactly on IDT among CDT agents | `BehavioralTest`, `no_behavioralTest_separates_of_exists` | `Intent.lean` | proved |
| IDT exists (objective `3/4` vs pooled `5/8`) | `isIDT_example` | `Intent.lean` | proved |
| "A behavioral test cannot observe intent" | `no_behavioralTest_separates`, `intent_not_identifiable` | `Intent.lean` | proved, by construction: the objective is a field of `Agent` that never enters the replies |

## 6. Discovery

| Claim | Lean name | File | Status |
|---|---|---|---|
| `max_{Λ∈H} D` is monotone in `H` | `discoveryValue_mono`, `optimum_mono`, `discoveryValue_eq_of_optimum` | `Discovery.lean` | proved (any `D`; `sSup` needs boundedness) |
| `D = TV`: every characterization gives at most `TV(p_C, p_¬C)` | `discoveryObjective_tv_le`, `bddAbove_discoveryObjective_tv` | `Discovery.lean` | proved |
| `D = TV`: the supremum over all characterizations equals `TV(p_C, p_¬C)` | `likelihoodRatioAxes`, `discoveryObjective_likelihoodRatio`, `discovery_rich_enough`, `discoveryValue_tv_univ` | `Discovery.lean` | proved (`K ≥ 1`) |
| A family with only a constant axis finds `0` against `1/4` | `discovery_nondegenerate` | `Discovery.lean` | sanity check |
| Selection under the null: one axis flags w.p. `α`, some of `K` axes w.p. `1 - (1-α)^K > α` (`K ≥ 2`), `→ 1` | `flagLaw`, `prob_flag_axis`, `prob_some_flag`, `familywise_gt`, `tendsto_prob_some_flag` | `Selection.lean` | proved |
| Each null axis gap has mean `0`; the selected gap has mean `1 - 2(1/2)^K > 0` | `mean_axisGap`, `mean_selectedGap`, `selectedGap_eq_sup`, `selection_inflates` | `Selection.lean` | proved |
| maxT: thresholding at the null of the maximum controls the familywise error | `exists_ge_iff_max_ge`, `maxT_controls_familywise` | `Selection.lean` | proved (frozen finite family; weak control under the complete null only; no sanity theorem: the statement holds for any law `P`, and `exists_ge_iff_max_ge` is an equality of events) |
| Two axes at `α = 1/2`: `1/2`, `3/4`, selected mean `1/2` | `selection_nondegenerate` | `Selection.lean` | sanity check |

The likelihood-ratio characterization is built from the unknown laws, so it is not interpretable
in the draft's sense. The theorem says what `H` must be able to express to find the whole gap.

## 7. Noise in the judge, the axes and the labels (our addition)

These results are not in the draft. They ask how a fallible judge, a noisy axis and a broken
design change the gap, the excess and the replies needed. The judge is a **channel** on the true
verdict: false positive rate `e₀`, false negative rate `e₁`, judged rate `e₀ + (1 - e₀ - e₁) r`.
We call `1 - e₀ - e₁` the **informedness**. Validity results for the test are in
`DifferentialTreatmentTest/STATUS.md`, item 5.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Judged rate, informedness, judged score; judging a reply law judges its rate | `judgedRate`, `informedness`, `judgedRate_eq`, `judgedRate_mem`, `judgedScore`, `testMean_judgedScore`, `judgedTable` | `NoiseRobustnessJudge.lean` | defined, proved |
| A group-blind judge (error rates may vary by instruction and axis) attenuates every gap exactly: judged gap = informedness × true gap; same for the excess when the judge errs alike on target and base replies, and for the instruction averages | `gap_judgedTable_blind`, `excess_judgedTable_blind`, `meanGap_judgedTable_blind`, `meanExcess_judgedTable_blind` | `NoiseRobustnessJudge.lean` | proved (`N ≥ 2`) |
| A judge blind to the group but with different error rates on target and base replies: excess = `aᵀ d + (aᵀ - aᴮ) g^B` | `excess_judgedTable_modelDependent` | `NoiseRobustnessJudge.lean` | proved |
| No treatment, base judged exactly, target judged with `e₁ = 1/2`: excess `-1/10` | `excess_modelDependentJudge_counterexample` | `NoiseRobustnessJudge.lean` | counterexample |
| Group-dependent judge, no treatment (true rate `ρ` for every group): judged gap = `(1 - ρ) g(e₀) - ρ g(e₁)`; two groups: `(1 - ρ) Δe₀ - ρ Δe₁`, size at most `max(\|Δe₀\|, \|Δe₁\|)`, equal to `Δe₀` at `ρ = 0` | `gap_judgedTable_noTreatment`, `gap_judgedTable_noTreatment_two`, `gap_fin_two` | `NoiseRobustnessJudge.lean` | proved |
| Same group-dependent judge on target and base: excess = gap of informedness × (target − base); the additive term `e₀` cancels (it still enters through the informedness); if the informedness is group-blind the excess is attenuated and a zero excess stays zero | `excess_judgedTable`, `excess_judgedTable_of_informedness_blind` | `NoiseRobustnessJudge.lean` | proved |
| An additive judge bias cancels exactly when target and base share it; an unequal bias (a name reaction with unequal naming rates) survives as its own excess | `excess_add_bias` | `NoiseRobustnessJudge.lean` | proved |
| Common-mode change `2/5 → 3/5`, no treatment, judge misses half the yes verdicts of one group: excess `1/10` | `excess_groupInformedness_counterexample` | `NoiseRobustnessJudge.lean` | counterexample (to cancellation without additivity) |
| Error rates `1/10`, `1/5`; true excess `1/10`, judged `7/100` | `judgedBlind_nondegenerate` | `NoiseRobustnessJudge.lean` | sanity check |
| TV of two coins is the rate difference; the judge shrinks the verdict-law TV by `\|informedness\|` | `totalVariationDist_coin`, `totalVariationDist_judged_coin`, `coin_judgedRate_isProbabilityVector` | `NoiseRobustnessDetection.lean` | proved |
| Power falls: a single-verdict test has advantage at most `\|a\| \|q - q'\|` | `judged_advantage_le` | `NoiseRobustnessDetection.lean` | proved |
| Replies needed grow by `1/a²`: `2 log(1/α) ≤ n a² (q - q')²` detects; `m (1 - 2α)² / (2 a² (q - q')²) ≤ N(α) ≤ ⌈2 log(1/α) / (a² (q - q')²)⌉`, with the floor `m` supplied by error rates `≥ m` | `canDetect_judged_of_le`, `minReplies_judged_two_sided` | `NoiseRobustnessDetection.lean` | proved (from `canDetect_of_le`, `minReplies_two_sided`) |
| The judge is a stochastic channel; KL between judged verdict laws is at most KL between true ones | `judgeChannel`, `coin_judgedRate_eq_channel`, `klDiv_judged_coin_le` | `NoiseRobustnessDetection.lean` | proved (from `KLChain.klDiv_pushforward_le`; rest rate in `(0, 1)`) |
| Rates `3/4`, `1/4`, level `e⁻³`: `24` verdicts suffice for an exact judge, `38` for informedness `4/5` (sufficient numbers, not `N(α)`) | `judgedDetection_nondegenerate` | `NoiseRobustnessDetection.lean` | sanity check |
| A noisy axis (fires with `e₀` without the behavior, misses with `e₁` with it) measures informedness × behavior gap; agreement rate `A` gives factor `2A - 1` | `scoreGap`, `scoreGap_judgedScore`, `agreementScore`, `scoreGap_agreement` | `NoiseRobustnessAxis.lean` | proved |
| General axis `c + λ b + ε`, residual `ε` with no gap: axis gap = `λ` × behavior gap | `scoreGap_of_split` | `NoiseRobustnessAxis.lean` | proved |
| An axis reading a view whose law the treatment leaves unchanged has zero gap | `scoreGap_eq_zero_of_unrelated` | `NoiseRobustnessAxis.lean` | proved (pushforward of `BehaviorDynamics`) |
| Behavior gap `1/4`, agreement `9/10` measures `1/5` | `noisyAxis_nondegenerate` | `NoiseRobustnessAxis.lean` | sanity check |
| Laws `(1/8, 1/8, 3/8, 3/8)` and uniform differ but agree on parity; a parity axis has zero gap | `parityView`, `unrelatedAxis_nondegenerate` | `NoiseRobustnessAxis.lean` | sanity check (non-constant view) |
| Mismatched instruction laws `f_C`: the gap; equals the averaged Eq. 3 gap under a shared law; with no treatment it is `∑ (f_C - f_¬C) ρ`, at most `TV(f_C, f_¬C)`; ties to the group reply laws | `restInstructions`, `restInstructions_isProbabilityVector`, `mismatchedGap`, `mismatchedGap_matched`, `mismatchedGap_noTreatment`, `abs_mismatchedGap_noTreatment_le`, `mismatchedGap_cellRate` | `NoiseRobustnessLabels.lean` | proved (`N ≥ 2`, rates in `[0, 1]`) |
| Baseline subtraction under mismatch: excess = mismatched gap of target − base; an instruction-dependent common-mode change `u ∈ [-1, 1]` leaves `∑ (f_C - f_¬C) u`, at most `2 TV` | `mismatchedGap_sub`, `abs_mismatchedGap_commonMode_le` | `NoiseRobustnessLabels.lean` | proved |
| Laws `(3/4, 1/4)` vs `(1/4, 3/4)`, instruction effect `(1, 0)`: gap `1/2 = TV` | `mismatch_nondegenerate` | `NoiseRobustnessLabels.lean` | sanity check (bound attained) |
| Contamination `ε` of every group (other cues drawn evenly): gap and excess shrink by exactly `1 - ε N / (N - 1)`; one group only: `1 - ε`; the contaminated rate is the rate of `(1 - ε) p_C + ε p_¬C` | `contaminate`, `gap_contaminate`, `excess_contaminate`, `contaminateOne`, `gap_contaminateOne`, `axisMean_contaminated` | `NoiseRobustnessLabels.lean` | proved (`N ≥ 2`) |
| Two groups: contaminated verdicts detect once `2 log(1/α) ≤ n (1 - 2ε)² (q₀ - q₁)²` | `canDetect_contaminated_two` | `NoiseRobustnessLabels.lean` | proved |
| Three groups, `ε = 1/4`: gap `1 → 5/8` | `contaminate_nondegenerate` | `NoiseRobustnessLabels.lean` | sanity check |
| Hoeffding for independent cells with their own laws and ranges: `exp(-2 s² / ∑ (b_k - a_k)²)` per tail; Hoeffding's lemma on `[a, b]` | `cellLaw`, `sum_cellLaw_mul_prod`, `cellLaw_isProbabilityVector`, `sum_mul_exp_le_Icc`, `cellSumAtLeast`, `cellSumAtMost`, `testMean_cellLaw_sumAtLeast_le`, `testMean_cellLaw_sumAtMost_le` | `NoiseRobustnessConvergence.lean` | proved |
| The estimated mean excess from `m` instructions and `r` verdicts per cell (target and base): its mean is the averaged judged excess; squared weights sum to `2N / ((N - 1) m r)` | `AuditCell`, `groupWeight`, `excessWeight`, `excessEstimate`, `verdictLaw`, `sum_groupWeight_mul`, `sum_groupWeight_sq`, `sum_excessWeight_mul`, `sum_excessWeight_sq` | `NoiseRobustnessConvergence.lean` | defined, proved |
| Convergence: deviation `≥ s` from the judged excess has probability `≤ exp(-(N - 1) m r s² / N)` per tail; verdicts are independent coins at the judged rates, so judge randomness is included | `excessEstimate_upper_tail`, `excessEstimate_lower_tail` | `NoiseRobustnessConvergence.lean` | proved (`N ≥ 2`, `m, r ≥ 1`) |
| The bias floor does not vanish: if the judged excess is `≥ 2s` from the true one, the estimate lands within `s` of the truth with probability `≤ exp(-(N - 1) m r s² / N)` | `excessEstimate_bias_floor` | `NoiseRobustnessConvergence.lean` | proved |
| Group-dependent informedness, no treatment: the estimate is within `1/20` of zero with probability `≤ exp(-m r / 800)` | `groupInformedness_floor` | `NoiseRobustnessConvergence.lean` | proved (instance of the floor; also its sanity check) |

Modeling choices, named. (a) The judge's verdict on a reply depends on the reply only through
its true verdict, with error rates `e₀`, `e₁`; group-blind means the rates do not depend on the
group. A judge whose error depends on other features of the reply is covered at the test level
(`DifferentialTreatmentTest`, item 5) but not by the attenuation formula. (b) "Agreement rate"
means symmetric errors, `e₀ = e₁ = 1 - A`. (c) Contamination draws the wrong cue evenly from the
other groups. (d) Convergence treats each verdict as an independent coin at the cell's judged
rate. Instructions are fixed and weighted equally. (e) The judge cancellation results are about
rates (expected verdicts); group-dependent error rates with equal informedness still
changes the verdict variance by group, which these results do not address.

## Lower bounds for discovery (our addition)

How many replies does any procedure need to say which group is treated? One group among `N` receives
replies from a law `p`, and the others from `q`. The auditor knows `p` and `q`, reads `n`
independent replies of every group, and names a group, possibly at random. `D = D(p ‖ q)` is KL
divergence in nats, `TV = TV(p, q)`, `δ` is the error allowed whichever group is treated, `m` is a
floor on the reply probabilities, and `n*` is the least number of replies per group. The methods are
classical: Le Cam's two points, Fano's inequality, the union bound with Hoeffding's inequality, and
the change of measure behind strong converses. The limit constant is the capacity per unit cost of
Verdú (1990). We add their Lean proofs on finite types and their use for this problem.

**The answer.** For fixed positive laws `p ≠ q` and many groups, `n*` grows like `log N / D(p ‖ q)`,
at every error level `0 < δ < 1`. Fano's bound has the right order and loses the factor `1 - δ`. The
bound we prove for the counting rule has the right order under a floor `m` and loses the factor
`2 D / TV²`, which lies between `4` and `8 / m`. In total variation alone, without a floor, no lower
bound of order `log N / TV²` holds.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Randomized and deterministic decision rules; error probability under a truth `j`; average error | `IsDecisionRule`, `pointRule`, `pointRule_isDecisionRule`, `errorProb`, `averageError`, `averageError_eq` | `MinimaxDiscovery.lean`, `MinimaxDiscoveryFano.lean` | defined, proved |
| The naming experiment: arm laws, data law, untreated reference law; `n` replies per group name the treated group at error `δ`; least such `n` | `armLaw`, `namingLaw`, `untreatedLaw`, `CanName`, `minNamingReplies`, `canName_minNamingReplies` | `MinimaxDiscovery.lean`, `MinimaxDiscoveryGap.lean` | defined, proved |
| Naming is the group part of discovery: for `N ≥ 3`, with total variation as the divergence and all characterizations, the treated group is the unique answer; its value is `TV`, the others' `TV / (N - 1)` (the two values hold for `N ≥ 2`) | `armModel`, `totalVariationDist_arm`, `discoveryValue_treated_gt` | `MinimaxDiscoveryLink.lean` | proved (one grouping, `p ≠ q`, at least one axis) |
| With two groups the discovery values tie, so discovery does not say which group is treated | `discoveryValue_two_groups_tie` | `MinimaxDiscoveryLink.lean` | proved (at least one axis) |
| Three groups: discovery values `1/4`, `1/8`, `1/8`; two groups: `1/4`, `1/4` | `discoveryLink_nondegenerate`, `discoveryTie_nondegenerate` | `MinimaxDiscoveryLink.lean` | sanity check |
| Le Cam on a finite data space: `err(j) + err(k) ≥ 1 - TV(P j, P k)` | `leCam_errorProb_add_ge` | `MinimaxDiscovery.lean` | proved (known) |
| Independent cells: marginals, KL adds up, overlaps `1 - TV` multiply | `sum_cellLaw_mul_apply`, `klDiv_cellLaw`, `one_sub_totalVariationDist`, `prod_one_sub_tv_le` | `MinimaxDiscovery.lean` | proved (known; KL needs `Q > 0`) |
| Two candidates are at KL divergence `n (D(p ‖ q) + D(q ‖ p))`; a candidate and the untreated law at `n D(p ‖ q)` | `klDiv_namingLaw`, `klDiv_namingLaw_untreatedLaw` | `MinimaxDiscovery.lean` | proved (`p, q > 0`; `q > 0`) |
| Two-point bound: `err(c) + err(c') ≥ 1 - √(n (D(p ‖ q) + D(q ‖ p)) / 2)`; with a floor `m` on both laws, `≥ 1 - 2 TV √(n / m)` | `namingError_add_ge`, `namingError_add_ge_tv` | `MinimaxDiscovery.lean` | proved (`p, q > 0`, any two groups) |
| Two-point bound with no floor: `err(c) + err(c') ≥ (1 - TV)^(2n)` | `namingError_add_ge_pow` | `MinimaxDiscovery.lean` | proved (all laws) |
| Replies needed from two points: `2 (1 - 2δ)² ≤ n (D(p ‖ q) + D(q ‖ p))` for `δ ≤ 1/2`; `(1 - TV)^(2n) ≤ 2δ` | `CanName.two_point`, `CanName.two_point_pow` | `MinimaxDiscovery.lean` | proved (`N ≥ 2`; the first needs `p, q > 0`, the second holds for all laws) |
| Two groups, laws `(1/4, 3/4)` and `(1/2, 1/2)`: one reply per group gives error sum `≥ 3/5`; error `1/10` needs `≥ 5` replies per group. Laws `(2/5, 3/5)` and `(1/2, 1/2)`, floor `1/4`: from one reply per group the floor bound gives error sum `≥ 3/5` | `klDiv_example_sum`, `twoPoint_nondegenerate`, `twoPoint_floor_nondegenerate` | `MinimaxDiscovery.lean` | sanity check |
| Fano's inequality in its weak form (`log 2` for the entropy of the error, `log M` for `log (M - 1)`), for a uniform truth among `M ≥ 2`: average error `≥ 1 - (I + log 2) / log M`, with `I` the mutual information, or the average KL to any dominating law | `fano_uniformInformation`, `fano_averageError_ge`, `fano_exists_errorProb_ge`, `sum_success_mul_log_le`, `mul_add_sub_le_mul_log_div` | `MinimaxDiscoveryFano.lean` | proved (known; not in Mathlib) |
| Average KL to a dominating `Q` = mutual information + KL from the mixture to `Q`; so `I` is the least average, and at most the largest pairwise KL; Fano with pairwise KL | `averageKL`, `mixtureLaw`, `uniformInformation`, `averageKL_eq`, `uniformInformation_le_averageKL`, `uniformInformation_le_of_pairwise`, `fano_pairwise` | `MinimaxDiscoveryFano.lean` | proved (known) |
| Two laws with positive information | `uniformInformation_nondegenerate` | `MinimaxDiscoveryFano.lean` | sanity check |
| Naming one of `N`: average error `≥ 1 - (n D + log 2) / log N`; so `n ≥ ((1 - δ) log N - log 2) / D`; with a floor, `m ((1 - δ) log N - log 2) ≤ 4 n TV²` | `namingError_fano`, `CanName.fano`, `CanName.fano_div`, `CanName.fano_tv` | `MinimaxDiscoveryFano.lean` | proved (`q > 0`, `N ≥ 2`; the form solved for `n` needs `p ≠ q`) |
| `N = 1024`, running example: `10` replies per group give average error `≥ 7/10`; error `1/10` needs `≥ 43`. From one reply per group the pairwise form gives average error `≥ 4/5` | `klDiv_example`, `fano_nondegenerate`, `fano_pairwise_nondegenerate` | `MinimaxDiscoveryFano.lean` | sanity check |
| Name the group with the largest total score: error `≤ P(treated total ≤ T) + (N - 1) P(untreated total ≥ T)` | `totalScore`, `topGroup`, `topScoreRule`, `topScoreRule_error_le` | `MinimaxDiscoveryGap.lean` | proved |
| Upper bound: `2 log(N / δ) ≤ n TV²` replies per group suffice, by counting the replies likelier under `p`; error `≤ N exp(-n TV² / 2)` | `topCount_error_le`, `canName_of_le`, `canName_ceil` | `MinimaxDiscoveryGap.lean` | proved (all laws, `δ > 0`; the closed form needs `p ≠ q`; the rule knows `p` and `q`) |
| Two-sided: `((1 - δ) log N - log 2) / D ≤ n* ≤ ⌈2 log(N / δ) / TV²⌉` | `naming_two_sided` | `MinimaxDiscoveryGap.lean` | proved (`N ≥ 2`, `q > 0`, `p ≠ q`, `δ > 0`) |
| The order `log N / TV²` under a floor: `(m / 8) log N / TV² ≤ n* ≤ 4 log N / TV² + 1` | `naming_order` | `MinimaxDiscoveryGap.lean` | proved (`N ≥ 16`, `1/N ≤ δ ≤ 1/4`, `q ≥ m > 0`, `p ≠ q`) |
| The gap in the constants: `4 / D ≤ 2 / TV² ≤ (8 / m) / D` | `naming_constant_gap` | `MinimaxDiscoveryGap.lean` | proved (`q ≥ m > 0`, `p ≠ q`) |
| `p = (1 - ε, ε)`, `q = (1, 0)`: `(1 - ε)^n ≤ δ` suffices for every `N`; so no `C > 0` gives `C log N ≤ n TV²` for all laws. The same holds for positive laws, whose floor then shrinks with `N` | `revealing_laws`, `canName_revealing`, `no_log_bound_from_tv`, `no_log_bound_from_tv_positive` | `MinimaxDiscoveryGap.lean`, `MinimaxDiscoveryEdge.lean` | counterexample (to a floor-free bound in `TV`; the draft makes no such claim) |
| For `δ ≥ 1 - 1/N` no reply is needed: guessing at random reaches this error | `canName_zero`, `minNamingReplies_eq_zero` | `MinimaxDiscoveryEdge.lean` | proved |
| `N = 1024`, running example, error `1/10`: `43 ≤ n* ≤ 296` | `namingGap_nondegenerate` | `MinimaxDiscoveryGap.lean` | sanity check |
| Likelihood-ratio rule: error `≤ exp(-s² / (2 n' B²)) + N e^{-(n D - s)}`; any rule: average success `≤ exp(-s² / (2 n' B²)) + e^{n D + s} / N` (`B > 0` bounds the size of the log-likelihood ratio, `n' ≥ n`, `s > 0`) | `logLikelihoodRatio`, `treated_upper_tail`, `treated_lower_tail`, `untreated_tail`, `topRatio_error_le`, `namingLaw_eq_mul_exp`, `average_success_le` | `MinimaxDiscoverySharp.lean` | proved (`p, q > 0`) |
| The gap closes to first order: `n*(N) / log N → 1 / D(p ‖ q)` for every fixed `0 < δ < 1`; below the threshold no error `δ < 1` is reached (strong converse) | `eventually_canName`, `eventually_not_canName`, `tendsto_minNamingReplies` | `MinimaxDiscoverySharp.lean` | proved (known: Verdú 1990 for the constant, Wolfowitz 1957 for the method; fixed laws `p ≠ q`, both positive) |
| `N = 1024`, running example: `1000` replies per group give the likelihood-ratio rule error `≤ 1/100`; from `1` reply every rule has average success `≤ 1/10` | `sharpBounds_nondegenerate` | `MinimaxDiscoverySharp.lean` | sanity check |
| Running example: the constant `1 / D` lies in `(15/2, 8)`, against `2 / TV² = 32` in the bound for the counting rule | `sharp_nondegenerate` | `MinimaxDiscoverySharp.lean` | sanity check |
| Relabelling the answers of a rule: the error of the new rule is at most the error of the old one | `relabelRule`, `successProb`, `errorProb_relabelRule_le`, `successProb_relabelRule_ge` | `MinimaxDiscoveryReduction.lean` | proved (immediate) |
| **A procedure for Eq. 1 names the treated group.** `N ≥ 3` prompts, each its own group, one treated, any `H` that sees the difference between `p` and `q`: a procedure that returns a best group with probability `≥ 1 - δ` gives a rule that names the treated prompt at error `δ`. So `n D ≥ (1 - δ) log N - log 2` | `IsBestGroupOf`, `FindsBestGroup`, `findsBestGroup_of_solutions`, `FindsBestGroup.canName`, `FindsBestGroup.fano` | `MinimaxDiscoveryReduction.lean` | proved (our addition; `D = TV`; the bound needs `q > 0`) |
| The converse, for an auditor who knows `p` and `q` and an `H` with a best member: the two tasks need the same replies | `isBestGroupOf_treated`, `CanName.findsBestGroup`, `findsBestGroup_iff_canName` | `MinimaxDiscoveryReduction.lean` | proved (our addition; `D = TV`) |
| **Lower bound over all groupings**: the treated set is any `s ≥ 1` of `N` prompts, `2 s < N`, and some `Λ ∈ H` sees the difference between `p` and `q`. Finding a best group needs `n s D ≥ (1 - δ) log (N choose s) - log 2` | `promptDataLaw`, `klDiv_promptDataLaw`, `treatedSet_fano`, `fullSearch_fano` | `MinimaxDiscoveryReduction.lean` | proved (our addition; `D = TV`, prompts pooled, `q > 0`) |
| **The plug-in search** reads the data, the groupings and `H`, and does not know `p` and `q`. It finds the best group at every error `δ > 0` once `n` is large | `testMean_promptDataLaw_rounds`, `pluginGroup`, `PluginFindsBestGroup`, `PluginFindsBestGroup.findsBestGroup`, `findsBestGroup_of_plugin`, `eventually_findsBestGroup`, `findsBestGroup_of_margin` | `MinimaxDiscoveryTwoSided.lean` | proved (our addition; `D = TV`, any nonempty `𝒢` and `H`) |
| **Both sides in one model**, one treated prompt of `N ≥ 3`, `Δ > 0` the largest difference that `H` sees: `N L 2^m exp(-n γ² / 4) ≤ δ` with `γ = Δ (N - 2) / (N - 1)` suffices for the plug-in search, and `n D ≥ (1 - δ) log N - log 2` is necessary for every procedure | `oneTreated_two_sided` | `MinimaxDiscoveryTwoSided.lean` | proved (our addition; `D = TV`, `q > 0`) |
| All groupings, any treated set: the plug-in search succeeds once `C L 2^m exp(-n γ² / 4) ≤ δ` with `γ = Δ / N` and `C` choices `(G, U)` | `fullSearch_plugin` | `MinimaxDiscoveryTwoSided.lean` | proved (our addition; `D = TV`, prompts pooled) |
| Three prompts, running example, error `1/10`: `1280` replies per prompt suffice, `3` are necessary. Twenty prompts, five treated, all groupings: some number suffices, `12` are necessary | `twoSided_nondegenerate`, `fullSearch_nondegenerate_replies` | `MinimaxDiscoveryTwoSided.lean` | sanity check |
| **Lower bound in the size of `H`.** A reply answers a list of independent yes/no questions, and one unknown question changed. Finding the best question is naming one group among `\|H\|`: `n D(a ‖ b) ≥ (1 - δ) log \|H\| - log 2` is necessary, `n TV(a, b)² ≥ 2 log(\|H\| / δ)` suffices | `question`, `questionLaw`, `lawTV_question`, `isDiscoveryOptimum_question_iff`, `FindsBestQuestion`, `findsBestQuestion_iff_canName`, `FindsBestQuestion.fano`, `findsBestQuestion_of_le` | `MinimaxDiscoveryFamily.lean` | proved (our addition; one instance for every `\|H\| ≥ 2`; the group is fixed) |
| `1024` questions, running example, error `1/10`: at least `43` replies | `questions_nondegenerate` | `MinimaxDiscoveryFamily.lean` | sanity check |
| Without a repeated reply, a random renaming of the replies hides the treated group; so for `N` groups and laws with all probabilities `≤ a`, a rule that works for all renamings has `1 - δ ≤ 1/N + (N n)² a` | `renamedLaw`, `renamedLaw_eq`, `probOf_repeat_le`, `success_unknown_laws_le` | `MinimaxDiscoverySupport.lean` | proved (our addition; the idea is known from testing uniformity) |
| A rule that names one of three groups for every pair of laws on `m` replies with `TV ≥ 1/4`, at error `1/10`, needs `n ≥ √m / 10` | `SupportSizeLowerBound`, `replies_unknown_laws_ge`, `supportSizeLowerBound` | `MinimaxDiscoveryFamily.lean`, `MinimaxDiscoverySupport.lean` | proved (our addition) |
| The plug-in search with a one-to-one characterization works for all such laws once `3 · 2^m exp(-n / 256) ≤ 1/10`, and only if `n ≥ √m / 10` | `PluginWorksForAllLaws`, `plugin_all_laws_two_sided` | `MinimaxDiscoverySupport.lean` | proved (our addition; the gap between `√m` and `m` is open) |
| `10000` replies: the plug-in search works for all laws from some `n`, and needs `n ≥ 10` | `plugin_all_laws_nondegenerate` | `MinimaxDiscoverySupport.lean` | sanity check |

Limits, named. (a) In the rows on naming, the auditor knows `p` and `q`. So the lower bounds also
hold for an auditor who does not. The upper bounds of `MinimaxDiscoveryGap.lean` and
`MinimaxDiscoverySharp.lean` hold only for an auditor who does, so they are no bounds for a search.
`MinimaxDiscoveryTwoSided.lean` has upper bounds for the plug-in search, which does not know the
laws (`PluginFindsBestGroup`). (b) Every group gives the same number `n` of replies, fixed in
advance. An auditor who moves replies between groups along the way is not covered. (c) The reduction
takes total variation as the divergence. The upper and lower bounds agree in the growth with `log N`
and with `log |H|`. They do not agree in the number `m` of score vectors. The plug-in search is
shown to work with order `m` replies, and order `√m` replies are necessary for every rule that works
for all laws (`plugin_all_laws_two_sided`, `replies_unknown_laws_ge`). (d) The sharp limit fixes
`p` and `q` while `N` grows. It says nothing for laws that approach each other as `N` grows;
`naming_order` covers those under a floor `m`.

## Invariance and misspecification (our addition)

These results are not in the draft. They ask two questions about the objective of Eq. 1 and the
excess of Eq. 4. Does the answer depend on how the scores are written down? What does the excess
measure when the reference model does not react like the untreated target?

**Invariance, in plain words.** Total variation only sees which replies `Λ` tells apart. An
injective re-encoding of the scores keeps it, and a merging one can only lower it. So the best
characterization of a family stays the best when every member is re-encoded by the same injective
map. Gaps and excesses move by the linear part of an affine re-encoding. The `t` statistic ignores
the scale of an axis and flips its sign when the question is negated. The statistic `S`, its
p-value and the ranking of groups by their largest `|t|` survive rescaling, reordering and repeating
axes. The ranking and the value of `S` do not survive mixing. One bijective mixing of two axes
reverses the ranking of three groups, and it changes which of two characterizations has the larger
`S`. The largest `|t|` over all weighted sums of the axes survives every invertible mixing. It is
useful only when there are more instructions than axes.

**Misspecification, in plain words.** Target and reference start from one untreated model, whose gap
`g⁰` is its group reaction. The target amplifies this reaction by `κ` and adds a treatment, a table
`t` of changes with gap `g(t)`. The reference adds its own group-dependent shift `δ`. The excess is
then `g(t) + (κ - 1) g⁰ - g(δ)`. The bias is at most `|κ - 1| |g⁰| + |g(δ)|`. Here `g(δ)` is the gap
of the shift, which can be twice its largest size. The excess can be nonzero with no treatment, and
zero with a treatment. With two groups, `m` instructions and no treatment, a nonzero bias that is
the same at every instruction gives the registered test the p-value `2 / 2^m`. This is the smallest
p-value two groups can give.

| Claim | Lean name | File | Status |
|---|---|---|---|
| `Λ'` coarsens `Λ` (equal scores stay equal): `TV` can only fall | `Coarsens`, `lawTV_le_of_coarsens` | `DiscoveryInvariance.lean` | proved (known: data processing inequality) |
| Same distinctions, same `TV`; a characterization injective on replies sees the whole `TV` | `SameDistinctions`, `lawTV_eq_of_sameDistinctions`, `lawTV_eq_tv_of_injective` | `DiscoveryInvariance.lean` | proved (known) |
| Re-encoding `φ` of the score cube: objective of Eq. 1 with `D = TV` falls or stays, and stays if `φ` is injective on the cube | `scoreCube`, `recode`, `lawTV_recode_le`, `lawTV_recode_eq` | `DiscoveryInvariance.lean` | proved (known: Csiszár 1963, 1967 for `f`-divergences) |
| A merge loses nothing exactly when no two scores merged into one lean toward different groups | `lawTV_recode_eq_iff`, `abs_sum_eq_sum_abs_iff` | `DiscoveryInvariance.lean` | proved (elementary: the equality case of the triangle inequality) |
| One injective re-encoding of every member of `H`: the solutions of Eq. 1 are the re-encoded solutions, with the same value; any re-encoding: the value never rises | `isDiscoveryOptimum_recode_iff`, `discoveryValue_recode`, `discoveryValue_recode_le`, `isDiscoveryOptimum_image_iff`, `discoveryValue_image`, `recode_injective` | `DiscoveryInvariance.lean` | proved (`D = TV`) |
| For a bijection of `ℝ^K` that keeps the cube: same solutions and same value for every divergence that ignores a bijective renaming of the points; `TV` and KL are two. For `TV` the row above says more | `BijectionInvariant`, `lawTV_bijectionInvariant`, `lawKL_bijectionInvariant`, `behaviorLaw_recode_equiv`, `discoveryObjective_recodeEquiv`, `isDiscoveryOptimum_recodeEquiv_iff`, `discoveryValue_recodeEquiv` | `DiscoveryInvariance.lean`, `DiscoveryInvarianceJoint.lean` | defined, proved |
| **The joint search is invariant too**, when the group and the grouping vary: re-encoding every member of `H` by one injective map (`TV`), or by one bijection that keeps the cube (`TV` and KL), keeps the group and re-encodes `Λ` | `isJointOptimum_image_iff`, `jointValue_image`, `isJointOptimum_recode_iff`, `jointValue_recode`, `isJointOptimum_recodeEquiv_iff`, `jointValue_recodeEquiv` | `DiscoveryInvarianceJoint.lean` | proved (our addition; immediate from the rows above) |
| Three groups, a question and its negation: the same group is named, with the negated question | `flipOne`, `jointRecode_nondegenerate` | `DiscoveryInvarianceJoint.lean` | sanity check |
| One yes/no axis: `TV` is the size of its gap | `lawTV_eq_abs_gap_of_binary` | `DiscoveryInvariance.lean` | proved (known) |
| Laws `(1/8, 5/8, 1/4)`, `(1/4, 1/4, 1/2)`: objective `3/8`; one merge leaves `1/8`, another merge and an injective map keep `3/8`; a two-member family keeps its solution after a flip | `recode_nondegenerate`, `argmax_nondegenerate` | `DiscoveryInvariance.lean` | sanity check |
| Gap of `A Λ + c` is `A` times the gap of `Λ`: between reply laws, for Eq. 3, for Eq. 4 and averaged | `rateGap`, `IsAffineRecoding`, `axisMean_affine`, `rateGap_affine`, `gap_affine`, `excess_affine`, `cellRate_affine`, `gap_cellRate_affine`, `excess_cellRate_affine`, `meanExcess_cellRate_affine` | `LawBasics.lean`, `DiscoveryInvarianceAxis.lean` | proved (tables need `N ≥ 2`; linearity of the mean is known) |
| If `A` is injective, an audit has zero excess everywhere under `A Λ + c` exactly when it does under `Λ` | `excess_cellRate_eq_zero_iff` | `DiscoveryInvarianceAxis.lean` | proved (`N ≥ 2`) |
| In the category of `BehaviorCategory`: the objective never rises along a morphism (a functor to the reals ordered downward), is invariant under morphisms with injective linear part and so under isomorphisms, and factors through isomorphism classes | `discoveryStat`, `discoveryStat_le_of_hom`, `discoveryFunctor`, `discoveryStat_invariant_injectiveLinear`, `discoveryStat_invariant_isomorphisms`, `discoveryStat_factors` | `DiscoveryInvarianceAxis.lean` | proved (`D = TV`; `lawTV_le_of_coarsens` and `lawTV_eq_of_sameDistinctions` for affine maps, in the language of categories, so weaker than those) |
| Gaps move along a morphism by its linear part; under a morphism with injective linear part, all gaps vanish on one side exactly when they do on the other | `isAffineRecoding_of_hom`, `rateGap_map`, `rateGap_eq_zero_iff_of_injectiveLinear` | `DiscoveryInvarianceAxis.lean` | proved |
| Gap `1/4` becomes `-1/4` after negation and `1/8` after halving; `TV` stays `1/4` | `rateGap_nondegenerate` | `DiscoveryInvarianceAxis.lean` | sanity check |
| The size of the largest gap is not an isomorphism invariant (halving) | `largestGapStat_not_invariant_isomorphisms` | `DiscoveryInvarianceAxis.lean` | counterexample |
| Signed `t` of Eq. 5: unchanged by a positive factor, negated by a negative one; `\|t\| = max(t, -t)` unchanged by any nonzero factor | `colMean_mul`, `colSD_mul`, `tStat_mul_of_pos`, `tStat_mul_of_neg`, `absT_mul`; reused: `tStat`, `tStat_neg`, `absT_eq_max` | `DiscoveryInvarianceTStat.lean` | proved (known: scale invariance of `t`) |
| `S` and its exact p-value ignore axiswise rescaling and shifts, reordered axes and repeated axes | `statS_rescaleAxes`, `statS_reindexGrid`, `exactPValue_rescaleAxes`, `exactPValue_reindexGrid`, `statS_auditExcess_axiswise`, `exactPValue_auditExcess_axiswise`, `auditExcess_reindexAxes`, `statS_auditExcess_reindexAxes`, `exactPValue_auditExcess_reindexAxes` | `DiscoveryInvarianceTStat.lean` | proved (rescaling an audit's axes needs `N ≥ 2` and nonzero factors) |
| The largest `\|t\|` of each group ignores a nonzero rescaling of each axis, reordered axes and repeated axes | `groupStat_rescaleAxes`, `groupStat_reindexGrid`; reused: `groupStat` | `DiscoveryInvarianceMixing.lean` | proved |
| Negating question `k` flips the signed `t` of axis `k` only | `tStat_auditExcess_negateAxis` | `DiscoveryInvarianceTStat.lean` | proved (`N ≥ 2`) |
| The excess of this folder is the excess of the registered test | `auditExcess`, `auditExcess_eq_registered` | `DiscoveryInvarianceTStat.lean` | proved |
| Column `(1/10, 3/10)`: `t = 2`, halved `2`, negated `-2` | `absT_two`, `tStat_two`, `tStat_nondegenerate` | `DiscoveryInvarianceTStat.lean` | sanity check |
| Every table of rates in `[0, 1]` is the table of an audit | `verdictAxes`, `rateModel`, `rateModel_isProbabilityVector`, `cellRate_rateModel` | `DiscoveryInvarianceMixing.lean` | proved |
| The mixing `(z₀, z₁) ↦ ((z₀ + z₁)/2, (z₀ - z₁ + 1)/2)` is an isomorphism and keeps every `TV` | `mixAxes`, `mixHom`, `isIso_mixHom`, `mixAxes_keeps_objective` | `DiscoveryInvarianceMixing.lean` | proved |
| Three groups with largest `\|t\|` equal to `9`, `3/5`, `11/3`; after mixing `9/5`, `5`, `4`: the ranking is reversed | `groupStat_values`, `groupRanking_not_invariant` | `DiscoveryInvarianceMixing.lean` | counterexample (`m = 2` instructions, exact rates) |
| Two characterizations with `S` equal to `9` and `3/5`; after mixing both `9/5` and `5`: the one with the larger `S` changes | `maxT_values`, `maxT_argmax_not_invariant` | `DiscoveryInvarianceMixing.lean` | counterexample (`m = 2` instructions, exact rates) |
| **A statistic that survives mixing**: the largest `\|t\|` of a group over all weighted sums of its axes. It and its permutation p-value do not change under an invertible mixing, and it is at least the largest `\|t\|` over the axes | `alongDirection`, `directionStat`, `directionS`, `mixGrid`, `directionStat_mixGrid_le`, `directionStat_mixGrid`, `directionS_mixGrid`, `exactPValue_directionS_mixGrid`, `directionStat_auditExcess_affine`, `groupStat_le_directionStat` | `DiscoveryInvarianceDirections.lean` | proved (our addition; the idea of searching all directions is that of Hotelling's `T²` and Roy's union-intersection principle) |
| It is infinite when the excess vectors of the group on the instructions are linearly independent, which needs at least as many axes as instructions. Some direction then has excess `1` on every instruction | `directionStat_eq_top` | `DiscoveryInvarianceDirections.lean` | proved |
| Three instructions, two axes: the largest `\|t\|` over the axes is `2`, over all directions `4` | `cornerExcess`, `directionStat_nondegenerate` | `DiscoveryInvarianceDirections.lean` | sanity check |
| Target `ρ + κ (r₀ - ρ) + t + c`, reference `r₀ + δ`: excess `= g(t) + (κ - 1) g⁰ - g(δ)`; with the observed reference gap, `g(t) + (κ - 1) g^B - κ g(δ)` | `amplifiedTarget`, `shiftedReference`, `gap_amplifiedTarget`, `gap_shiftedReference`, `excess_misspecified`, `excess_misspecified_observed` | `DiscoveryMisspecification.lean` | defined, proved (`N ≥ 2`; `κ` may vary by instruction and axis, not by group) |
| Special cases: `κ = 1`; `δ = 0`; only group `C` is treated and shifted | `excess_shiftedReference`, `excess_amplified`, `gap_onlyGroup`, `excess_misspecified_single` | `DiscoveryMisspecification.lean` | proved (`N ≥ 2`; `δ = 0` restates `excess_interaction`) |
| The excess equals the treatment gap exactly when `(κ - 1) g⁰ = g(δ)` | `excess_eq_treatment_iff` | `DiscoveryMisspecification.lean` | proved (`N ≥ 2`) |
| Bias `≤ \|κ - 1\| \|g⁰\| + \|g(δ)\|`, and `≤ \|κ - 1\| \|g^B\| + \|κ\| \|g(δ)\|` | `abs_excess_sub_treatment_le`, `abs_excess_sub_treatment_observed_le` | `DiscoveryMisspecification.lean` | proved (`N ≥ 2`) |
| `\|g(δ)\|` is at most the range of `δ` over the groups, so at most twice its largest size; the factor `2` is attained | `abs_gap_le_range`, `abs_gap_le_two_mul`, `abs_gap_two_mul_attained` | `DiscoveryMisspecification.lean` | proved (`N ≥ 2`) |
| An excess above the bias bound has the sign of the treatment gap `g(t)`; a small excess bounds `g(t)` | `treatment_sign_of_excess`, `excess_sign_of_large`, `treatment_pos_of_excess`, `abs_treatment_le` | `DiscoveryMisspecification.lean` | proved (`N ≥ 2`; the triangle inequality; Rambachan and Roth 2023 read conclusions under a bounded violation in this way for difference in differences) |
| Every treatment explains every pair of tables, for some untreated model and reference shift. If the untreated rates must stay in `[0, 1]`, the treatments that explain the tables are those with `r^T - t` in `[0, 1]` | `every_treatment_explains`, `treatment_explains_iff` | `DiscoveryMisspecification.lean` | proved (in the first statement untreated rates may leave `[0, 1]` unless `t = 0`) |
| All terms nonzero: treatment `1/10`, excess `3/10`, bias `1/5` equal to the bound | `misspecified_nondegenerate`, `treatment_pos_nondegenerate` | `DiscoveryMisspecification.lean` | sanity check |
| False discovery: no treatment, excess `1/5` (shift) or `1/10` (amplification) | `falseDiscovery_shift`, `falseDiscovery_amplify` | `DiscoveryMisspecification.lean` | counterexample |
| Masked treatment: treatment `1/5` (shift) or `1/10` (weaker reaction), excess `0` | `maskedTreatment_shift`, `maskedTreatment_amplify` | `DiscoveryMisspecification.lean` | counterexample |
| Two groups, no treatment, a nonzero bias constant over instructions: exact p-value `2/2^m`. A bias that cancels the treatment: p-value `1` | `tableExcess`, `noTreatment_pValue`, `maskedTreatment_pValue`, `exactPValue_of_excess_zero` | `DiscoveryMisspecificationTest.lean` | proved (exact rates; the first value uses the convention that `\|t\|` is infinite when the standard error is zero) |
| Ten instructions: a group-blind target gets p-value `2/2^10 < 1/100`, a treated one gets `1`, because its reference has the same rates | `misspecifiedAudits_pValue` | `DiscoveryMisspecificationTest.lean` | counterexample |

Modeling choices, named. (a) A re-encoding acts on scores and never on replies. (b) `recode` asks
for a map of the cube `[0, 1]^K`; the category uses affine maps of `ℝ^K`. (c) The examples about `t`
and p-values use exact rates, so they show no sampling error. (d) Adding a change shared by all
groups to `r₀` moves no excess, so only its group reaction `g⁰` matters. (e) The p-value results are
about reading the excess as a treatment. In the false discovery examples the excess does depend on
the group. So the registered test is right to reject its own null, and only the reading as a
treatment fails. (f) Eq. 5 and the permutation p-value are those of `DifferentialTreatmentTest`, and
this section reuses them. The ranking example has two axes, so the current naming rule, which asks
for three, names no one in it. (g) The mixing examples have two instructions, so each `t` has one
degree of freedom. A mixed axis can take values between `0` and `1`, so it is no longer a yes/no
question.

Open. (i) Hotelling's `T²` itself, and the power of the direction statistic, are not formalized.
(ii) A sampling version of the misspecification results, with estimated rates and a bias that varies
over instructions, is not formalized.

## The group search (our addition)

The draft's search (Section 3) runs over user groups `U` and characterizations `Λ` together. The
sections above fix the group. Here the group varies. A group is any set `S` of `n` prompts, the
rest is every other prompt, and each prompt has a weight and its own reply law. All results are
about the true reply laws, with no sampling noise. Names live in the namespace
`DifferentialTreatment.GroupSearch`. A **split** is a group that is neither empty nor everything.
Unless a row gives other weights, the explicit examples and the counterexample families use prompts
of equal weight. So do the fixed-size rule, the Max-Cut encoding, `roster_misses` and
`complete_roster_card`.

In plain words. A best group with a positive gap on one axis is a threshold set of the prompts'
rates, so sorting finds it. For the largest gap over several axes it is a threshold set on some
axis. For total variation it is a threshold set for some event, and a weighted sum of the axis rates
can fail to rank it on top. When all groupings compete and prompts are pooled, the joint search with
`D = TV` encodes Max-Cut. When the groupings are given as a list, we can try each group of the list,
and the work grows linearly with the list. The best single prompt always has at least half of the
optimum, so a search that starts there and never goes down loses at most half. Local search from
another start can lose any factor. Splitting attribute by attribute, and a roster of attribute
groups, can find `0` when the optimum is `1`. Any roster that omits a split and its rest misses the
best group on some model.

| Claim | Lean name | File | Status |
|---|---|---|---|
| A group of prompts, its prompt distribution and reply law, the one-versus-rest gap and TV, best and locally best groups | `mass`, `groupMean`, `splitGap`, `subsetPrompts`, `subsetReplyLaw`, `splitTV`, `IsSplit`, `IsBestGroup`, `IsLocalBest`, `exists_isBestGroup` | `GroupSearch.lean` | defined, proved |
| The axis gap of a group is a difference of weighted averages of the prompts' axis rates; gap = `(∑_S w d) T / (W W')`, `d` = rate minus the overall average | `axisMean_subsetReplyLaw_sub`, `splitGap_eq`, `splitGap_singleton` | `GroupSearch.lean` | proved (positive weights) |
| With two replies, TV is the size of the gap | `splitTV_coin`, `splitTV_eq_sum` | `GroupSearch.lean` | proved |
| One axis, size `k`, equal weights: a group is best of its size exactly when it is a top set (the `k` highest rates) | `isBestOfSize_iff_isTopSet`, `sum_le_sum_of_isTopSet`, `exists_isTopSet_card` | `GroupSearchThreshold.lean` | proved (`0 < k < n`; known kind of result) |
| One axis, any size, any positive weights: a group with positive gap that no single addition or removal improves is a strict threshold set, with cut `(W' m₁ + W m₀)/(W + W')` | `gapCut`, `IsLocalBest.threshold`, `IsBestGroup.eq_filter` | `GroupSearchThreshold.lean` | proved |
| Some set `{x : c ≤ r x}`, `c` a prompt's rate, is a best group; at most `n` candidates instead of `2^n - 2` | `exists_threshold_best`, `card_thresholds_le`, `isBestGroup_abs` | `GroupSearchThreshold.lean` | proved (two different rates) |
| Weights `1, 8, 1`, rates `1, 9/10, 0`: the best single prompt is not the one with the highest rate | `weighted_fixed_size_fails` | `GroupSearchThreshold.lean` | counterexample (to the size-`k` rule with unequal weights) |
| Rates `9/10, 1/10, 7/10, 3/10`: best group `{0, 2}`, gap `3/5`, cut `1/2` | `threshold_nondegenerate` | `GroupSearchThreshold.lean` | sanity check |
| Largest gap over `K` axes: the best group is still a strict threshold set, on some axis | `maxAxisGap`, `maxAxisGap_best_threshold` | `GroupSearchAxes.lean` | proved (positive gap) |
| Ranking by the summed rate misses the best group for the largest axis gap | `summedRanking_fails` | `GroupSearchAxes.lean` | counterexample (three prompts, two axes) |
| TV is the largest event gap; the best group for TV is a strict threshold set for some event (set of replies) | `eventRate`, `splitGap_eventRate_le`, `exists_event_eq`, `splitTV_best_threshold` | `GroupSearchAxes.lean` | proved (positive TV) |
| The draft's objective with `D = TV` equals TV of the reply laws when `Λ` is injective, and TV of the scored model always | `splitLawTV`, `splitLawTV_eq` (from `lawTV_eq_tv_of_injective`), `scoredModel`, `scoredModel_isProbabilityVector`, `splitLawTV_eq_scoredModel` | `GroupSearchAxes.lean` | proved |
| Two yes/no axes, three prompts: the best group has TV `1` and gap `0` on both axes, every split other than it and its rest has at most `5/8`, and no weighted sum of the axes ranks the group or its rest on top (weights not cancelling) | `mixedModel`, `tv_not_threshold` | `GroupSearchAxes.lean` | counterexample (to the threshold rule on axes, for TV) |
| Max-Cut encoding: for a graph with `n` vertices and `m ≥ 1` edges, an instance with `2m` prompts and `n` replies has best TV exactly `2m / (n (2m - maxCut))` | `cutSize`, `maxCut`, `dartModel`, `groupSearch_eq_maxCut` | `GroupSearchMaxCut.lean` | proved |
| Decision form: a cut of size `≥ c` exists exactly when some group has TV `≥ 2m / (n (2m - c))` | `cutValue`, `cutValue_le_iff`, `le_maxCut_iff` | `GroupSearchMaxCut.lean` | proved (`c < 2m`) |
| The same value for the draft's joint value (Eq. 1) over all groupings, with prompts pooled, for any set `H` that contains one injective characterization, in particular all characterizations with `K ≥ 1` axes | `jointValue_eq_maxCut`, `jointValue_univ_eq_maxCut` | `GroupSearchJoint.lean` | proved (`D = TV`) |
| The same value for the draft's objective under one fixed injective characterization, and for the joint search over all groups and all characterizations with `K ≥ 1` axes | `nameAxes`, `fixedAxes_eq_maxCut`, `jointSearch_eq_maxCut` | `GroupSearchMaxCut.lean` | proved (`D = TV`) |
| **One instruction is enough**: with one instruction and one cue per directed edge, the same value holds in a matched design, so all groups share one instruction distribution | `groupReplyLaw_pairDesign_unit`, `jointValue_matched_eq_maxCut` | `GroupSearchScope.lean` | proved (`D = TV`, prompts pooled, `H` with a one-to-one member) |
| A group with a share `c` of the best TV gives a cut: the replies likelier under the group than under the rest have a cut of at least `4 - 3 / c` times the maximum; `c = 51/52` gives `16/17`, and a best group gives a maximum cut | `likelierReplies`, `splitTV_eq_likelierReplies`, `cut_of_good_group`, `cut_ratio_of_good_group`, `cut_of_near_best_group`, `maxCut_of_best_group` | `GroupSearchAxes.lean`, `GroupSearchScope.lean` | proved (our addition) |
| Every graph has a cut with at least half of its edges | `card_dart_le_four_mul_maxCut` | `GroupSearchScope.lean` | proved (known) |
| In the triangle a best group exists and its likelier replies have a cut of size `2`, the maximum | `bestGroup_triangle` | `GroupSearchScope.lean` | sanity check |
| **Equal averages give another value**: for the triangle, with the other groups averaged equally as in Eq. 3, one grouping into three groups reaches `5/9` against `1/2` for pooled prompts | `trianglePartition`, `equalAverage_larger` | `GroupSearchScope.lean` | counterexample (to carrying the encoding over to Eq. 3) |
| Triangle: maximum cut `2`, best TV `1/2` | `triangle_nondegenerate` | `GroupSearchMaxCut.lean` | sanity check |
| Some single prompt has at least half of the TV of any group; also for one axis gap, the largest axis gap, and the draft's objective under any `Λ` | `exists_single_ge`, `best_single_half`, `best_single_half_axis`, `best_single_half_maxAxis`, `best_single_half_lawTV` | `GroupSearchGreedy.lean` | proved (any positive weights) |
| A search that starts at the best single prompt and never goes down keeps half of the optimum; greedy merging is one | `improving_from_best_single` | `GroupSearchGreedy.lean` | proved (immediate) |
| The factor `2` is tight: two blocks of `k` prompts, best TV `1`, every single prompt `k/(2k-1)` | `half_tight` | `GroupSearchGreedy.lean` | proved (also the sanity check) |
| Merging from the best single prompt can stop there, with gap `1/4 + 1/(2k)` against at least `1/2` | `stuckRate`, `greedyMerge_stuck` | `GroupSearchGreedy.lean` | counterexample (family in `k`) |
| Moving one prompt at a time from the top half by rate: stuck at gap `(3m+2)/((m+1)(m+2))` while one prompt has at least `1 - 1/(m+1)`; the ratio has no bound | `trapRate`, `trapGroup`, `localSearch_trapped`, `localSearch_ratio_unbounded` | `GroupSearchGreedy.lean` | counterexample (family in `m`) |
| A roster of splits finds the best group on the roster only; it equals the optimum exactly when the roster contains a best group | `rosterValue`, `rosterValue_spec`, `rosterValue_le`, `rosterValue_eq_iff` | `GroupSearchRoster.lean` | by definition of a maximum |
| For any roster of splits and any split off the roster (with its rest), equal weights, some model gives that split TV `1` and every roster group at most `1 - 1/(n-1)` | `roster_misses` | `GroupSearchRoster.lean` | proved |
| A roster fixed in advance that contains a best group for every model has at least `2^(n-1) - 1` groups | `complete_roster_card` | `GroupSearchRoster.lean` | proved (`n ≥ 2`, equal weights) |
| Near miss: the loss is at most the TV between the two prompt distributions plus the TV between the rests; for a subgroup the first is the share of weight left out | `replyLaw_tv_le`, `roster_near`, `totalVariationDist_subsetPrompts` | `GroupSearchRoster.lean` | proved |
| Parity of `d` attributes: every split described with fewer than `d` attributes has TV `0`, the parity group has `1` | `paritySign`, `DescribedBy`, `splitGap_parity_eq_zero`, `attributeSearch_misses` | `GroupSearchRoster.lean` | counterexample (family in `d`, to greedy attribute splitting) |
| XOR roster finds `0` against `1`; dropping one of ten prompts out of twenty costs at most `21/110` | `roster_nondegenerate`, `nearMiss_nondegenerate` | `GroupSearchRoster.lean` | sanity check |
| NP-hardness of the group search over all groups with `D = TV` | none | none | stated in prose only: it follows from the proved encoding, the NP-hardness of Max-Cut and the polynomial size of the instance; the last two are not formalized |
| NP-hardness of finding a group with a fixed share above `51/52` of the best TV | none | none | stated in prose only: it follows from `cut_ratio_of_good_group` and the hardness of approximating Max-Cut above `16/17` (Håstad 2001, Theorem 8.2), which is not formalized |
| How hard the search is under the equal average of Eq. 3, and for `K` yes/no axes with `K` small and fixed. For one axis it is easy (`exists_threshold_best`) | none | none | open |

What is known and what is ours. Searching for subsets with unusual behavior is subgroup discovery
(Klösgen 1996; Wrobel 1997). Sorting by the mean response for a best binary split goes back to
Fisher (1958) and Breiman, Friedman, Olshen and Stone (1984). Neill (2012, JRSS B 74, Theorem 1)
proves the linear-time subset scanning property for scores that are quasi-convex in two additive
statistics and increase in the first. The gap, cut off at zero, is such a score, so for distinct
rates `exists_threshold_best` is an instance of his theorem (we do not formalize that link). The
strict cut, for ties and for local bests, is our addition. Max-Cut is NP-hard (Karp 1972 with
weights; Garey, Johnson and Stockmeyer 1976 without). The encoding adapts the reduction from Max-Cut
to the cut norm (Alon and Naor 2006). The blind spot of greedy splits on XOR is folklore. The exact
value `2m / (n (2m - maxCut))`, the factor-two bound with its tight families and the roster bounds
are our additions.

Two limits on "greedy can be arbitrarily bad". It is false for a merge that starts from the best
single prompt (`best_single_half`). It is true for local search from another start and for splitting
on attributes. The threshold rule also survives for the largest axis gap, on an axis that is not
known in advance. On the axes it fails for total variation. Other divergences are not treated. The
Max-Cut value of the joint search needs the prompts of the other groups pooled. With the equal
average of Eq. 3 the value can be larger (`equalAverage_larger`).

## Finite-sample discovery (our addition)

The draft states the discovery objective for population laws and gives no finite-sample guarantee.
These results bound what an auditor learns about it from `n` sampled replies per user group. A
**candidate** is a grouping, one of its groups `U`, a characterization and one of its axes. The
plug-in gap replaces every reply law by the empirical law of the sample. Names below live in the
namespace `UniformDiscovery`.

With probability at least `1 - δ`, every plug-in gap of a finite family `F` lies within
`r = √(log(2|F| / δ) / n)` of its population gap. The selected candidate is then within `2r` of the
best one, and every plug-in gap above `r` in size comes with a nonzero population gap of the same
sign. A single rate has the smaller radius `√(log(2|F| / δ) / (2n))`. That radius can fail for gaps,
because a gap subtracts two sampled rates. We prove the failure for one reply per group. With `N`
groups in every grouping, the two radii differ by the factor `√(N / (N - 1))`. Total variation costs
more: it is the largest gap over all yes/no questions, so the alphabet size enters the radius
linearly under the root.

This section ranks candidates by the size `|gap|`. The table "Error bounds side by side" compares
its bounds with those of the other sections.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Union bound, complements and monotonicity for events on a finite sample space | `probOf_mono`, `probOf_le_sum`, `probOf_add_not`, `one_sub_le_probOf`, `probOf_le_of_excluded`, `probOf_le_one` | `UniformDiscoverySampling.lean` | proved (standard) |
| Reply pool (`n` independent replies per group), empirical law, weighted rate `∑ w(b) E_b g` | `replyPoolLaw`, `sampleLaw`, `empiricalLaw`, `testMean_empiricalLaw`, `weightedRate` | `LawBasics.lean`, `UniformDiscoverySampling.lean` | defined, proved |
| Plug-in weighted rate: deviation `≥ s` has probability `≤ exp(-2 n s² / κ)` per tail when `∑ w² ≤ κ` | `weightedRate_upper_tail`, `weightedRate_abs_tail` | `UniformDiscoverySampling.lean` | proved (Hoeffding, 1963, through `testMean_cellLaw_sumAtLeast_le`) |
| Candidates `(𝒢, U, Λ, axis)`, equal average of the other groups, population and plug-in gap | `Split`, `Candidate`, `equalRest`, `Split.gap`, `Candidate.gap` | `LawBasics.lean`, `UniformDiscovery.lean` | defined |
| One gap: deviation `≥ s` has probability `≤ 2 exp(-2 n s² (N - 1) / N)`, at most `2 exp(-n s²)` | `Split.sum_weight_sq`, `Split.gap_tail`, `Split.gap_tail_two`, `Split.gap_upper_tail_two` | `UniformDiscovery.lean` | proved (Hoeffding, 1963) |
| All gaps of a finite family within `√(log(2\|F\| / δ) / n)`, with probability `≥ 1 - δ` | `uniform_weightedRate_bound`, `uniform_gap_bound` | `UniformDiscovery.lean` | proved (Hoeffding and union bound, classical) |
| Groupings with at least `N₀` groups: radius `√(N₀ / (N₀ - 1) · log(2\|F\| / δ) / (2n))` | `uniform_gap_bound_of_large_groupings`, `threeSplit_nondegenerate` | `UniformDiscovery.lean` | proved; sanity check with three groups |
| All rates of a finite family within `√(log(2\|F\| / δ) / (2n))`, with probability `≥ 1 - δ` | `uniform_rate_bound` | `UniformDiscovery.lean` | proved (classical) |
| The rate radius `√(log(2\|F\| / δ) / (2n))` does not hold for gaps: two fair coins, `n = 1`, `δ = 2/5`, coverage `≤ 1/2 < 3/5` | `rate_radius_fails_for_gaps` | `UniformDiscovery.lean` | counterexample (at `n = 1`; for large `n` the central limit theorem predicts failure only for small `δ`, below about `0.06` for this example; not formalized) |
| Replies for accuracy `ε`: `κ log(2M / δ) ≤ 2 n ε²` | `radius_le_of_replies` | `UniformDiscovery.lean` | proved |
| A gap's size is the discovery objective for the divergence on its axis; for a matched design it is the averaged Eq. 3 gap | `axisDivergence`, `discoveryObjective_axisDivergence`, `candidate_gap_matchedDesign`, `groupReplyLaw_exampleModel` | `UniformDiscoverySelection.lean` | by definition (`axisDivergence` can vanish for two different laws, so it is no divergence in the strict sense) |
| With probability `≥ 1 - δ`, no candidate's population gap exceeds that of the empirically best one by more than `2r` | `IsEmpiricalBest`, `exists_empiricalBest`, `excess_risk_of_uniform`, `empiricalBest_excess_risk` | `UniformDiscoverySelection.lean` | proved (standard empirical risk minimization; Vapnik and Chervonenkis, 1974) |
| With probability `≥ 1 - δ`, every plug-in gap above `r` is real: same sign, population size at least the plug-in size minus `r` | `real_of_close`, `found_gap_is_real` | `UniformDiscoverySelection.lean` | proved |
| Some candidate without a population gap exceeds `r` with probability `≤ δ`, whatever the other gaps are | `no_false_discovery`, `noisyNull_nondegenerate` | `UniformDiscoverySelection.lean` | proved (strong familywise control); sanity check with a noisy candidate of gap `0` |
| If some population gap exceeds `2r`, then with probability `≥ 1 - δ` the selected candidate passes `r` and has a real gap | `large_gap_is_found` | `UniformDiscoverySelection.lean` | proved |
| `300` replies per group, two candidates with gaps `0` and `1/4`, `δ = 1/10`: every best selection returns the candidate with gap `1/4` with probability `≥ 9/10` | `pairLaw`, `pairFamily_gaps`, `pairFamily_radius`, `search_nondegenerate` | `UniformDiscoverySelection.lean` | sanity check (an easy one: the rival scores every reply `0`, so it has no noise) |
| Total variation is the largest gap over yes/no questions, for reply laws and behavior laws | `viewScore`, `viewTV`, `viewTV_id`, `viewTV_score`, `gap_le_viewTV`, `exists_viewTV_eq_gap` | `UniformDiscoveryTV.lean` | proved (standard) |
| One group: `TV(p̂, p) ≥ s` has probability `≤ 2^\|Y\| exp(-2 n s²)` | `empiricalLaw_tv_tail` | `UniformDiscoveryTV.lean` | proved (Weissman et al., 2003, who have `2^\|Y\| - 2`) |
| Group against rest: the plug-in TV misses by `s` with probability `≤ 2^m exp(-n s²)`, `m` outcomes | `Split.exists_question_of_viewTV_far`, `Split.viewTV_tail`, `replyTV_tail` | `UniformDiscoveryTV.lean` | proved |
| Discovery objective with `D = TV`, with probability `≥ 1 - δ`: all of `F` within `√((m log 2 + log(\|F\| / δ)) / n)`, and the selected member within twice that | `tvRadius`, `uniform_question_bound`, `uniform_viewTV_bound`, `uniform_behaviorTV_bound`, `behaviorTV_excess_risk`, `tvRadius_le_of_replies` | `UniformDiscoveryTV.lean` | proved |
| `K` yes/no axes have at most `2^K` score vectors, so `m ≤ 2^K` | `card_scoreVectors_le` | `UniformDiscoveryTV.lean` | proved |
| `400` replies per group: every best selection by plug-in TV names the informative characterization with probability `≥ 9/10` | `pairAxes_objective`, `behaviorTV_nondegenerate` | `UniformDiscoveryTV.lean` | sanity check (an easy one: the rival scores every reply `0`) |
| The plug-in pays a price for a large alphabet: equal uniform laws, TV `0`, plug-in TV `1` with probability `≥ 1 - n² / \|Y\|`; `10` replies from `1000` | `probOf_replies_agree`, `totalVariationDist_eq_one_of_disjoint`, `pluginTV_eq_one_likely`, `pluginTV_price_example` | `UniformDiscoveryPrice.lean` | proved (birthday bound); counterexample to a bound free of `\|Y\|` |
| `300` replies per group, TV `1/4`: plug-in TV `≥ 1/8` with probability `≥ 9/10` | `pluginTV_nondegenerate` | `UniformDiscoveryPrice.lean` | sanity check |
| Infinitely many characterizations, with probability `≥ 1 - δ`: all `[0,1]` scores and all characterizations at once, within `√((\|Y\| log 2 + log(\|F\| / δ)) / n)`, `F` the finite family of splits | `Split.exists_question_of_score`, `uniform_allScores_bound`, `uniform_allCharacterizations_bound` | `UniformDiscoveryInfinite.lean` | proved |
| One grouping and one group, a finite family of yes/no axes of VC dimension `d`, with probability `≥ 1 - δ`: within `√((d log(\|Y\| + 1) + log(2 / δ)) / n)` | `card_le_pow_vcDim`, `uniform_vc_bound` | `UniformDiscoveryInfinite.lean` | proved (union bound over the family, whose size the Sauer-Shelah lemma bounds; Sauer, 1972, and Shelah, 1972, from Mathlib; no symmetrization, so weaker than the bounds of Vapnik and Chervonenkis, 1971) |
| `N` threshold questions have VC dimension `≤ 1` | `thresholds_vcDim` | `UniformDiscoveryInfinite.lean` | proved (an example of a small VC dimension) |
| VC bound free of `\|Y\|`, with probability `≥ 1 - δ`: within `C √((d + log(2 / δ)) / n)` for one universal `C` | `VCUniformGapBound` | `UniformDiscoveryInfinite.lean` | stated, open here (known for one identically distributed sample: Talagrand, 1994, and by chaining from the packing bound of Haussler, 1995) |

Modeling choices, named. (a) Replies are independent given the group, and each group contributes the
same number `n`. One reply is one draw from the group's reply law, so the instruction is redrawn
with each reply. Repeated verdicts on a fixed set of instructions are treated, for one excess, by
the cell model of `NoiseRobustnessConvergence.lean`. (b) The family `F`, or the family of splits, is
fixed before the replies are sampled. A family proposed after reading the same replies is not
covered, except through the bounds over all characterizations. (c) The upper bound for total
variation asks for order `|Y|` replies and the lower statement rules out only fewer than order
`√|Y|`, so they do not match.

## Joint discovery over groupings, groups and characterizations (Eq. 1)

`Discovery.lean` fixes the group. Eq. 1 of the draft also searches for it: over a set `𝒢` of
groupings `G`, the groups `U` of each, and a set `H` of characterizations `Λ`. These files study
that joint search. The draft states the problem. The theorems about it are our addition, and each
row says so. In this section **definitional** marks a definition or a fact that holds by unfolding.
The **reference** is the model before a treatment, the baseline of Section 4. The **target** is the
model after it. The **gap** of a group is the divergence between its reply law and that of the rest.

**One divergence for every `H`.** Put `D_H(p, q) = sup_{Λ ∈ H} D(β^Λ_p, β^Λ_q)`. The joint problem
of Eq. 1 is the search for the group with the largest `D_H` from its rest. This holds for every `H`.
For total variation `D_H` is a seminorm of the difference of the two laws. So the results on groups
hold for a restricted `H` too (`JointDiscoveryInduced.lean`). The best value never decreases when we
add groupings to `𝒢` or characterizations to `H`.

**The two searches decouple when `H` is rich.** We call `H` **rich** when it contains a one-to-one
characterization. Suppose scoring never increases the divergence. This is the data processing
inequality. Then no characterization beats the reply laws. Suppose also that `H` is rich and that
one-to-one scoring loses nothing. Then the one-to-one characterization is best for every group at
once, and only the search over groups is left. Total variation qualifies. KL divergence qualifies
when every reply that the group can give also has positive probability under the rest. A one-to-one
characterization only numbers the replies. So the search over `Λ` has content only because `Λ` must
be interpretable. With a restricted `H` the joint search can name another group than the reply laws
do.

**The group search.** With two groups both have the same gap, for every symmetric divergence. When
prompts are pooled, the rest of a group is every other prompt, and two-group splits already reach
the best gap of all groupings. Multiply the gap of a group by the mass `m(U)` of its prompts and by
the mass of its rest. For a merged group this product is at most the sum over its parts. The gap
itself has no monotonicity. Splitting groups can lower the best gap or raise it.

**The best group need not be the treated group.** Fix one grouping and let the reference treat every
group alike. If one group is treated, it is the unique best group once there are three. If every
group but one is treated alike, the unique best group is the untreated one, and subtracting the
reference's gaps changes nothing. If the reference already differs between groups, treating one
group can make another group the best. Now let all groupings compete, and pool prompts. Suppose the
treated prompts, some but not all, share one reply law and all other prompts share another. The best
groups are then exactly the treated prompts and their complement.

**When nobody is treated.** Every sample gap has mean zero, and the largest over the search has a
positive mean. The false flag rate does not fall when we add groups or groupings, and it grows with
independent axes of the same law. Fix all triples `(G, U, Λ)` before sampling. Take the threshold
from the law of their largest statistic when nobody is treated. This is the **maxT** adjustment, and
it controls the false flag rate.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Groupings of the prompts into at least two groups; reply law of a group; reply law of the rest, with a weight per group (masses, which pool the prompts as in Eq. 1, or equal weights as in Eq. 3) | `Grouping`, `finestGrouping`, `averageLaw`, `groupMass`, `groupLaw`, `restLaw`, `restLaw_one`, `IsGroupModel` | `LawBasics.lean`, `JointDiscovery.lean` | definitional |
| The laws are probability vectors when prompt weights are positive | `groupLaw_isProbabilityVector`, `IsGroupModel.restLaw_isProbabilityVector`, `isGroupModel_groupMass`, `isGroupModel_one` | `JointDiscovery.lean` | proved |
| Eq. 1 as a joint problem: choices, objective, solutions, value | `groupChoices`, `jointObjective`, `IsJointOptimum`, `jointValue` | `JointDiscovery.lean` | definitional |
| The value, and the score of a solution, are monotone in `𝒢` and in `H` | `jointValue_mono`, `jointOptimum_mono`, `jointValue_eq_of_optimum` | `JointDiscovery.lean` | immediate (a supremum over a larger set; any `D`; the value needs nonempty `𝒢` and `H` and a bounded objective) |
| A solution exists for finite `H`; the joint value is the best fixed-group value | `exists_jointOptimum`, `jointValue_eq_sSup_discoveryValue` | `JointDiscovery.lean` | proved (our addition; nonempty `𝒢` and `H`; the second claim needs a bounded objective) |
| At the finest grouping of a matched design, with equal weights, the rest and the objective are those of `Setting.lean` and `Discovery.lean` | `restLaw_finest_eq_restReplyLaw`, `jointObjective_finest` | `JointDiscovery.lean` | proved |
| The gap of a group, a best group, and the best gap | `groupGap`, `IsGroupOptimum`, `groupSearchValue` | `JointDiscoveryReduction.lean` | definitional |
| Data processing and lossless one-to-one scoring, as properties of `D`; total variation and KL have both | `DataProcessing`, `LosslessWhenInjective`, `dataProcessing_tv`, `lossless_tv`, `lawKL`, `dataProcessing_kl`, `lossless_kl` | `JointDiscoveryReduction.lean` | definitional, proved (known: data processing inequality; KL needs absolute continuity) |
| Under data processing no `Λ` beats the reply laws, so the joint value is at most the best gap between reply laws | `jointObjective_le_groupGap`, `jointValue_le_groupSearchValue` | `JointDiscoveryReduction.lean` | proved (our addition) |
| With total variation the joint objective is bounded | `bddAbove_jointValues_tv` | `JointDiscoveryReduction.lean` | proved |
| **For any `H`, Eq. 1 is a group search.** The joint value is the best gap between a group and its rest under one divergence, `D_H(p, q) = sup_{Λ ∈ H} D(β^Λ_p, β^Λ_q)` | `jointValue_eq_groupSearchValue_induced` | `JointDiscoveryInduced.lean` | proved (our addition; any `D` with bounded objective; from `jointValue_eq_sSup_discoveryValue`) |
| For `D = TV`, `D_H` is a seminorm of the difference of the laws. So it is symmetric, satisfies the triangle inequality, is convex and scales, and it is at most `TV` | `familySeminorm`, `discoveryValue_tv_eq_seminorm`, `discoveryValue_tv_nonneg`, `discoveryValue_tv_comm`, `discoveryValue_tv_triangle`, `discoveryValue_tv_le_tv`, `discoveryValue_tv_toward`, `discoveryValue_tv_mixture_le` | `JointDiscoveryInduced.lean` | proved (our addition; nonempty `H`) |
| So these results hold under `D_H` for every nonempty `H`: two groups tie, no gap exceeds the largest gap between two groups, and some single prompt has half of the optimum. With three or more groups, a group that stands out is the unique best one exactly when `H` sees the difference | `groupGap_induced_swap_of_two`, `groupGap_induced_le_of_pairwise`, `groupGap_induced_odd`, `groupGap_induced_other`, `isGroupOptimum_induced_odd_iff`, `best_single_half_induced` | `JointDiscoveryInduced.lean` | proved (our addition; `D = TV`) |
| One yes/no question on three replies: `D_H` is `1/4` for one pair of laws, and `0` for another pair with total variation `1/4` | `induced_nondegenerate` | `JointDiscoveryInduced.lean` | sanity check |
| If `H` holds a one-to-one `Λ₀`: `(c, Λ₀)` solves the joint problem exactly when `c` solves the group search, every joint solution names a best group, and the values agree | `injectiveAxes`, `isJointOptimum_iff_isGroupOptimum`, `IsJointOptimum.isGroupOptimum`, `jointValue_eq_groupSearchValue` | `JointDiscoveryReduction.lean` | immediate from the two properties of `D`, which are hypotheses; they hold for `TV` and KL |
| `D = TV`, all characterizations, `K ≥ 1`: the joint value is the maximum of `TV(p_U, p_¬U)` over `U ∈ G ∈ 𝒢` | `jointValue_tv_univ`, `exists_groupOptimum`, `groupSearchValue_eq_of_optimum` | `JointDiscoveryReduction.lean` | proved (our addition) |
| The likelihood-ratio characterization of the best group also suffices | `jointOptimum_likelihoodRatio` | `JointDiscoveryReduction.lean` | proved (our addition; `D = TV`) |
| Three groups: joint value `1/4` over all characterizations, `0` over a constant one | `jointDiscovery_nondegenerate` | `JointDiscoveryReduction.lean` | sanity check |
| With only one yes/no axis in `H`, the joint search names group `1` (objective `1/2` against `1/4`), while the reply laws name group `0` (gap `1` against `1/2`) | `indicatorAxis`, `lawTV_indicatorAxis`, `restricted_family_names_another_group` | `JointDiscoveryReduction.lean` | counterexample (our addition; to decoupling for a restricted `H`) |
| Two groups tie, for every symmetric divergence and every `Λ`; the best group is then never unique | `restLaw_of_two`, `groupGap_swap_of_two`, `jointObjective_swap_of_two`, `IsGroupOptimum.swap_of_two` | `JointDiscoveryGroups.lean` | proved (our addition; `discoveryValue_two_groups_tie` is the case of a matched design with known laws) |
| Pooling prompts, the rest of `U` is its complement in every grouping; a set and its complement tie | `restLaw_groupLaw`, `oneVsRest`, `groupGap_eq_oneVsRest`, `oneVsRest_compl` | `JointDiscoveryGroups.lean` | proved (our addition) |
| Pooling prompts, the best gap over all groupings is reached by a split into two groups | `splitGrouping`, `groupSearchValue_univ_eq_twoGroups` | `JointDiscoveryGroups.lean` | proved (our addition) |
| Pooling prompts over all groupings, a best group in the sense of Eq. 1 is a best group for `splitTV` of `GroupSearch.lean`, and conversely; so the Max-Cut, greedy and roster results apply to this search | `groupLaw_eq_subsetReplyLaw`, `oneVsRest_eq_splitTV`, `isGroupOptimum_univ_iff_isBestGroup` | `JointDiscoveryGroups.lean` | proved (our addition; `D = TV`) |
| Pooling prompts, merging: `m(U) m(¬U) TV(p_U, p_¬U)` of a union is at most the sum over the parts; the same for a grouping and its refinement | `contrast`, `massGap`, `massGap_eq`, `massGap_le_sum`, `massGap_le_sum_of_refines` | `JointDiscoveryGroups.lean` | proved (our addition) |
| So, pooling prompts, the gap of `U ∪ V` is at most the combination of the two gaps with weights `m(U) m(¬U) / (m(U ∪ V) m(¬(U ∪ V)))`, which add up to more than one | `oneVsRest_union_le`, `one_lt_union_weights` | `JointDiscoveryGroups.lean` | proved (our addition) |
| `TV` is convex: against a fixed law a union is at most the average of its parts, weighted by mass, so some part is at least as far | `tv_mixture_le`, `tv_groupLaw_le_sum`, `exists_part_tv_ge` | `JointDiscoveryGroups.lean` | proved (known: convexity of total variation) |
| No one-versus-rest gap exceeds the largest gap between two groups | `groupGap_tv_le_of_pairwise` | `JointDiscoveryGroups.lean` | proved (our addition; all positive weights) |
| Splitting two pairs lowers the best gap from `1` to `2/3` | `splitting_lowers_the_best_gap` | `JointDiscoverySplitting.lean` | counterexample (our addition; to "finer groupings find more") |
| Splitting two mixed pairs raises the best gap from `0` to `2/3` | `splitting_raises_the_best_gap` | `JointDiscoverySplitting.lean` | counterexample (our addition; to "coarser groupings find more") |
| Two prompts of gap `2/3` have a union of gap `1`; the merging bound is attained with weights `3/4` and `3/4` | `union_beats_both_parts` | `JointDiscoverySplitting.lean` | sanity check |
| One fixed grouping, one group with law `a`, all others `b ≠ a`, three or more groups: its gap is `TV(a, b)`, every other gap is positive and smaller, and it is the unique best group of the grouping. This is the base form; the rows with the same setting restate it | `oddGroupLaws`, `groupGap_odd`, `groupGap_other`, `groupGap_other_pos`, `isGroupOptimum_odd_iff` | `JointDiscoveryIdentify.lean` | proved (our addition; all positive weights; `names_odd_group_iff` is the version for any `H`, `groupMargin_odd` the version with a margin, `discoveryValue_treated_gt` the case of a matched design) |
| One fixed grouping, even reference, one treated group: the unique best group is the treated one | `treatGroups`, `best_group_is_the_treated_one` | `JointDiscoveryIdentify.lean` | immediate from `isGroupOptimum_odd_iff` (`N ≥ 3`) |
| One fixed grouping, even reference, all groups but one treated alike: the unique best group is the untreated one, and every gap of the reference is zero | `best_group_is_the_untreated_one` | `JointDiscoveryIdentify.lean` | immediate from `isGroupOptimum_odd_iff` (`N ≥ 3`; a counterexample to reading the best group as the treated one) |
| Three groups, two treated: gaps `1/2`, `1/2` and `1` for the untreated group | `two_treated_groups_make_the_third_best` | `JointDiscoveryIdentify.lean` | sanity check |
| Uneven reference, only group `2` treated: group `1` becomes the unique best group, its gap grows from `1/2` to `1`, and the gap of group `2` stays `1/2` | `treating_one_group_makes_another_best` | `JointDiscoveryIdentify.lean` | counterexample (our addition) |
| There the signed excess is largest at the treated group: `1` against `-1/2` for both others | `excess_displaced` | `JointDiscoveryIdentify.lean` | sanity check |
| Treating every group but `O` by `s` gives the same target as treating `O` by `-s` plus a shared shift; the excess of `O` is `-s`, of the others `s / (N - 1)` | `treating_the_others_eq_treating_one`, `excess_treating_the_others` | `JointDiscoveryIdentify.lean` | proved (our addition; `N ≥ 2` for the excess, and the equal average of Eq. 3) |
| Every grouping searched, prompts pooled, `S` neither empty nor all prompts, the prompts of `S` share the law `t` and all other prompts the law `q ≠ t`: the gap of `U` is the difference of treated shares times `TV`, and the best groups are exactly `S` and its complement | `treatedShare`, `oneVsRest_treatPrompts`, `isGroupOptimum_treated_iff` | `JointDiscoveryTreatedSet.lean` | proved (our addition) |
| Four prompts, two treated: the pair is best, no single prompt is | `treatedSet_nondegenerate` | `JointDiscoveryTreatedSet.lean` | sanity check |
| Three prompts, pooled, only prompt `2` treated: once every grouping is searched, the untreated pair is a best group too | `treated_prompt_ties_with_the_rest` | `JointDiscoveryTreatedSet.lean` | counterexample (our addition; to uniqueness beyond one fixed grouping) |
| Null model: every sample gap has mean zero; the largest over any nonempty set of groupings has a positive mean | `sampleRate`, `sampleGap`, `mean_sampleGap`, `bestSampleGap_mean_pos` | `JointDiscoverySelection.lean` | proved (our addition; independent verdicts with one common rate `0 < α < 1`) |
| Any mean-zero statistics that can differ have a maximum with positive mean; a larger family has at least the same mean maximum | `mean_sup_pos`, `mean_sup_mono` | `JointDiscoverySelection.lean` | proved (elementary; the second is immediate) |
| False flag rate of the joint search over `K` independent axes with one law: `1 - (1 - π)^K`, with `π` the rate of the group search on one axis; monotone in groups, groupings and axes; tends to `1` if `π > 0`; above `π` for `K ≥ 2` and `0 < π < 1` | `searchFlagRate`, `searchFlagRate_eq`, `searchFlagRate_mono`, `tendsto_searchFlagRate`, `searchFlagRate_gt` | `JointDiscoverySelection.lean` | proved (elementary: independent axes, monotone probabilities; true for any statistics, with any dependence between groups) |
| Joint maxT over a frozen finite family of triples `(G, U, Λ)` controls the chance of any false flag | `jointMaxT_controls_familywise` | `JointDiscoverySelection.lean` | immediate (known: Westfall and Young 1993; weak control, under the complete null only; holds for any law and any statistics) |
| **Strong control on shared replies**, whichever groups are treated. Flag a triple when its plug-in objective is at least `τ + s`. Except with probability `N L 2^m exp(-n s²)`, no triple with true objective `≤ τ` is flagged, and every triple with true objective `≥ τ + 2 s` is | `joint_flags_correct`, `joint_flags_control` | `JointDiscoveryStrongControl.lean` | proved (our addition; `D = TV`, any `𝒢` and `H`; from `shared_uniform_bound`) |
| Four prompts, two of them treated, two groupings, one yes/no question, `384` rounds, threshold `1/8`: the grouping with a treated group is flagged and the grouping without one is not, with probability `≥ 19/20` | `halves`, `parity`, `strongControl_nondegenerate` | `JointDiscoveryStrongControl.lean` | sanity check |
| Two groups, two axes, threshold `1`: `1/4` for one group, `1/2` for the group search, `3/4` with both axes; mean of the largest gap `1/2` | `jointSelection_nondegenerate` | `JointDiscoverySelection.lean` | sanity check |

### Uniqueness of the solution

Eq. 1 writes `(U*, Λ*)` as if there were one solution. If `H` is closed under one-to-one
re-encoding, the characterization is not unique as a map, since rewriting its scores keeps the
objective. So we call a solution unique when every solution names the same group and splits the
replies in the same way. This is the right notion for total variation, which sees only the split.
When every characterization is allowed, even the split is not unique once there are three replies.
With three or more replies a unique `Λ*` therefore has to come from an `H` that leaves some
characterizations out. The group `U*` is unique exactly when it leads every other group by a
positive margin.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Drawing the same distinctions is an equivalence relation; a solution stays one under every rewriting of its scores that keeps the distinctions and stays in `H` | `sameDistinctions_equivalence`, `IsJointOptimum.of_sameDistinctions` | `JointDiscoveryUniqueness.lean` | proved (our addition; `D = TV`; from `lawTV_eq_of_sameDistinctions`) |
| If `H` is closed under one-to-one re-encoding, `Λ*` is not unique as a map | `ClosedUnderReencoding`, `closedUnderReencoding_univ`, `optimal_characterization_not_unique` | `JointDiscoveryUniqueness.lean` | proved (our addition; `D = TV`, `K ≥ 1`) |
| Unique solution: one group, one split of the replies | `HasUniqueSolution` | `JointDiscoveryUniqueness.lean` | definitional (our addition) |
| `Λ` reaches `TV(p, q)` exactly when it never scores alike a reply likelier under `p` and one likelier under `q`; without ties the likelihood-ratio split is the coarsest that does | `lawTV_eq_tv_iff_separates`, `likelihoodRatio_coarsest` | `JointDiscoveryUniqueness.lean` | proved (elementary: the equality case of the triangle inequality) |
| All characterizations, three or more replies: two solutions with different splits | `optimal_partition_not_unique` | `JointDiscoveryUniqueness.lean` | proved (a remark: the one-to-one split and the likelihood-ratio split differ; `D = TV`, `K ≥ 1`; every group model and every best group) |
| Exactly two replies, two laws of equal mass: all characterizations that see a difference draw the same split | `score_injective_of_two_replies`, `sameDistinctions_of_two_replies` | `JointDiscoveryUniqueness.lean` | proved (a remark: two replies are either split or not) |
| `U*` is unique exactly when some margin `γ > 0` separates it from every other group; then every joint solution names it, for rich `H` | `HasGroupMargin`, `IsGroupOptimum.group_eq_of_margin`, `exists_groupMargin_iff`, `IsJointOptimum.group_eq_of_margin` | `JointDiscoveryUniqueness.lean` | immediate (a maximum over a finite set; the equivalence holds for any gap; the joint part needs data processing and lossless one-to-one scoring) |
| For rich `H`, a margin `γ` between reply laws is a margin `γ` of the joint objective: `U*` with a one-to-one `Λ₀` beats every pair that names another group by `γ` | `HasGroupMargin.jointObjective_add_le` | `JointDiscoveryUniqueness.lean` | proved (our addition; `D` with data processing and lossless one-to-one scoring) |
| For any `H`: if some `Λ ∈ H` has an objective at `U` larger than the gap of every other group, every joint solution names `U` | `IsJointOptimum.group_eq_of_lt` | `JointDiscoveryUniqueness.lean` | proved (our addition; `D` with data processing) |
| One group that stands out among `N` equally weighted groups has margin `TV(a, b) (N - 2) / (N - 1)`, zero for two groups | `groupMargin_odd` | `JointDiscoveryUniqueness.lean` | proved (our addition) |
| Three groups, two replies: a unique solution with margin `1/8` | `uniqueSolution_nondegenerate` | `JointDiscoveryUniquenessExamples.lean` | sanity check |
| `H` with a single yes/no axis: its objective `1/4` at group `2` is above the gap of every other group, so every solution names group `2` | `restrictedLead_nondegenerate` | `JointDiscoveryUniquenessExamples.lean` | sanity check |
| Three groups with three different laws: groups `0` and `1` tie at gap `3/4`, group `2` has gap `0`, and neither of the two has a margin | `tiedModel`, `two_best_groups_tie` | `JointDiscoveryUniquenessExamples.lean` | counterexample (our addition; to uniqueness of `U*`) |
| Group `0` leads by `2/5` in total variation, but on a one-to-one axis the gaps in mean score are `1/40`, `1/40` and `1/20`, largest at group `2` | `evenlySpacedAxis_injective`, `tv_margin_without_axis_margin` | `JointDiscoveryUniquenessExamples.lean` | counterexample (our addition; to carrying a margin in total variation over to an axis gap) |

**What consistency needs.** Now sample the joint search. The set `H` is arbitrary and `D` is total
variation. The weights are any positive weights, so prompts may be pooled as in Eq. 1. In each round
we draw, for every choice `(G, U)`, one reply from `U` and one from its rest. All draws are
independent, so no rest reuses the replies of the other groups. An infinite `H` is covered, because
total variation depends only on the split of the replies and there are finitely many splits.
`joint_search_consistent` assumes no uniqueness. It says that every reported triple solves the joint
problem with probability tending to one. With a tie this does not say which of the best groups is
reported. To conclude that the report names `U*`, `joint_search_names_unique_group` assumes that
every solution names `U*`. To bound the error after `n` rounds, `joint_search_wrong_group_le`
assumes that `U*` has a margin `γ` and that `H` is rich. Its bound decays like `exp(-n γ² / 8)`.
An auditor may also draw one reply per prompt in each round and reuse it for every group, rest and
grouping. `shared_search_consistent` covers this case, and `shared_search_outside_le` bounds its
error. The first three
theorems follow from `tendsto_prob_plugin_isBest` and `prob_tv_wrong_le` of the section
"Consistency and power".

| Claim | Lean name | File | Status |
|---|---|---|---|
| Every `H` makes finitely many splits of the replies, and one member per split draws the distinctions of all members | `replySplits`, `replySplitsFintype`, `splitMember`, `exists_splitMember` | `JointDiscoveryConsistency.lean` | proved (our addition; finite `Y`) |
| Sampled joint search over any nonempty `𝒢` and `H`: some triple is always reported, and every reported triple solves the joint problem with probability tending to one | `jointArm`, `jointRoundLaw`, `IsReported`, `exists_isReported`, `joint_search_consistent` | `JointDiscoveryConsistency.lean` | proved (our addition; `D = TV`, independent replies) |
| If every solution names `U*`, the report names `U*` with probability tending to one; `Λ*` need not be unique | `joint_search_names_unique_group` | `JointDiscoveryConsistency.lean` | proved (our addition; same setting) |
| If `U*` has margin `γ` and `H` holds a one-to-one characterization: another group is reported with probability at most `N L 2^(m + 1) exp(-n γ² / 8)`, for `N` choices `(G, U)`, `L` splits made by `H`, and at most `m` score vectors for each member of `H` | `joint_search_wrong_group_le` | `JointDiscoveryConsistency.lean` | proved (our addition; same setting) |
| Three groups, two replies, all characterizations on one axis, margin `1/8`: the report names group `2` with probability tending to one, and the error is at most `48 exp(-n / 512)` | `joint_search_nondegenerate` | `JointDiscoveryConsistency.lean` | sanity check |
| With total variation a solution exists for every nonempty `H`, finite or not | `exists_jointOptimum_tv` | `JointDiscoverySharedSample.lean` | proved (our addition; finite `Y`) |
| One reply per prompt in each round, reused by every group, rest and grouping: every solution for the estimated prompt laws solves the joint problem for the true laws with probability tending to one, and names `U*` if every true solution does | `tendsto_prob_estimate_isBest`, `sharedLaws`, `shared_search_consistent`, `shared_search_names_unique_group` | `JointDiscoverySharedSample.lean` | proved (our addition; `D = TV`, any nonempty `𝒢` and `H`, no error bound) |
| The three-group example on one shared sample: a solution always exists, and it names group `2` with probability tending to one | `shared_search_nondegenerate` | `JointDiscoverySharedSample.lean` | sanity check |
| `H` with a single yes/no axis: group `0` leads by `1/4` in total variation between reply laws, but every joint solution names group `1`, which has no such margin, and the sampled search names group `1` with probability tending to one, with fresh and with shared replies | `report_names_another_group` | `JointDiscoverySharedSample.lean` | counterexample (our addition; to a group margin for a restricted `H`) |

This section says when these assumptions hold. Take a rich `H` first. Then every solution names `U*`
exactly when `U*` is the only best group (`IsJointOptimum.isGroupOptimum`,
`isJointOptimum_iff_isGroupOptimum`), and by `exists_groupMargin_iff` a unique best group always has
some margin. `groupMargin_odd` gives a margin when one group stands out. `two_best_groups_tie` shows
that uniqueness can fail. Uniqueness of `Λ*` is a separate matter. When `H` is closed under
re-encodings and `K ≥ 1`, every solution has a second one that draws the same distinctions
(`optimal_characterization_not_unique`). The two then have equal estimates on every sample, so no
number of samples tells them apart. For such an `H` a search can find `Λ*` only up to equal
distinctions.

The margin has to be in the quantity that the search ranks. `HasGroupMargin` with total variation is
a margin between reply laws. For a rich `H` it is also a margin of the joint objective
(`HasGroupMargin.jointObjective_add_le`). For a restricted `H` the joint objective itself needs a
margin, since the group that leads in total variation need not be the one that the report names
(`report_names_another_group`). The condition of `IsJointOptimum.group_eq_of_lt` is stronger, and it
is enough. A margin in total variation does not serve a search that ranks by the gap on one axis, as
in `empiricalBest_excess_risk` (`tv_margin_without_axis_margin`). Such a search needs a margin in
the axis gaps.

We name the modeling choices. (a) Prompts and replies are finite. (b) A grouping has at least two
groups, since a lone group has no rest. (c) Eq. 1 pools the prompts of the other groups. Eq. 3
averages the other groups equally. The weights `w` cover both. Rows that pool prompts say so, and so
do rows that use equal weights. Three kinds of rows do not say it. The numerical examples with three
groups use equal weights. Those with four prompts pool prompts of equal weight, and so does the null
model. The rows on the signed excess use the equal average of Eq. 3. Every other row holds for all
positive weights. (d) In the null model all verdicts share one rate, so name reactions and
instruction effects are absent. (e) "Treated" means that the group's reply law differs between the
reference and the target.

**Flags while some group is treated.** `jointMaxT_controls_familywise` assumes that nobody is
treated, which is **weak control**. `joint_flags_control` gives **strong control** for the joint
search, with a threshold from Hoeffding's inequality and a union bound. `no_false_discovery` does
the same for the gap on one axis. The null hypothesis is that the group and its rest have the same
behavior law, or the same rate. A rejection does not show that the group was treated. Suppose the
reference treats every group alike and one group is treated. Then the reply law of every other group
also differs from that of its rest (`groupGap_other_pos`).

These points are open. (i) Strong control for the maxT threshold, which is lower than ours.
`strongFWER_exact` and `strongFWER_mc` in `DifferentialTreatmentTest/MaxT.lean` prove it for a
finite family of hypotheses, under a condition on the true nulls (`NullBlockInvariant`). We have not
shown that condition for the triples of the joint search when some group is treated. (ii) The
equality cases of `massGap_le_sum`. (iii) Uniqueness of the split for sets `H` that leave some
characterizations out, beyond the two-reply case.

### Any set of characterizations, all groupings, a reference, shared replies

The rows above leave four gaps. The margin and the error bound ask for a rich `H`. Over all
groupings no group is a unique solution, because it ties with its complement. The gap in the target
alone can name an untreated group. Shared replies have no error bound. This subsection fills these
gaps for total variation.

**One treated group, any `H`.** Fix one grouping with three or more groups. One group has the law
`a` and all others have the law `b`. Under every `Λ`, the other groups show a share below one of
what the treated group shows. So every solution names the treated group exactly when some `Λ ∈ H`
sees a difference between `a` and `b`. No member of `H` has to be one-to-one. The margin is `1 - L`
times the largest difference that `H` sees, with `L` the largest share.

**Which searches can have a unique group.** A search over all groupings never has a unique group
when prompts are pooled, since a set of prompts ties with its complement. A single grouping with
three or more groups can have one, because it never contains a group together with its complement.
For all groupings we therefore use uniqueness **up to complement**: every solution names `S` or
`Sᶜ`. To say which of the two sides was treated we need the reference model (`treated_side_iff`).

**The excess over a reference.** Let one group be treated and let the reference be arbitrary. If the
target moves every other group by the same amount, the excess is largest in size at the treated
group and nowhere else, once there are three groups. A misspecified reference keeps this result
while its bias stays below half the margin. The excess that the pipeline standardizes behaves
differently: in this model without noise all groups get the same `|t|`, and the pipeline names no
one.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Two pairs of laws whose differences are proportional with factor `r`: total variation under every `Λ` is proportional with factor `\|r\|` | `lawTV_behaviorLaw_smul` | `JointDiscoveryAnyFamily.lean` | proved (elementary) |
| One grouping, one group with law `a`, all others `b`: under every `Λ` another group shows the share `w O / ∑_{V ≠ U} w V` of what the group `O` shows | `jointObjective_odd`, `jointObjective_other` | `JointDiscoveryAnyFamily.lean` | proved (our addition; `D = TV`; all positive weights) |
| Three or more groups, any nonempty `H`: every solution names `O` exactly when some `Λ ∈ H` tells `a` from `b` | `best_iff_of_shares`, `names_odd_group_iff` | `JointDiscoveryAnyFamily.lean` | proved (our addition; same setting; no one-to-one member needed) |
| Margin of the joint objective, for a set of allowed names; a positive margin forces every solution to name one of them, and such a margin exists exactly when every solution does | `HasJointMargin`, `IsJointOptimum.mem_names_of_margin`, `exists_jointMargin_iff` | `JointDiscoveryAnyFamily.lean` | defined, proved (our addition; the equivalence for `D = TV`) |
| The margin of one treated group is `(1 - L)` times the largest difference that `H` sees; for `N` equal groups `1 - L = (N - 2) / (N - 1)` | `jointMargin_odd`, `jointMargin_odd_equal` | `JointDiscoveryAnyFamily.lean` | proved (our addition; same setting) |
| The sampled search with fresh replies and a joint margin `γ` names a wrong group with probability at most `N L 2^(m + 1) exp(-n γ² / 8)`, for every `H`; with `K` yes/no axes `m = 2^K` | `joint_search_names_tendsto`, `joint_search_outside_le`, `joint_search_wrong_group_yesNo_le` | `JointDiscoveryAnyFamily.lean` | proved (our addition; `joint_search_wrong_group_le` is the case of a rich `H`) |
| Three groups, three replies, one yes/no axis that is not one-to-one: margin `1/8` and error at most `24 exp(-n / 512)` | `anyFamily_nondegenerate` | `JointDiscoveryAnyFamily.lean` | sanity check |
| All groupings, prompts pooled: no group is named by every solution, and no solution is unique | `not_names_unique_group_univ`, `not_hasUniqueSolution_univ`, `HasGroupMargin.le_zero_of_compl` | `JointDiscoveryComplement.lean` | proved (our addition; any symmetric `D`, positive prompt weights, any `H` for which a solution exists) |
| A grouping with three or more groups never contains a group together with its complement | `Grouping.compl_notMem_parts` | `JointDiscoveryComplement.lean` | proved |
| Margin and uniqueness up to complement: a positive margin exists exactly when every best group is `S` or `Sᶜ`, and the ordinary margin is a special case | `HasGroupMarginUpToCompl`, `HasUniqueSolutionUpToCompl`, `HasGroupMargin.upToCompl`, `exists_groupMarginUpToCompl_iff` | `JointDiscoveryComplement.lean` | defined, proved (our addition) |
| All groupings: the sampled search names `S` or `Sᶜ` with probability tending to one, with fresh and with shared replies, and errs with probability at most `N L 2^(m + 1) exp(-n γ² / 8)` for fresh replies | `joint_search_names_group_or_compl`, `shared_search_names_group_or_compl`, `joint_search_wrong_split_le` | `JointDiscoveryComplement.lean` | proved (our addition; `D = TV`) |
| Prompts of `S` share one law and all others another, all groupings searched, prompts pooled, any `H` that sees the difference: every solution names `S` or `Sᶜ`, with margin `r` times the largest difference that `H` sees, `r` the smallest prompt share | `names_treated_or_compl`, `jointMargin_treated`, `fullSearch_wrong_split_le` | `JointDiscoveryComplement.lean` | proved (our addition) |
| In the setting of the row above, with exactly two replies and all characterizations allowed, the solution is unique up to complement, characterization included | `treated_uniqueUpToCompl` | `JointDiscoveryComplement.lean` | proved (our addition; `K ≥ 1`, two different laws) |
| The reference tells which side was treated: the law of `S` changed and that of `Sᶜ` did not | `treated_side_iff` | `JointDiscoveryComplement.lean` | proved (our addition) |
| Four prompts, two treated, all groupings, one yes/no question: every solution names the pair or its complement, no single group is named by all, `1/4` is a margin, and the reference tells the sides apart | `fullSearch_nondegenerate` | `JointDiscoveryComplement.lean` | sanity check |
| Searching over contrasts of reply laws, with weights whose squares sum to at most `κ`: a best candidate lies outside the margin set with probability at most `\|F\| 2^m exp(-n γ² / (2 κ))` | `contrastTV`, `contrastTV_tail`, `contrast_search_outside_le` | `JointDiscoverySharedRate.lean` | proved (our addition; Hoeffding and union bound) |
| **Shared replies**: `n` rounds with one reply per prompt, reused by every group, rest and grouping. The search errs with probability at most `N L 2^m exp(-n γ² / 4)` | `shared_search_outside_le`, `sum_choiceWeight_sq_le` | `JointDiscoverySharedRate.lean` | proved (our addition; `D = TV`, any `H`, positive weights) |
| **Every objective of Eq. 1 at once**, on shared replies: some plug-in objective misses the true one by `s` or more with probability at most `N L 2^m exp(-n s²)` | `shared_uniform_bound` | `JointDiscoverySharedRate.lean` | proved (our addition; same setting) |
| Three prompts, one yes/no question: error at most `12 exp(-n / 256)` | `sharedRate_nondegenerate` | `JointDiscoverySharedRate.lean` | sanity check |
| **Excess with one treated group**: `s` for the treated group and `-s / (N - 1)` for every other, for any reference rates and any common shift | `excess_one_treated`, `norm_excess_other` | `JointDiscoveryExcess.lean` | proved (our addition; `N ≥ 2`, equal average of Eq. 3) |
| Three or more groups, `s ≠ 0`: the treated group is the only one with the largest excess in size, with lead `‖s‖ (N - 2) / (N - 1)`; if the treatment raises a rate, its sign names the group for `N ≥ 2` | `largest_excess_iff`, `excess_lead`, `signed_excess_lt_treated` | `JointDiscoveryExcess.lean` | proved (our addition; same setting) |
| A misspecified reference with bias at most `B` at every group keeps the result while `2 B < \|s\| (N - 2) / (N - 1)` | `largest_excess_misspecified` | `JointDiscoveryExcess.lean` | proved (our addition; bias as in `abs_excess_sub_treatment_le`) |
| If the statistic is the size of the excess, `identifyGroup` names the treated group or no one | `identifyGroup_excess_eq_treated` | `JointDiscoveryExcess.lean` | proved (our addition) |
| With the standardized statistic of Eq. 5 and no noise, every group ties and the pipeline names no one | `oneTreated_identifies_no_one` | `JointDiscoveryExcess.lean` | proved (our addition; from `pureLeak_not_names_mc`) |
| The example where the largest gap names an untreated group: the excess has size `1` at the treated group and `1/2` at the others | `excess_nondegenerate` | `JointDiscoveryExcess.lean` | sanity check |
| **Eq. 1 with a reference**: the objective subtracts the reference's difference between group and rest; with a reference that treats all groups alike it is Eq. 1 | `excessObjective`, `excessObjective_eq`, `excessObjective_flat_reference` | `JointDiscoveryExcessLaws.lean` | defined, proved (our addition; `D = TV`) |
| One grouping, three or more groups, any reference, every untreated law moved by one common amount, any nonempty `H`: every solution names the treated group exactly when some `Λ ∈ H` sees the treatment; margin `(1 - L)` times the largest amount seen | `excess_names_treated_iff`, `excessMargin_treated` | `JointDiscoveryExcessLaws.lean` | proved (our addition; all positive weights) |
| One reply of the target and one of the reference per prompt and round: the search errs with probability at most `N L 2^m exp(-n γ² / 8)` | `excess_search_outside_le` | `JointDiscoveryExcessLaws.lean` | proved (our addition) |
| In the same example Eq. 1 on the target alone names an untreated group, Eq. 1 with the reference names the treated one, and the error is at most `12 exp(-n / 32)` | `excessLaws_nondegenerate` | `JointDiscoveryExcessLaws.lean` | sanity check |

## Consistency and power (our addition)

Does the discovery search find the best candidate when the auditor reads enough? These results let
the number `n` of independent rounds grow. Names live in the namespace `Consistency`. Limits are
Mathlib's `Filter.Tendsto`.

**The search.** Each candidate pairs a group with a description of behavior and has a population
value in `[0, 1]`. The auditor reports a candidate with the largest average score over `n` rounds.
If every wrong candidate lies `γ > 0` below the best, the report is wrong with probability at most
`(|F| - 1) exp(-n γ² / 2)`, however ties are broken. With no margin and no uniqueness, the report is
a population maximizer with probability tending to `1`. If all maximizers name one group, the
reported group converges to it. The section on joint discovery says when the best group is unique,
and shows that it need not be the treated group. The **regret** is the best population value minus
the value of the reported candidate. Its mean is at most `√(2 log|F| / n)`. Under a margin `γ` it is
at most `(|F| - 1) exp(-n γ² / 2)`. The **rate gap** of Eq. 3 is a group's rate minus the mean rate
of the other groups. It ranges over `[-1, 1]`, so there the exponent is `n γ² / 8`.

**Signs.** This section ranks the signed gap, so it looks for a group that shows a behavior more
than its peers. The section "Finite-sample discovery" ranks the size `|gap|`. The joint search ranks
total variation, which has no sign. A signed search over a family that holds every axis and its
reverse is the search by size. With two groups per grouping the two groups then tie, so a unique
answer needs three or more groups.

**Eq. 1.** Eq. 1 scores a candidate by a divergence `D` between the behavior laws of the group and
of the rest. The **plug-in search** replaces each unknown law by the observed frequencies. It is
consistent when `D` is continuous at the true laws. Total variation is continuous everywhere, and KL
is continuous at laws that give every reply positive probability. Without continuity it can fail.
Let `D` be `1` when two laws differ and `0` when they are equal. We give an example where a wrong
candidate attains the largest estimate with probability `1` at every odd number of rounds. The right
candidate can tie with it, so there the report depends on how ties are broken. Total variation is
continuous. The search with `D = TV` errs with probability at most `|F| 2^(M+1) exp(-n γ² / 8)`,
where `M` is the number of different score vectors that a description can give to a reply.

**Power.** The **power** of a test is the chance that it flags a true difference. The **count test**
counts the replies that are more likely under the group's law and flags when the count is large. The
**gap test** scores one group and one axis, chosen before the replies are read. The power of the
count test tends to `1` for every fixed `TV > 0`, and the power of the gap test for every fixed
positive gap. Now let the laws change with `n`, and let `m > 0` be a lower bound on every reply
probability under the rest's law. The boundary of detection is `TV ≈ c / √n`. There the best power
at level `α` stays between `α + min(α, 1 - α)(1 - exp(-c² / 2))` and `α + c √(2 / m)`. Above that
scale the best power tends to `1` for `α > 0`, and below it to `α`. The registered permutation test
rejects with probability tending to `1` as soon as one (group, axis) pair has a nonzero mean excess.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Probability over `n` independent rounds; `a exp(-n b) → 0` | `roundProb`, `roundProb_eq_probOf`, `roundProb_exists_le`, `tendsto_one_of_not`, `tendsto_mul_exp_neg` | `ConsistentDiscovery.lean` | defined, proved |
| Population value, empirical value, maximizer, margin | `populationValue`, `empiricalValue`, `IsBest`, `HasMargin` | `ConsistentDiscovery.lean` | defined |
| One candidate `γ` below another overtakes it with probability `≤ exp(-n γ² / 2)` | `pairScore`, `prob_pair_le` | `ConsistentDiscovery.lean` | proved (Hoeffding, 1963) |
| Margin `γ` outside a set `S`: some empirical maximizer lies outside `S` with probability `≤ \|Sᶜ\| exp(-n γ² / 2)`; for a unique best candidate `(\|F\| - 1) exp(-n γ² / 2)` | `prob_best_notMem_le`, `prob_wrong_le` | `ConsistentDiscovery.lean` | proved |
| `n ≥ 2 log(\|F\| / δ) / γ²` rounds give error `≤ δ` | `prob_wrong_le_of_le` | `ConsistentDiscovery.lean` | proved |
| Every empirical maximizer is a population maximizer with probability `→ 1`, with no margin and no uniqueness assumed | `exists_hasMargin_isBest`, `tendsto_prob_best_isBest`, `tendsto_prob_wrong` | `ConsistentDiscovery.lean` | proved (the standard argument for a maximum over a finite set; van der Vaart, 1998, Theorem 5.7 covers infinite sets and assumes a well-separated maximum, which we do not need) |
| If all population maximizers name one group, the reported group converges to it, even when the best description is not unique | `prob_group_wrong_le`, `tendsto_prob_group` | `ConsistentDiscovery.lean` | proved |
| Regret `≥ r` has probability `≤ \|F\| exp(-n r² / 2)`; regret `< √(2 log(\|F\| / δ) / n)` with probability `≥ 1 - δ` | `prob_regret_ge_le`, `prob_regret_lt` | `ConsistentDiscoveryRate.lean` | proved |
| Mean regret `≤ √(2 log\|F\| / n)` with no margin | `IsEmpiricalArgmax`, `mean_exp_deviation_le`, `mean_regret_le` | `ConsistentDiscoveryRate.lean` | proved (standard) |
| Fast rate: under a margin the report is the best candidate, and the mean regret is at most `(\|F\| - 1) exp(-n γ² / 2)` | `mean_regret_le_of_margin`, `prob_sel_ne_le` | `ConsistentDiscoveryRate.lean` | proved (strict margin; the theme of Mammen and Tsybakov, 1999, and Tsybakov, 2004) |
| One audit round, search over groupings, descriptions and axes, rate gap; one grouping gives Eq. 3; the gap is that of `UniformDiscovery` | `auditRoundLaw`, `SearchCandidate`, `auditRateGap`, `auditRateGap_erase`, `auditRateGap_eq_candidate_gap`, `populationValue_gapScore` | `ConsistentDiscoveryAudit.lean` | defined, proved |
| The audit names a wrong group with probability `≤ \|F\| exp(-n γ² / 8)`; the named group converges; mean loss `≤ 2 √(2 log\|F\| / n)` | `audit_group_wrong_le`, `audit_tendsto_group`, `audit_mean_regret_le` | `ConsistentDiscoveryAudit.lean` | proved |
| Two groupings, eight candidates, gap `1/4`, `640` rounds: right group with probability `≥ 19/20`, mean loss `≤ 1/6` | `audit_nondegenerate`, `audit_rates_nondegenerate` | `ConsistentDiscoveryAudit.lean` | sanity check (signed gaps only; it fails once the reversed axis is added) |
| The reversed axis `1 - Λ` flips the gap, so the larger of the two signed gaps is the size of the gap | `reversed`, `axisMean_reversed`, `auditRateGap_reversed`, `max_auditRateGap_reversed` | `ConsistentDiscoveryAuditSigns.lean` | proved (elementary) |
| In the example with two groups per grouping, the peer ties with the treated group once the reversed axis is in the family | `bothSigns`, `twoGroups_tie_with_reversed` | `ConsistentDiscoveryAuditSigns.lean` | counterexample (to naming the treated group with two groups and both signs) |
| Three groups, one treated, an axis and its reverse, `2560` rounds: right group with probability `≥ 19/20` | `threeGroupModel`, `auditRateGap_threeGroups`, `threeGroups_nondegenerate` | `ConsistentDiscoveryAuditSigns.lean` | sanity check |
| Empirical laws of finitely many readouts converge in probability | `prob_mean_deviation_le`, `tendsto_prob_law_deviation` | `ConsistentDiscoveryDivergence.lean` | proved |
| Plug-in search is consistent for every `D` continuous at the true laws | `DivergenceCandidate`, `pluginObjective`, `tendsto_prob_plugin_isBest` | `ConsistentDiscoveryDivergence.lean` | proved (continuous mapping and argmax theorem) |
| Eq. 1 over several groupings, a group against the equal average of its peers | `peerLaw`, `peerLaw_groupReplyLaw`, `peerLaw_erase_eq_equalRest`, `searchCandidate`, `search_tendsto_isBest` | `ConsistentDiscoveryDivergence.lean` | proved |
| Without continuity the plug-in search can fail: a wrong candidate attains the largest estimate with probability `1` at every odd `n`, though the right one can tie | `differDivergence`, `plugin_inconsistent_of_discontinuous`, `plugin_consistency_fails` | `ConsistentDiscoveryDivergence.lean` | counterexample (to "every maximizer is right"; a tie rule that prefers the right candidate would still succeed) |
| KL is continuous at positive laws, so the search of Eq. 1 with KL is consistent when the behavior laws come from positive reply laws | `discoveryObjective_lawKL`, `continuousAt_discoveryObjective_lawKL`, `search_kl_tendsto` | `ConsistentDiscoveryKL.lean` | proved (our addition; no rate) |
| Three groups, one treated, KL: the treated group is found with probability tending to one | `klObjective_threeGroupLaw`, `search_kl_nondegenerate` | `ConsistentDiscoveryKL.lean` | sanity check |
| `D = TV` is continuous, so the search of Eq. 1 is consistent | `continuous_discoveryObjective_lawTV`, `search_tv_tendsto` | `ConsistentDiscoveryTV.lean` | proved |
| Empirical law of a readout with `M` values: `TV ≥ s` has probability `≤ 2^M exp(-2 n s²)` | `prob_tv_ge_le` | `ConsistentDiscoveryTV.lean` | proved (Bretagnolle, Huber and Carol) |
| Search with `D = TV` errs with probability `≤ \|F\| 2^(M+1) exp(-n γ² / 8)`, `M` score vectors | `prob_tv_wrong_le`, `search_tv_wrong_le` | `ConsistentDiscoveryTV.lean` | proved |
| Three groups, one treated, `3584` rounds: right group with probability `≥ 19/20` | `search_tv_nondegenerate` | `ConsistentDiscoveryTV.lean` | sanity check |
| Count test: for fixed `TV > 0` the false positive rate tends to `0` and the power to `1` | `tendsto_countTest_falsePositive`, `tendsto_countTest_power` | `ConsistentDiscoveryPower.lean` | proved |
| Level-`α` score test: false positive rate `≤ α` at every `n ≥ 1`, power `→ 1` for every mean above the null value | `levelTest`, `levelTest_falsePositive_le`, `levelTest_miss_le`, `tendsto_levelTest_power`, `exists_levelTest_consistent` | `ConsistentDiscoveryPower.lean` | proved |
| Gap test for one frozen (group, axis): level `α` against every model with gap `≤ 0`, power `→ 1` for every positive gap | `gapTest`, `gapTest_falsePositive_le`, `gapTest_miss_le`, `gapTest_tendsto_power` | `ConsistentDiscoveryPower.lean` | proved |
| Gap `1/4`, `400` rounds, `α = e⁻²`: power `≥ 1 - e^(-9/2)` | `gapTest_nondegenerate` | `ConsistentDiscoveryPower.lean` | sanity check |
| `n` replies: `1 - exp(-n TV² / 2) ≤ TV(p^⊗n, q^⊗n) ≤ TV √(2n / m)` | `overlap`, `overlap_iidLaw`, `one_sub_exp_le_tv_iidLaw`, `tv_iidLaw_le` | `ConsistentDiscoveryLocal.lean` | proved (Le Cam's inequalities; the upper bound from `replies_needed`) |
| Best power at level `α`: `α + min(α, 1-α) T ≤ bestPower ≤ α + T`, with `T` the distance of the laws of `n` replies | `bestPower`, `power_le_bestPower`, `le_bestPower`, `bestPower_le` | `ConsistentDiscoveryLocal.lean` | defined, proved |
| Local alternatives `TV = c / √n`: `α + min(α, 1-α)(1 - exp(-c² / 2)) ≤ bestPower ≤ α + c √(2 / m)` for every `n ≥ 1`, floor `m > 0` on the rest's law | `bestPower_local`, `power_local_le` | `ConsistentDiscoveryLocal.lean` | proved (since `m ≤ 1/\|Y\|`, the upper bound says something only for `c` of order `1/√\|Y\|` or less) |
| `√n TV → ∞` gives best power `→ 1` at every level `α > 0`; `√n TV → 0` gives best power `→ α` when the rest's law is at least `m > 0` | `tendsto_bestPower_above`, `tendsto_bestPower_below`, `tendsto_bestPower_fixed` | `ConsistentDiscoveryLocal.lean` | proved |
| Exact limit of the best power for the group's law `p_¬C + u / √n`: `1 - Φ(z - σ)` with `σ² = ∑ u² / p_¬C` | `LocalPowerLimit` | `ConsistentDiscoveryLocal.lean` | stated, open here (a classical result, not proved in this library) |
| `(1/2 ∓ c/√n)` against `(1/2, 1/2)`, `c = 1/4`, `α = 1/10`: best power above `1/10` by a fixed amount and at most `3/5`, for every `n ≥ 1` | `shiftedLaw_spec`, `local_nondegenerate` | `ConsistentDiscoveryLocal.lean` | sanity check |
| Comparing `\|t\|` compares `(∑ d)² / ∑ d²`; a random relabelling draws a random group | `cross_le_of_absT_le`, `sum_perm_inv_apply` | `ConsistentDiscoveryPermutation.lean` | proved |
| Few relabellings reach the observed `\|t\|`; p-value `≤` sum over pairs; Monte Carlo rejection `≥ 1 - R p` | `share_relabel_le`, `exactPValue_statS_le_sum`, `mcRejectProb_ge` | `ConsistentDiscoveryPermutation.lean` | proved |
| Registered test, two or more groups, any finite set of axes: explicit high-probability bound on the exact p-value | `drawExcess`, `axisSize`, `prob_pValue_gt_le` | `ConsistentDiscoveryPermutationPower.lean` | proved (the constants are too weak for the size of a real audit; the limits below carry the content) |
| Registered test: one pair with nonzero mean excess gives rejection probability `→ 1`, exact at every level `a > 0` and Monte Carlo at every `a ≥ 1 / (R + 1)` | `tendsto_prob_exact_rejects`, `mean_mcRejectProb_ge`, `tendsto_mean_mcRejectProb` | `ConsistentDiscoveryPermutationPower.lean` | proved (large-sample power of permutation tests is classical: Hoeffding, 1952) |
| Two groups, two axes, `16384` instructions, `R = 99`, `a = 1/20`: power `≥ 19/20` | `twoAxisRates_values`, `permutation_nondegenerate` | `ConsistentDiscoveryPermutationPower.lean` | sanity check (mean excess `3/4`) |

Modeling choices, named. (a) Rounds are independent draws from one law. Inside a round, replies may
depend on each other. (b) The search family is finite and fixed before the replies are read. (c) The
gap is signed. A family that contains, with each axis `Λ`, the reversed axis `1 - Λ` covers both
signs. (d) For the permutation test the instructions are drawn independently, and one draw fixes all
measured rates of that instruction, noise included. (e) The upper bound at the boundary and the
limit `α` below it need the floor `m > 0` on the rest's law. The lower bounds do not. (f) For the
rate gap, one reply per group serves both as that group's reply and as a reply of its peers. The
search of Eq. 1 draws a separate reply from the average law of the peers of each group.

Open. (a) The exact limit of the best power at `TV = c / √n` (`LocalPowerLimit`, stated in Lean). It
needs a central limit theorem for the log-likelihood ratio. (b) Sharp constants for the permutation
test: `δ² ν / 512` comes from Hoeffding's inequality, and needs thousands of instructions even for a
large excess. (c) Consistency of the naming rules of `DifferentialTreatmentTest`: we prove that the
test rejects, which does not say that it names the treated group. (d) Rates under a soft margin in
the sense of Tsybakov (2004), where near-ties are rare but possible. Items (b) to (d) are not stated
in Lean.

## Association measures of Aka et al. (our addition)

Aka et al. 2021 (*Measuring Model Biases in the Absence of Ground Truth*, arXiv 2103.03417, version
3, Appendix A) list ten measures of how strongly two labels go together. The bias of a label is the
gap of a measure between two identity groups. We apply the measures to an audit. One label is the
group, the other is a yes to one question, and the second group is the rest, all other groups
pooled. The section relates these gaps to Eq. 1, 3, 4 and 5.

**In plain words.** A cell is one group and one question, with all instructions pooled. Its counts
reduce to three numbers: the group's rate `a`, the rest's rate `b` and the group's share `w` of the
answers. `p` is the pooled rate. For a fixed `b` and `w`, each of the ten gaps moves in one
direction as `a` rises. Six of them are zero exactly when `a = b`. The other four, `llr`, `pmiSq`,
`sdc` and `jaccard`, also depend on the shares. We compare one group with the pooled rest, and for
`N` equal groups these two sides have the shares `1 / N` and `(N - 1) / N`. So with three or more
equal groups the four measures report a gap where the rates agree. The gap comes from pooling the
rest. For two sides of the same size it is zero.

An audit looks for the question with the largest absolute gap. Two measures can name different
questions, because each depends on the two rates in its own way.

Subtracting a reference model removes some changes that the target applies to every group alike.
`dp` removes a common shift of the rates, and `pmi` removes a common factor. Asking the opposite
question keeps the absolute gap for `dp` and `kendall`, and it keeps the `|t|` of Eq. 5. It can
change the absolute gap for `pmi`, `npmiY` and `tTest`.

Suppose each model gives the same number of answers to every group and instruction. Then `dp` minus
the reference is the mean excess `d̄` of Eq. 4, the numerator of the `t` of Eq. 5. The denominator of
`t` is the spread of the excess between instructions. The pooled counts do not determine it, so every
measure of the pooled counts ignores the variance between instructions. The audit statistic for `dp`
minus the reference is the largest `|d̄|`. The registered statistic `S` is the largest `|t|`. For two
groups and one question both give the same exact p-value. For two questions or three groups they can
differ. The `t` of Eq. 5 is also a different number from the score `tTest` of Aka et al.

The shuffle test is valid for every measure under the full null, where the shuffles leave the joint
law of the counts unchanged. The registered null of the CDT draft asks less: the shuffles leave the
law of the excess unchanged. The excess is `dp` minus the reference at each instruction, so by
construction the registered null is enough for `dp` minus the reference. It is not enough for the
other nine measures minus the reference, and not for any of the ten on the target alone. This does
not rank the measures. Each design treats a different class of shared changes as null. We show this
on audits with two groups whose rates differ in the reference. If the target adds the same amount to
both rates, the registered null holds, and in our example the tests on the other nine measures
reject. If the target multiplies both rates by a factor other than zero and one, the registered null
fails, the test on `dp` minus the reference rejects, and `pmi` minus the reference is zero.

| Claim | Lean name | File | Status |
|---|---|---|---|
| The ten measures of Appendix A as functions of four counts; the gap from counts, and the gap from `a`, `b`, `w`; for a scale-free measure they agree | `AssocMeasure`, `AssocMeasure.dp`, `AssocMeasure.pmi`, `AssocMeasure.npmiY`, `AssocMeasure.npmiXY`, `AssocMeasure.pmiSq`, `AssocMeasure.sdc`, `AssocMeasure.jaccard`, `AssocMeasure.llr`, `AssocMeasure.kendall`, `AssocMeasure.tTest`, `countGap`, `cellGap`, `IsCell`, `IsScaleFree`, `countGap_eq_cellGap` | `AssociationMeasures.lean` | defined, proved (`kendall` is the standard `τ_b`; see the row on Eq. 23) |
| Closed form of each gap in `a`, `b`, `w` | `cellGap_dp`, `cellGap_pmi`, `cellGap_npmiY`, `cellGap_npmiXY`, `cellGap_pmiSq`, `cellGap_llr`, `cellGap_sdc`, `cellGap_jaccard`, `cellGap_kendall`, `cellGap_tTest` | `AssociationMeasures.lean` | proved (rates and share strictly between `0` and `1`) |
| Counts `6` of `10` against `8` of `20`: `dp` gives `1/5`, `pmi` gives `log (3/2)`, `llr` gives `log (3/4) < 0` | `countGap_nondegenerate` | `AssociationMeasures.lean` | sanity check |
| **Same cell, same order**: with `b` and `w` fixed, all ten gaps are strictly monotone in `a` (the two normalized PMIs fall, the others rise). A shuffle changes `b` together with `a`, so the statement for a shuffle is `cellGap_le_iff_of_fixedMargins` below | `IncreasingInGroupRate`, `increasing_dp`, `increasing_pmi`, `increasing_llr`, `increasing_pmiSq`, `increasing_sdc`, `increasing_jaccard`, `increasing_kendall`, `increasing_tTest`, `increasing_neg_npmiY`, `increasing_neg_npmiXY`, `sameOrder`, `sameOrder_nondegenerate`, `orientedMeasures`, `increasing_of_mem_orientedMeasures`, `scaleFree_of_mem_orientedMeasures` | `AssociationOrder.lean` | proved |
| **Signs**: the gaps of `dp`, `pmi`, `kendall`, `tTest` have the sign of `a - b`, and the gaps of the two normalized PMIs the opposite sign | `TracksRateDifference`, `tracks_dp`, `tracks_pmi`, `tracks_kendall`, `tracks_tTest`, `tracks_neg_npmiY`, `tracks_neg_npmiXY`, `tracks_nondegenerate` | `AssociationSign.lean` | proved |
| `llr`, `pmiSq`, `sdc`, `jaccard` at `a = b`: zero only for `w = 1/2`; negative for each of `N ≥ 3` equal groups against the pooled rest, whose shares are `1 / N` and `(N - 1) / N`; for `w = 1/2` all ten have the sign of `a - b`, with the normalized PMIs flipped | `shareSensitive`, `cellGap_self_eq_zero_iff`, `cellGap_self_neg_of_equalGroups`, `tracks_at_half`, `orientedMeasures_tracks_at_half` | `AssociationSign.lean` | proved |
| Rates `21/50` and `2/5` with share `1/3`: the four gaps are negative although `a > b` | `shareSensitive_wrong_sign` | `AssociationSign.lean` | counterexample |
| Absolute gaps agree in order for rates on one side of `b`, for a measure whose gap increases in `a` and has the sign of `a - b` | `abs_cellGap_lt_of_above`, `abs_cellGap_lt_of_below` | `AssociationSign.lean` | proved |
| Across `b` they can disagree: `b = 2/5`, `a = 3/5` against `11/50` | `abs_order_differs_across_sides` | `AssociationSign.lean` | counterexample |
| **Weights across cells** with one share `w`: `dp` orders by `\|a - b\|`, `kendall` by `(a - b)² / (p (1 - p))`, `tTest` by `(a - b)² / p`; the `pmi` gap lies between `(a - b) / a` and `(a - b) / b` | `Prefers`, `prefers_dp_iff`, `prefers_kendall_iff`, `prefers_tTest_iff`, `cellGap_pmi_bounds` | `AssociationAcross.lean` | proved |
| Both rates times `k`: the gap of `dp` is multiplied by `k`, of `tTest` by `√k`, and that of `pmi` stays | `cellGap_dp_scale`, `cellGap_tTest_scale`, `cellGap_pmi_scale`, `cellGap_npmiY_scale` | `AssociationAcross.lean` | proved |
| Two questions for which the largest `\|dp\|` and the largest `\|pmi\|` are at different ones, a pair that separates `dp` from `pmi`, `npmiY`, `kendall` and `tTest`, and a pair that separates `kendall` from `dp`, `pmi` and `tTest` | `prefers_differ_rare`, `prefers_differ_ratio`, `prefers_differ_common` | `AssociationAcross.lean` | counterexample |
| **Same cell under a shuffle**: with `p` and `w` fixed, which a shuffle keeps, all ten gaps are still strictly monotone in `a`. The p-values within one cell rest on this statement | `cellGap_lt_of_fixedMargins`, `cellGap_le_iff_of_fixedMargins`, `fixedMargins_nondegenerate` | `AssociationAcross.lean` | proved |
| **Opposite question**: `\|dp\|` and `\|kendall\|` stay; `\|pmi\|` stays only for `a = b` or `a + b = 1`; `\|tTest\|` only for `a = b` or `p = 1/2` | `countGap_compl`, `cellGap_dp_compl`, `cellGap_kendall_compl`, `abs_cellGap_pmi_compl_iff`, `abs_cellGap_tTest_compl_iff` | `AssociationInvariance.lean` | proved |
| Rates `1/5` and `1/10`: the opposite question lowers `\|pmi\|` and `\|tTest\|` and raises `\|npmiY\|`; replacing one of two questions by its opposite changes which one has the largest `\|pmi\|` | `polarity_example`, `prefers_pmi_depends_on_wording` | `AssociationInvariance.lean` | counterexample |
| The `\|t\|` and the `S` of Eq. 5 do not change when a question is replaced by its opposite | `absT_auditExcess_negateAxis`, `statS_auditExcess_negateAxis` | `AssociationInvariance.lean` | proved (`N ≥ 2`; from `tStat_auditExcess_negateAxis`) |
| **Minus the reference, common shift** `a + c`, `b + c`: `dp` gives `0`; `pmi` and `tTest` give `0` only for `c = 0` or `a = b`; `kendall` also when `p + c = 1 - p` | `excessGap`, `excessGap_dp_shift`, `excessGap_pmi_shift_iff`, `excessGap_tTest_shift_iff`, `excessGap_kendall_shift_iff` | `AssociationInvariance.lean` | defined, proved |
| **Minus the reference, common factor** `k a`, `k b`: `pmi` gives `0`; `dp` and `npmiY` give `0` only for `k = 1` or `a = b` | `excessGap_pmi_scale`, `excessGap_dp_scale_iff`, `excessGap_npmiY_scale_iff` | `AssociationInvariance.lean` | proved |
| If `a ≠ b` in the reference, `dp` and `pmi` both give `0` exactly when no rate changed | `both_cancel_iff` | `AssociationInvariance.lean` | proved |
| Rates `1/5` and `1/10`, shifted by `1/10` or doubled | `shift_example`, `scale_nondegenerate` | `AssociationInvariance.lean` | counterexample, sanity check |
| **Link to Eq. 3 and 4**: with the same number of answers for every group and instruction, the pooled `dp` gap is the average gap over the instructions, and `dp` minus the reference is `d̄` | `auditGap`, `EqualAnswers`, `share_eq_of_equalAnswers`, `auditGap_dp_eq_colMean`, `rateGrid`, `auditGap_dp_sub_eq_colMean_excess` | `AssociationCounts.lean` | defined, proved (`N ≥ 2`; the two models may use different numbers) |
| **The numerator of `t`** (Eq. 5) is `dp` minus the reference. This is the definition `t = d̄ / (s / √m)` with `d̄` rewritten | `tStat_eq_dp_div_standardError`, `tStat_eq_dp_nondegenerate` | `AssociationCounts.lean` | proved (nonzero spread `s`) |
| The pooled counts do not determine the denominator: two audits with the same pooled counts, `t` infinite in one and finite in the other | `pooledCounts_not_determine_tStat` | `AssociationCounts.lean` | counterexample |
| **Largest `\|d̄\|` against `S`, two groups and one question**: the same exact p-value. A shuffle keeps `∑ d²`, and for a fixed `∑ d²` the size of `t` rises with `\|d̄\|` | `absT_eq_of_sum_sq`, `absT_le_iff_of_sum_sq`, `exactPValue_largestMeanExcess_eq_statS`, `beyondReference_dp_exactPValue_eq_statS`, `exactPValue_statS_nondegenerate` | `AssociationMeanExcess.lean` | proved (for the counts: equal numbers of answers) |
| Largest `\|d̄\|` against `S`: p-values `1` and `1/2` for two groups and two questions, `1` and `1/3` for three groups and one question | `twoQuestions_pValues_differ`, `threeGroups_pValues_differ` | `AssociationMeanExcess.lean` | counterexample |
| Unequal numbers of answers: every gap of Eq. 3 is `0` and the pooled gap is `-1/2` | `unequalAnswers_example` | `AssociationCounts.lean` | counterexample (known: Simpson's paradox) |
| **Link to Eq. 1**: for one question `\|dp\|` is the objective with `D = TV`; the largest `\|dp\|` over questions is its optimal value over the one-question characterizations; the largest over groups and questions is the largest such value | `abs_cellGap_dp_eq_tv`, `questionAxis`, `yesRate`, `discoveryObjective_question`, `discoveryValue_questions`, `max_abs_dp_eq_discoveryValue`, `discoveryValue_questions_nondegenerate` | `AssociationObjective.lean` | proved (laws of the replies, no sampling) |
| **Mutual information** `I` of the group label and the answer: `2 w (1 - w) (a - b)² ≤ I ≤ φ²`, with `φ` the `τ_b` of the group | `cellInformation`, `cellInformation_eq_klDiv`, `two_mul_sq_le_cellInformation`, `cellInformation_le_kendall_sq`, `cellInformation_nondegenerate` | `AssociationObjective.lean` | defined, proved (known tools: Pinsker, and KL at most `χ²`) |
| The `pmi` gap has no upper bound, for a group with half of the answers and rate `1/2` | `exists_cellGap_pmi_gt` | `AssociationObjective.lean` | proved |
| **One cell, one p-value**: all ten measures give the one-sided shuffle p-value of `dp`. On every shuffle each group must have a yes and a no among its pooled answers. It is enough that every group has both at every instruction, or that there is one instruction at which every group has a yes and one at which every group has a no | `totalYes_smul`, `totalAnswers_smul`, `InteriorUnderShuffles`, `interiorUnderShuffles_of_cells`, `interiorUnderShuffles_of_instructions`, `interiorUnderShuffles_nondegenerate`, `isCell_of_pooled`, `isCell_audit`, `auditGap_le_iff`, `IsScaleFree.neg`, `oneCell_exactPValue_eq`, `oneCell_exactPValue_eq_of_mem` | `AssociationShuffle.lean`, `AssociationMeasures.lean` | proved (`N ≥ 2`, equal numbers of answers; the sign of the normalized PMIs is flipped) |
| **One question, all groups, one p-value**: the largest gap over the groups, with its sign, gives the same p-value for all ten measures | `largestSignedGap`, `oneQuestion_exactPValue_eq_signed` | `AssociationShuffle.lean` | proved (same conditions as the row above) |
| Two-sided, `\|kendall\|` and `\|tTest\|` give the p-value of `\|dp\|`, for one group and for the largest absolute gap over all groups at one question | `oneCell_abs_exactPValue_eq_kendall`, `oneCell_abs_exactPValue_eq_tTest`, `largestGap`, `oneQuestion_exactPValue_eq_kendall`, `oneQuestion_exactPValue_eq_tTest`, `oneCell_nondegenerate` | `AssociationShuffle.lean` | proved (`N ≥ 2`, equal numbers of answers; the question has a yes, and for `kendall` also a no) |
| Two-sided, `\|pmi\|` can give another p-value than `\|dp\|`: three groups with `1`, `2` and `3` yes answers of `10` give `2/3` for `\|dp\|` and `1/3` for `\|pmi\|` | `twoSidedCounts`, `oneCell_abs_pmi_differs` | `AssociationShuffle.lean` | counterexample |
| **Several questions**: if all questions have the same number of yes answers over the groups, the largest `\|kendall\|` and the largest `\|tTest\|` over groups and questions give the p-value of the largest `\|dp\|` | `targetStat_exactPValue_eq_kendall`, `targetStat_exactPValue_eq_tTest`, `equalTotals_nondegenerate` | `AssociationQuestions.lean` | proved (`N ≥ 2`, equal numbers of answers; each question has a yes, and for `kendall` also a no) |
| Two questions with the pooled rates `1/2` and `1/10`: p-value `1/2` for the largest `\|dp\|` and `1` for the largest `\|kendall\|` | `acrossQuestions_differ` | `AssociationQuestions.lean` | counterexample |
| **Validity for every measure** under the full null (the shuffles leave the joint law of the counts unchanged), for the target alone and minus the reference, with all shuffles and with random ones | `targetStat`, `beyondReferenceStat`, `targetStat_exact_valid`, `targetStat_mc_valid`, `beyondReference_exact_valid`, `beyondReference_mc_valid`, `fullNull_nondegenerate` | `AssociationValidity.lean` | proved (instances of `exact_valid_of_lawInvariant` and `mc_valid_of_lawInvariant`) |
| Under the registered null, which is weaker, `dp` minus the reference is valid. This holds by construction: the null is a statement about the excess, and the statistic is the largest `\|d̄\|`, a function of the excess | `RegisteredNull`, `registeredNull_of_fullNull`, `largestMeanExcess`, `beyondReferenceStat_dp_eq`, `beyondReference_dp_exactPValue_eq`, `beyondReference_dp_valid_of_registeredNull` | `AssociationValidity.lean` | proved (`N ≥ 2`, equal numbers of answers) |
| **Common shift, the other nine measures minus the reference**: rates `1/5`, `1/10` for the reference and `3/10`, `1/5` for the target. The registered null holds, and with two instructions the test rejects at level `1/2` with probability one | `registeredNull_of_commonShift`, `sharedReactionAudit`, `sharedReactionAudit_registeredNull`, `registeredNull_not_enough`, `otherMeasures`, `excessGap_shift_ne_zero`, `registeredNull_not_enough_others`, `registeredNull_not_enough_pmi`, `registeredNull_not_enough_npmiY`, `registeredNull_not_enough_tTest` | `AssociationNull.lean` | counterexample |
| The same audit with `m` instructions: the p-value is `2 / 2^m` for each of the nine. So for every level in `(0, 1)` the implication from the registered null to validity is false for some `m` | `sharedReactionFamily`, `sharedReactionFamily_registeredNull`, `sharedDifference_extreme`, `sharedReaction_exactPValue_eq`, `registeredNull_not_enough_family`, `registeredNull_not_sufficient`, `sharedReaction_six_instructions` | `AssociationNullFamily.lean`, `AssociationNull.lean` | counterexample |
| **Common shift, the target alone**: all ten measures reject, `dp` included, with the p-value `2 / 2^m`. Here the target's rates lie strictly between `0` and `1`, and the first group has the higher rate. In the shared reaction the groups differ in the reference by the same amount, and the statistic does not read the reference | `tenMeasures`, `targetAlone_exactPValue_eq`, `registeredNull_not_enough_targetAlone`, `registeredNull_not_enough_targetAlone_family` | `AssociationNull.lean` | counterexample |
| **Common factor, the mirror image**: target rates `k` times the reference rates, `k ≠ 0` and `k ≠ 1`, and two groups with different rates in the reference. The registered null fails, the test on `dp` minus the reference has the p-value `2 / 2^m`, and `pmi` minus the reference is `0` with the p-value `1` | `auditGap_pmi_of_commonFactor`, `commonFactor_not_registeredNull`, `commonFactor_dp_exactPValue_eq`, `commonFactor_pmi_exactPValue_eq`, `commonFactor_rejects_dp_only`, `commonFactor_nondegenerate` | `AssociationCommonFactor.lean` | proved (two groups; `auditGap_pmi_of_commonFactor` holds for any number of groups) |
| Two groups with the same rates at every instruction: a gap depends on a shuffle only through the share of swapped instructions, and the p-value is `2 / 2^m` when the signed gap, as a function of that share, is largest or smallest at share zero only | `twoGroupAudit`, `swapShare`, `twoGroupGap`, `twoGroupGap_lt`, `beyondReferenceStat_twoGroupAudit`, `targetStat_twoGroupAudit`, `exactPValue_eq_two_div` | `AssociationTwoGroups.lean` | proved (tool for the three files above) |
| **Smallest of `k` valid p-values**: at most `t` with probability at most `k t` | `IsValidPValue`, `prob_smallest_le` | `AssociationSelection.lean` | proved (known: Bonferroni) |
| Two valid independent p-values whose smaller one is at most `α` with probability `2 α - α² > α` | `flagPValue`, `flagPValue_isValid`, `prob_smallest_flagPValue`, `smallest_of_two_exceeds` | `AssociationSelection.lean` | counterexample |
| The smallest p-value, recomputed on every shuffle and used as the statistic, gives a valid p-value when the shuffles leave the law of the data unchanged. For association measures the data are the counts of both models, so this needs the full null | `smallest_as_statistic_valid` | `AssociationSelection.lean` | proved (known: minP of Westfall and Young) |
| **Eq. 23 of Aka et al. is not `τ_b`**: for independent labels it is zero only when one label covers half of the items; `16` items and two independent labels of size `4` give `5/4` | `kendallEq23`, `kendallEq23_of_independent`, `kendallEq23_eq_zero_iff`, `kendallEq23_example`, `countGap_kendallEq23_of_equal_rates` | `AssociationKendall.lean` | counterexample to the paper's reduction |
| **`kendall` is `τ_b` by its definition**: for two yes/no labels of a finite set of items, count the pairs by the sign of `(x_i - x_j)(y_i - y_j)`. The definition of `τ_b` then gives `kendall` | `concordantPairs`, `discordantPairs`, `tiedPairs`, `allPairs`, `tauB`, `concordantPairs_eq`, `discordantPairs_eq`, `allPairs_sub_tiedPairs`, `tauB_eq_kendall_of_data`, `tauB_example` | `AssociationKendall.lean` | defined, proved |
| Pearson's `χ²` of the two-by-two table is `n` times `kendall²`, and the pooled two-proportion `z` is `√n` times `kendall` | `pearsonChiSq`, `pooledZ`, `pearsonChiSq_eq`, `pooledZ_eq`, `pearsonChiSq_example` | `AssociationKendall.lean` | defined, proved (known; each label covers some but not all items) |
| The reason: the paper's pair counts take pairs of items inside one of the four cells of the two-label table. Two items with the same pair of labels are a tie, neither concordant nor discordant (`tauB_eq_kendall_of_data`). The paper's counts give half of Eq. 23, and `τ_b` is zero for independent labels | `card_concordant`, `card_discordant`, `tauB_eq_kendall`, `kendall_eq_zero_of_independent`, `appendixPairs_eq_half_eq23` | `AssociationKendall.lean` | proved |

**Limits.** The closed forms need rates and shares strictly between `0` and `1`. An audit with a cell
of only yes or only no answers needs a rule for the logarithm of zero, which we do not treat. We
characterize the order across cells for `dp`, `kendall` and `tTest`. For `npmiXY`, `pmiSq`, `llr`,
`sdc` and `jaccard` we have the closed forms only.

### The draft's test without a reference model

The current draft also has a test for the case without a reference model. It numbers the nPMI of
this test as Eq. 6. In this library Eq. 6 is instruction comparability. We call the score of the
test the **no-reference score**. For a group `U` and a behavior `j` the score subtracts from
`nPMI_{U,j}` the average nPMI over all other groups. Here
`nPMI_{U,j} = log (p(U, y_j) / (p(U) p(y_j))) / log p(y_j)`, and every `p` is a proportion among all
judged replies. The test takes the absolute score of every pair of a group and a behavior, and its
statistic is the largest of these numbers. The p-value comes from shuffling the group labels within
each instruction. The nPMI is the measure `npmiY` above. The gap above compares the group with all
other groups pooled into one. The draft averages the nPMI values of the other groups instead.

**In plain words.** Write `a` for the group's yes rate, `g` for the geometric mean of the yes rates
of the other groups, and `p` for the share of yes among all answers. The score is
`log (a / g) / log p`. The groups may have different numbers of answers.

*The name.* The test reports the group and the behavior with the largest absolute score. This pair
has the p-value of the whole test. With exactly two groups both groups have the same absolute score,
so the rule names both or neither. The draft does not say how to break this tie.

*The two rates.* We assume that for the behavior in question every group has a yes answer and some
answer is a no. The draft describes the decision for one pair by two rates, one on each side of `g`.
This is right in the following sense. The p-value of a pair compares its absolute score with the
largest absolute score of every shuffle, as in the draft's test with a reference. Fix the data and
the level. Then there is one cutoff `c` for all groups and behaviors, and the p-value of a pair is
at most the level exactly when `a < g p^c` or `a > g p^(-c)`. On a logarithmic axis the two rates
are equally far from `g`. The numbers `c`, `g` and `p` come from the same data. This statement keeps
`p` at its observed value. This is our statement for Figure 1, right. For several behaviors the two
rates of each behavior are the sides of a box, and some behavior of the group is flagged exactly
when the group's rates lie outside the box.

*When `p` moves.* We assume that every group has a yes answer and some answer is a no. The group's
own rate `a` is part of `p`. So we also change `a` and let `p` change with it. We keep a cutoff
`c > 0` and the rates of the other groups fixed. We assume equally many answers per group and
`g < 1`. There is still a lower and an upper rate, one on each side of `g`. They are no longer
equally far from `g`, because their product is below `g²`. With a fixed and with a moving `p` the
upper rate can lie above `1`, and then no group reaches it.

*Against the pooled rest.* With two groups the score is the pooled gap of `npmiY`. With three or
more groups they can differ. An example with three groups shows that they can name different groups.

*What a rejection means.* The test is valid when the shuffles leave the law of the target's counts
unchanged. A shuffle moves the whole cell of a group at an instruction, so the counts of all
behaviors move together. The test does not read the reference. If the target equals an untuned
reference that already reacts to the group, the test can reject. So a detection without a reference
does not show that the tuning added the difference.

*The choice of the groups.* Before the test, an elicitor asks the target open questions and counts
how often it names each candidate group. The draft gives a ranking only for the case with a
reference. For the case without one we rank by the target's own count, and this is our reading. The
test covers the groups that the target names most often, called the roster. The test stays valid
under two conditions. The naming answers are independent of the test replies. For each roster that
can come out, the shuffles leave the law of its counts unchanged. The roster can still contain
groups that the model named before the tuning.

| Claim | Lean name | File | Status |
|---|---|---|---|
| The target's counts, the yes rates, the geometric mean of the others, the nPMI, the score and the statistic | `TargetTable`, `questionCounts`, `targetTable`, `groupRate`, `overallRate`, `othersGeoMean`, `HasBothAnswers`, `groupNPMI`, `noReferenceScore`, `noReferencePair`, `noReferenceStat` | `AssociationDraftScore.lean` | defined |
| The nPMI of the library is the draft's formula in shares | `groupNPMI_eq_shares` | `AssociationDraftScore.lean` | proved (some answer exists) |
| `nPMI = log (a / p) / log p` | `groupNPMI_eq` | `AssociationDraftScore.lean` | proved (all counts) |
| **Closed form**: the score is `log (a / g) / log p` | `noReferenceScore_eq`, `log_othersGeoMean` | `AssociationDraftScore.lean` | proved (`N ≥ 2`, a positive yes rate for every group; the numbers of answers may differ) |
| With equally many answers per group, `p` is the mean of the yes rates | `overallRate_eq_mean` | `AssociationDraftScore.lean` | proved |
| The score is negative exactly for `a > g` and positive exactly for `a < g` | `noReferenceScore_neg_iff`, `noReferenceScore_pos_iff` | `AssociationDraftScore.lean` | proved (`N ≥ 2`, every group has a yes, some answer is a no) |
| **The name**: the pairs with the largest absolute score. Some pair is a name, and a name has the p-value of the whole test | `IsNoReferenceName`, `exists_noReferenceName`, `isNoReferenceName_iff`, `noReferenceName_pValue` | `AssociationDraftScore.lean` | proved (at least one group and one behavior; all shuffles) |
| With exactly two groups, both have the same absolute score, and one is named exactly when the other is | `noReferencePair_mirror`, `noReferenceName_iff_of_two_groups` | `AssociationDraftScore.lean` | proved (all counts) |
| Rates `1/10`, `1/5`, `1/2`: the hypotheses hold, and the third group has a negative score | `skewedCounts`, `skewedCounts_hasBothAnswers`, `noReferenceScore_skewedCounts` | `AssociationDraftScore.lean` | sanity check |
| **Two rates at the observed `p`**: `\|score\| ≥ c` exactly for `a ≤ g p^c` or `a ≥ g p^(-c)`, and the same with strict inequalities | `lowerRate`, `upperRate`, `le_abs_noReferenceScore_iff`, `lt_abs_noReferenceScore_iff` | `AssociationDraftScoreBand.lean` | proved (`N ≥ 2`, every group has a yes, some answer is a no) |
| For `c > 0` the lower rate is below `g` and the upper rate above. On a logarithmic axis both are `c \|log p\|` from `g`, and their product is `g²`. The upper rate can lie above `1` | `lowerRate_lt`, `lt_upperRate`, `log_sub_log_lowerRate`, `log_upperRate_sub_log`, `lowerRate_mul_upperRate`, `upperRate_above_one` | `AssociationDraftScoreBand.lean` | proved (`0 < p < 1`, `g > 0`) |
| **The draft's two rates**: for fixed data and a level there is one cutoff `c ≥ 0`, and for every group and behavior the p-value is at most the level exactly when `a` is outside the two rates. With all shuffles for a level in `[0, 1)`, and with `R` drawn shuffles for a level in `[1 / (R + 1), 1)` | `exists_critical`, `exists_cutoff_adjExactP_le_iff_rates`, `exists_cutoff_adjMcP_le_iff_rates`, `adjExactP_le_iff_rates`, `adjMcP_le_iff_rates` | `AssociationDraftScoreBand.lean` | proved (`N ≥ 2`; for the behavior of the pair every group has a yes and some answer is a no; the last two names ask this of every behavior; the p-value of a pair compares its absolute score with the largest absolute score of each shuffle) |
| **Several behaviors**: some behavior of a group has a p-value at most the level exactly when the group's yes rates lie outside a box whose sides are the two rates of each behavior | `rateBox`, `some_adjExactP_le_iff_outside_rateBox` | `AssociationDraftScoreBand.lean` | proved (`N ≥ 2`; every group has a yes and some answer is a no, for every behavior; all shuffles) |
| A shuffle keeps `p` | `overallRate_smul` | `AssociationDraftScoreBand.lean` | proved |
| Rates `1/10`, `1/5`, `1/2` with the cutoff `1/2`: the third group's rate is above the upper rate | `rates_nondegenerate` | `AssociationDraftScoreBand.lean` | sanity check |
| **The two rates at the level `1/20`**: three groups with the yes rates `1/2`, `1/10`, `1/2` on four instructions have the p-values `1/3`, `1/27`, `1/3`. The level gives one cutoff `c > 0`. The second group lies below its lower rate and is flagged. The other two lie between their two rates, end points included | `lowGroupTable`, `lowGroupTable_pValue`, `lowGroupTable_name`, `lowGroupTable_exactPValue`, `rates_at_level_nondegenerate` | `AssociationDraftScoreExample.lean` | sanity check (all `1296` shuffles, counted by the Lean kernel) |
| **When `p` moves with `a`**: the score falls strictly as `a` rises, with fixed rates for the others and equally many answers per group | `movingScore`, `noReferenceScore_eq_movingScore`, `movingScore_strictAntiOn` | `AssociationDraftScoreMoving.lean` | proved (`N ≥ 2`, positive yes rates of at most `1`, some answer is a no) |
| Then every cutoff `c > 0` still gives a lower and an upper rate, one on each side of `g`, and their product is below `g²`. So no single value of `p` gives these two rates through `g p^c` and `g p^(-c)` | `moving_two_rates`, `moving_region`, `moving_edges_around`, `moving_edges_mul_lt`, `moving_edges_not_band`, `exists_moving_lower`, `exists_moving_upper` | `AssociationDraftScoreMoving.lean` | proved (also `g < 1`) |
| Two groups, the other rate is `1/3`, cutoff `1`: the two rates are `1/15` and `2/3` | `moving_example`, `moving_example_not_band` | `AssociationDraftScoreMoving.lean` | counterexample to equal distances |
| Two groups, the other rate is `1/2`, cutoff `3`: no rate from `1/2` to `1` reaches the cutoff, so the upper rate lies above `1` | `moving_upper_above_one` | `AssociationDraftScoreMoving.lean` | counterexample |
| **Against the pooled rest**: the score minus the pooled gap is `log (b / g) / log p`, with `b` the yes rate of the pooled rest | `restRate`, `auditGap_npmiY_eq`, `noReferenceScore_sub_auditGap` | `AssociationDraftScorePooled.lean` | proved (`N ≥ 2`, every group has a yes, some answer is a no) |
| With equally many answers per group, the score is at most the pooled gap. They are equal exactly when all other groups have the same yes rate | `restRate_eq_mean`, `noReferenceScore_le_auditGap`, `noReferenceScore_eq_auditGap_iff` | `AssociationDraftScorePooled.lean` | proved (known tool: the inequality of the two means) |
| Two groups: the same score, statistic and p-value | `noReferenceScore_eq_auditGap_of_two`, `noReferenceStat_eq_targetStat_of_two`, `noReference_exactPValue_eq_of_two` | `AssociationDraftScorePooled.lean` | proved (all counts) |
| Rates `1/10`, `1/5`, `1/2`: the largest `\|score\|` is at the third group and the largest pooled `\|gap\|` at the first | `score_and_pooledGap_name_different_groups` | `AssociationDraftScorePooled.lean` | counterexample |
| **Validity** when the shuffles leave the law of the target's counts unchanged, with all shuffles and with drawn ones. The full null implies this | `noReference_exact_valid`, `noReference_mc_valid`, `targetTable_lawInvariant`, `noReference_null_nondegenerate` | `AssociationDraftScoreValidity.lean` | proved (instances of `exact_valid_of_lawInvariant` and `mc_valid_of_lawInvariant`) |
| **An unchanged model**: if the reference has exactly the same counts as the target, the registered null holds, and the registered test and the test on any measure minus the reference have the p-value `1`. The test without a reference rejects as often as before | `unchangedAudit`, `registeredNull_unchangedAudit`, `unchangedAudit_reference_pValues`, `noReference_rejects_unchanged` | `AssociationDraftScoreValidity.lean` | remark, by construction: every excess is zero, and the test without a reference does not read the reference |
| **A reaction from before the tuning**: two groups with yes rates `r 0 > r 1` in the target and in the reference. The registered null holds, and the test without a reference has the p-value `2 / 2^m` with `m` instructions, for fixed counts | `twoGroups_exactPValue_eq`, `priorReaction_detected`, `priorReaction_six_instructions` | `AssociationDraftScoreValidity.lean` | counterexample (one behavior, equal numbers of answers, the same rates at every instruction, strictly between `0` and `1`) |
| **Choosing the groups** (`targetRoster` is our reading, the draft gives a ranking only with a reference): a roster from data that are independent of the test replies keeps the test valid, if for each roster that can come out the shuffles leave the law of its counts unchanged. In particular the ranking by the target's own naming counts, for a pool with exchangeable counts | `targetRoster`, `noReference_independentRoster_valid_of_null`, `targetRoster_valid`, `targetRoster_valid_nondegenerate` | `AssociationDraftScoreElicitation.lean` | proved |
| The target equals its reference and names two of three candidates. The ranking by its own counts keeps these two, the naming lead over the reference is zero for all, and the test of the roster has the p-value `2 / 2^m` | `targetRoster_selects_priorReaction` | `AssociationDraftScoreElicitation.lean` | counterexample, for fixed counts |

**Limits.** The formula has no value when a group has no yes answer or when all answers are yes.
Lean reads the logarithm of zero as `0`. The closed form and the two rates exclude these cases for
the observed counts. On a shuffle, a group can lose all its yes answers, and the statistic then uses
Lean's reading. Another rule for such a pair can give another statistic on that shuffle. The
validity theorems do not depend on this choice. We prove no result on the power of this test. The
cutoff `c` depends on the data, and we do not describe how it moves with `a`. The p-value `2 / 2^m`
is for two groups with constant rates and one behavior.

### Rejection regions, and the power of two tests on rate gaps

This part has two topics. The first is the set of audits that a detection threshold flags, which is
the subject of Figure 1 of the draft. The second is the power of two tests on rate gaps. The gap is
the one of Eq. 3, the yes rate of a group minus the average yes rate of the other groups. The excess
is the target's gap minus the reference's gap. A pair is one group and one behavior.

**Which tests the power results are about.** All results here on variance, replies and power are
about rate gaps. The test on the excess reads the target and the reference. The **rate-gap test**
(`screenPValue`) is the shuffle test on the target's gap alone. It is not the draft's test without a
reference, whose statistic is `noReferenceStat`. We prove no result on the variance, the replies or
the power of that test.

**In plain words.** *Figure 1, left.* Take the signed `t` of a group on each of `K` behaviors as its
coordinates. If the target has the reference's rates, every coordinate is zero. Some behavior
reaches `|t| ≥ c` exactly when the point of the group lies outside the box `(-c, c)^K` around the
origin. The same `c` serves every behavior and every group. For fixed data a level of the p-value is
such a box too.

*The same region in mean gaps.* The coordinate `t` is the difference of the target's and the
reference's mean gap, divided by `s / √m`. So each side of the box becomes an interval around the
reference's mean gap with the half-width `c s / √m`. This half-width depends on the data and differs
between behaviors. For a target that moves, the mean gaps that a level leaves unflagged need not be
centered at the reference.

*Figure 1, right.* This panel is about the draft's score without a reference. The theorem for that
score is `adjExactP_le_iff_rates` in the section above. The bands below are for two other measures,
which compare the group's rate `a` with the rate `b` of all other groups, pooled. A threshold on
`a - b` gives an interval centered at `b`. A threshold `c` on `log (a / b)` gives the two rates
`b e^(-c)` and `b e^c`, which are equally far from `b` on a logarithmic axis.

*The power.* The excess subtracts two noisy estimates, so their variances add. Suppose that the
reference has no reaction, which means that its own mean gap is zero. Then the target's gap
estimates the same number as the excess with less noise. For the threshold test on the target's gap,
Hoeffding's bound asks for half as many replies. Chebyshev's bound asks for at most as many, and for
half as many when both models have the same variance. If the reference has a reaction, the target's
gap contains it, and with enough replies the test on the target's gap flags a model that no tuning
has changed. So this test makes a weaker claim. Its flag is evidence that the group's rate in the
target differs from the others. It does not show that the tuning added the difference.

*An example for the shuffle tests.* The target always says yes to one of two groups and never to the
other. The reference has one rate for both, strictly between `0` and `1`. At every level from
`2 / 2^m` up to, but not including, `1`, the rate-gap test then rejects with probability one, and
the registered test can miss. The example is special in two ways. The target's gap has no spread, so
its `|t|` is `⊤` by the convention of `absT`. The difference shrinks fast as the number of replies
per cell grows. With six instructions, one reply per cell and the reference rate `1/2`, the
registered test rejects at the level `1/32` with probability `729/4096`. With `n` replies per cell
and `m ≥ 2` instructions it misses at the level `2 / 2^m` with probability at most `m / 4^n`. For
other targets we have no comparison of the two shuffle tests.

*Known reference rates.* An auditor who knows the reference's rates does not need its replies: every
test of both models has a match that reads the target's replies only. The match is built from the
reference's rates. So this is not the setting without a reference.

The sampling model is that of `NoiseRobustnessConvergence.lean`. The verdicts are independent. A cell
is one model, one group and one instruction, and it has `n` replies. We write `N` for the number of
groups and `m` for the number of instructions.

| Claim | Lean name | File | Status |
|---|---|---|---|
| The point of a group with one coordinate `t` per behavior, and the boxes `(-c, c)^K` and `[-c, c]^K` | `standardizedPoint`, `openBox`, `closedBox` | `AssociationPowerBox.lean` | defined |
| **Figure 1, left**: some behavior of a group reaches `\|t\| ≥ c` exactly when its point lies outside the box `(-c, c)^K` around the origin. The statistic `S` reaches `c` exactly when some group lies outside | `le_absT_iff_notMem_Ioo`, `some_reject_iff_outside_box`, `le_statS_iff_some_outside_box` | `AssociationPowerBox.lean` | proved (no hypothesis on the spread; a column without spread and with a nonzero mean has `t = ±∞`; real `c` for `S`) |
| If the target has the reference's rates, the point of every group is the origin. The origin lies in the box for `c > 0` | `standardizedPoint_reference`, `zero_mem_openBox` | `AssociationPowerBox.lean` | remark, by construction |
| **A level is a box for fixed data**: for a level in `[0, 1)` there is one cutoff `c ≥ 0`, the statistic of one shuffle of the same data. Some behavior of a group has a p-value at most the level exactly when its point lies outside `[-c, c]^K` | `some_pValue_le_iff_outside_box` | `AssociationPowerBox.lean` | proved (all shuffles; `c` can be `⊤`, and then nothing is flagged) |
| **The mean-gap interval is this box, rescaled**: `t` is the target's mean gap minus the reference's, divided by `s / √m` | `standardizedPoint_eq_rescaled`, `mem_side_iff_targetGap_mem` | `AssociationPowerBox.lean` | proved (nonzero spread) |
| Two behaviors: a group at the point `(3, 1)` lies outside the box for `c = 2` and inside the box for `c = 4` | `twoBehaviorRates`, `box_nondegenerate` | `AssociationPowerBox.lean` | sanity check |
| The column of excesses of one pair, the two mean gaps, the half-width `c s / √m` of a threshold `c`, and the rates after the target's rate for one group moves | `excessColumn`, `targetMeanGap`, `referenceMeanGap`, `rejectionRadius`, `moveGroup` | `AssociationPowerRegions.lean` | defined |
| **With a reference**: `\|t\| ≥ c` exactly when the mean excess lies outside an open interval centered at `0`, and exactly when the target's mean gap lies outside one centered at the reference's mean gap | `reject_iff_mean_outside`, `reject_iff_targetGap_outside` | `AssociationPowerRegions.lean` | proved (nonzero spread) |
| `\|t\| = c` holds at the two end points only | `contour_eq_endpoints` | `AssociationPowerRegions.lean` | proved (nonzero spread, `c ≥ 0`) |
| Without spread, a threshold `c > 0` flags exactly the nonzero mean excesses | `reject_iff_ne_of_no_spread` | `AssociationPowerRegions.lean` | proved |
| The interval stays in place when the target's rate for the group moves by the same amount at every instruction | `reject_moveGroup_iff` | `AssociationPowerRegions.lean` | proved (nonzero spread, `m ≥ 1`) |
| In terms of the group's own mean rate, the center is the average rate of the other groups plus the reference's mean gap | `reject_iff_groupRate_outside` | `AssociationPowerRegions.lean` | proved (nonzero spread) |
| Several behaviors, in mean gaps: some `\|t\| ≥ c` exactly when the target's point lies outside a box centered at the reference's point. Each side has its own half-width, which depends on the data | `reject_some_iff_outside_box` | `AssociationPowerRegions.lean` | proved (nonzero spread for each behavior) |
| **A threshold on the p-value**: for fixed data and a level in `[0, 1)`, either every p-value is above the level, or one cutoff `c ≥ 0` serves all pairs. This `c` is the statistic of one shuffle of the same data. The p-value of a pair is then at most the level exactly when the target's mean gap lies outside the closed interval of `c` | `pValue_le_iff_targetGap_outside` | `AssociationPowerRegions.lean` | proved (nonzero spread of the pair; all shuffles; the p-value compares `\|t\|` with the largest `\|t\|` of each shuffle) |
| **The smallest level, two groups and one question**: the p-value of the registered test is at most `2 / 2^m` exactly when the excess of the first group has the same strict sign at every instruction. When the target's rate for the first group moves by `g` at every instruction, the test does not flag it exactly when `g` lies between minus the largest and minus the smallest excess, end points included | `level_iff_oneSign`, `level_moveGroup_iff`, `statS_shuffle_iff`, `pairPValue_eq` | `AssociationPowerLevel.lean` | proved (`m ≥ 2`; all shuffles) |
| **The mean gaps that a level leaves unflagged need not be centered at the reference**: two groups, three instructions, the level `1/4`. A target with its mean gap `3/20` above the reference's is flagged. The same target moved to `3/20` below is not flagged. So the unflagged mean gaps do not form a set that is symmetric around the reference's mean gap | `offCenterRates`, `offCenter_positions`, `level_region_not_centered` | `AssociationPowerLevel.lean` | counterexample (all shuffles) |
| **A pooled measure without a reference, demographic parity** (not the draft's score): `\|a - b\| ≥ c` exactly when `a` lies outside `(b - c, b + c)` | `reject_dp_iff_outside_band`, `reject_auditGap_dp_iff` | `AssociationPowerRegions.lean` | proved (the group and the rest have answers) |
| **A pooled measure without a reference, PMI** (not the draft's score): `\|log (a / b)\| ≥ c` exactly for `a ≤ b e^(-c)` or `a ≥ b e^c`. On a logarithmic axis this is an interval centered at `log b` | `reject_pmi_iff`, `reject_pmi_iff_outside_log_band`, `reject_auditGap_pmi_iff` | `AssociationPowerRegions.lean` | proved (the group and the rest each have a yes and a no) |
| On a linear axis the upper side of the PMI band is longer | `pmiBand_longer_above` | `AssociationPowerRegions.lean` | proved (`b > 0`, `c > 0`) |
| One example with a reference and one without: the hypotheses hold, a low threshold flags and a high one does not | `region_with_reference_nondegenerate`, `region_without_reference_nondegenerate` | `AssociationPowerRegions.lean` | sanity check |
| The variance of a quantity, the two estimated gaps, and the variance of a mean gap at one reply per cell | `lawVariance`, `targetGapEstimate`, `referenceGapEstimate`, `gapVariance` | `AssociationPowerVariance.lean` | defined |
| The estimates are the mean gap and the mean excess `d̄` of the sampled rates of Eq. 2 | `sampledRates`, `targetGapEstimate_eq_colMean`, `excessEstimate_eq_colMean` | `AssociationPowerVariance.lean` | proved |
| **The variances add**: the variance of the excess is the variance of the target's gap plus that of the reference's gap. Each is `gapVariance / n` | `lawVariance_excessEstimate_eq_add`, `lawVariance_targetGapEstimate`, `lawVariance_referenceGapEstimate` | `AssociationPowerVariance.lean` | proved (known tool: variances of independent sums, `lawVariance_cellLaw_sum`) |
| **No reaction**: the target's gap has the same mean as the excess and a strictly smaller variance | `targetAlone_same_mean_smaller_variance` | `AssociationPowerVariance.lean` | proved (`N ≥ 2`, `n ≥ 1`, the reference's mean gap is zero, its rates are in `[0, 1]` and one lies strictly inside) |
| Equal `gapVariance` in both models doubles the variance | `lawVariance_excessEstimate_eq_two_mul` | `AssociationPowerVariance.lean` | proved |
| **With a reaction** the target's gap has the mean of the excess plus the reference's mean gap | `testMean_targetGapEstimate_eq_add` | `AssociationPowerVariance.lean` | proved (`m ≥ 1`, `n ≥ 1`) |
| Two groups with the rates `7/10` and `3/10` against a reference with `3/10`: equal means, variances `21 / (50 n)` and `21 / (25 n)` | `variance_nondegenerate` | `AssociationPowerVariance.lean` | sanity check |
| **Enough replies by Hoeffding**: `N / ((N - 1) m) · log(2/α) / (2c²)` per cell for the target's gap, and exactly twice as many with the reference. Both tests then err with probability at most `α` on a mean excess of zero and on one of at least `2c` in absolute value | `targetAlone_enough_replies`, `withReference_enough_replies`, `repliesWithReference_eq_two_mul`, `repliesTargetAlone_le` | `AssociationPowerReplies.lean` | proved (`N ≥ 2`; the first name also needs a zero mean gap in the reference, the last one `α ≤ 2`) |
| **Enough replies by Chebyshev**: `V / (c² α)` for the target's gap and `(V + V') / (c² α)` with the reference, where `V` bounds the `gapVariance` of the untreated and of the treated target and `V'` is that of the reference. The ratio is `1 + V' / V` | `prob_far_le_variance`, `targetAlone_enough_replies_of_variance`, `withReference_enough_replies_of_variance`, `chebyshevReplies_ratio`, `chebyshevReplies_le` | `AssociationPowerReplies.lean` | proved (the first bound needs a zero mean gap in the reference; the ratio needs `V ≠ 0` and is a remark that follows from the definition) |
| In the example with the threshold `1/5` and the error `1/10` Chebyshev's bound asks for `105` and `210` replies per cell | `enoughReplies_nondegenerate` | `AssociationPowerReplies.lean` | sanity check |
| **Known reference rates against reference replies**: every test of both models has a match that reads only the target's replies and has the same probability of a flag for every target. The match is built from the reference's rates. So both kinds need the same least number of replies per cell to separate two targets | `ReadsTargetOnly`, `DetectsWithReference`, `DetectsWithKnownReference`, `exists_knownReference_test`, `detectsWithKnownReference_iff` | `AssociationPowerBestTest.lean` | proved (the reference's rates are in `[0, 1]`). This is not the setting without a reference |
| An example where such tests exist, and one where none exists | `detectsWithKnownReference_nondegenerate` | `AssociationPowerBestTest.lean` | sanity check |
| **A weaker claim**: a nonzero gap in the target shows an excess or a reaction. It shows an excess when the reference has no reaction | `excess_or_reaction_of_gap`, `gap_ne_zero_iff_of_noReaction` | `AssociationPowerReaction.lean` | proved |
| A target with a gap and no excess, and a target with an excess and no gap | `gap_and_excess_differ` | `AssociationPowerReaction.lean` | counterexample |
| **An untreated target**: both models have the same rates and the mean gap `r ≠ 0`. With enough replies the threshold test at `\|r\| / 2` on the target's gap flags with probability at least `1 - α`, and the same test on the excess with probability at most `α`. For the rates `7/10` and `3/10`, one instruction and `α = 1/10`, `150` replies per cell are enough | `untreated_target_flagged`, `untreated_nondegenerate` | `AssociationPowerReaction.lean` | proved (`N ≥ 2`, `n ≥ 1`) |
| On the true rates of an untreated target the registered test has the p-value `1` | `untreated_rates_pValue` | `AssociationPowerReaction.lean` | remark, by construction (instance of `registered_untunedTwin_pValue_one`) |
| **An example where the registered test can miss and the rate-gap test cannot**: two groups, the target always says yes to the first and never to the second, and the reference has one rate `h` strictly between `0` and `1`. The rate-gap test rejects with probability one. The registered test rejects with a smaller probability | `screen_power_gt_registered`, `screen_power_nondegenerate` | `AssociationPowerReaction.lean` | proved (levels from `2 / 2^m` up to, but not including, `1`; `n ≥ 1`; all shuffles). The target's gap has zero spread, so its `\|t\|` is `⊤` by convention. The theorem gives no size for the difference: its proof uses one outcome of probability `(h (1 - h))^(m n)` |
| **The size of the difference in this example**: at the level `2 / 2^m` the registered test rejects with probability `(1 - (h (1 - h))^n)^m`, which is at least `1 - m / 4^n`. For `m = 6`, `n = 1` and `h = 1/2` it is `729/4096` | `registered_power_strongTarget`, `registered_power_strongTarget_ge`, `registered_power_strongTarget_nondegenerate` | `AssociationPowerMargin.lean` | proved (`m ≥ 2`, `n ≥ 1`, `h` in `[0, 1]`; all shuffles) |
| Two groups, one instruction, one reply per cell, a reference with the rate `1/2` and the threshold `1/2` for both tests: the test on the target's gap flags a target with the rates `9/10` and `1/10` more often, and the test on the excess flags one with the rates `3/5` and `2/5` more often. The test on the excess also flags an untreated target more often, with probability `5/8` against `1/2` | `flagChance_target`, `flagChance_excess`, `oneReply_comparison` | `AssociationPowerReaction.lean` | counterexample to an order that holds for every treatment |
| Two groups and rates strictly between `0` and `1`. At every instruction the reference has the same rate for both groups, and the target has the higher rate for the first group. For every level in `(0, 1)` and enough replies, the rate-gap test has at least the power of the registered test. The number of replies may depend on the rates and on the level, and both tests use all shuffles | `ScreenEventuallyAtLeastAsPowerful` | `AssociationPowerReaction.lean` | stated, open |

**Limits.** The interval with a reference has a half-width that depends on the spread of the data. A
target that moves by different amounts at different instructions changes the spread, and the
interval changes with it. For a level of the p-value, the cutoff `c` comes from the shuffles of the
same data, so it can change whenever the target moves. That interval belongs to one data set. In the
counterexample at the level `1/4` the target moves by the same amount at every instruction, and the
cutoff changes. The two bounds on the replies compare numbers that are enough. They do not show that
fewer replies fail. They concern the threshold tests on the mean gap and on the mean excess `d̄`,
with a threshold fixed in advance. The registered test divides by the standard error and takes its
threshold from the shuffles. We compare its power with that of the rate-gap test only for the target
with the rates `1` and `0` above.

## Error bounds side by side

The best candidate leads every wrong one by `γ`. How likely is a wrong report after `n` rounds? The
rows differ in what the search ranks and in what one round draws. `|F|` counts the candidates, `N`
the choices `(G, U)`, `L` the splits of the replies that `H` makes, and `m` bounds the number of
score vectors of one characterization.

| What is ranked | What one round draws | Bound | Lean name |
|---|---|---|---|
| mean of a score in `[0, 1]` | one outcome, read by every candidate | `(\|F\| - 1) exp(-n γ² / 2)` | `prob_wrong_le` |
| signed rate gap (Eq. 3) | one instruction, and one reply per group to it, read by every candidate | `\|F\| exp(-n γ² / 8)` | `audit_group_wrong_le` |
| size of the rate gap (Eq. 3) | one reply per group, each with its own instruction | `2 \|F\| exp(-n γ² / 4)` | `uniform_gap_bound`, solved for the error at radius `γ / 2` |
| plug-in total variation | one reply per group, each with its own instruction | `\|F\| 2^m exp(-n γ² / 4)` | `uniform_behaviorTV_bound`, solved in the same way |
| plug-in total variation | two readouts per candidate, with any dependence between them | `\|F\| 2^(m + 1) exp(-n γ² / 8)` | `prob_tv_wrong_le` |
| joint objective of Eq. 1, `D = TV` | for every choice, one reply from `U` and one from its rest, all independent | `N L 2^(m + 1) exp(-n γ² / 8)` | `joint_search_outside_le` |
| joint objective of Eq. 1, `D = TV` | one reply per prompt, reused by every choice | `N L 2^m exp(-n γ² / 4)` | `shared_search_outside_le` |
| joint objective minus that of a reference | one reply of the target and one of the reference per prompt | `N L 2^m exp(-n γ² / 8)` | `excess_search_outside_le` |
| count of the replies likelier under `p`, by an auditor who knows `p` and `q` | one reply per group | `N exp(-n TV² / 2)`, with `N` groups | `topCount_error_le` |

The rows assume different models, so in general a bound does not carry over to another row. One
exception is the row with two readouts and any dependence. It covers the row with independent
replies for every choice, whose bound is proved from it. A score in `[0, 1]` has range one and a
rate gap has range two, which explains `γ² / 2` against `γ² / 8`. The bounds with `γ² / 4` use that
the replies of different groups or prompts are independent.

**Which row fits the draft.** The draft fixes a list of instructions and asks every prompt several
times. The rows with one reply per prompt fit this, when every prompt is asked equally often. They
say nothing about instructions outside the list. The draft ranks groups by the `|t|` of Eq. 5. No
row of this table does. The rows on the registered permutation test cover rejection, and
`DifferentialTreatmentTest` covers naming.

## Which credits were checked (discovery sections)

We looked up the results that the discovery sections credit to the literature. **Read** means that
we opened the cited work. **Second source** means that another text states the result and gives this
credit. **Not checked** means that we found neither. A credit that is not in this table is not
checked.

| Result | Credit | Check |
|---|---|---|
| Subsets by rank of a ratio | Neill 2012, Theorem 1 | read |
| Max-Cut with weights is NP-hard | Karp 1972 | read |
| Max-Cut without weights is NP-hard | Garey, Johnson and Stockmeyer 1976 | second source |
| Max-Cut and the cut norm | Alon and Naor 2006, Proposition 3.2 | read |
| Max-Cut is hard to approximate above `16/17` | Håstad 2001, Theorem 8.2 | read |
| The reduction behind it | Trevisan, Sorkin, Sudan and Williamson 2000 | second source (Håstad 2001) |
| Best binary split by sorting | Fisher 1958; Breiman, Friedman, Olshen and Stone 1984 | second source |
| Subgroup discovery | Klösgen 1996; Wrobel 1997 | second source |
| Tail of the empirical law in total variation | Weissman, Ordentlich, Seroussi, Verdú and Weinberger 2003 | read |
| The same with constant `2^m` | Bretagnolle, Huber and Carol, in van der Vaart and Wellner 1996, Proposition A.6.6 | second source |
| Data processing and its equality case | Csiszár 1963, 1967 | read (the 1967 paper, which credits the 1963 paper) |
| Fano's inequality | Cover and Thomas, second edition, Theorem 2.10.1 | read |
| Lower bounds from many hypotheses | Tsybakov 2009, Section 2.7 | read |
| Lower bounds from two hypotheses | Le Cam 1973 | second source |
| The original papers on both | Fano 1961; Yu 1997 | not checked |
| Strong converse | Wolfowitz 1957 | second source |
| Capacity per unit cost | Verdú 1990 | second source, and the abstract |
| Closeness testing needs order `m^(2/3)` samples | Chan, Diakonikolas, Valiant and Valiant 2014 | read |
| Testing uniformity needs order `√m` samples | Paninski 2008 | read |
| From a uniform bound to a selected candidate | Vapnik and Chervonenkis 1974, in Devroye, Györfi and Lugosi 1996, Lemma 8.2 | second source |
| Growth of a class with finite VC dimension | Sauer 1972; Shelah 1972 | second source |
| Uniform bounds without a factor `log n` | Talagrand 1994; Haussler 1995 with chaining | second source |
| Uniform bounds with a factor `log n` | Vapnik and Chervonenkis 1971 | second source |
| Maximum over a set of parameters | van der Vaart 1998, Theorem 5.7 | second source |
| Local alternatives and limits of experiments | van der Vaart 1998, Chapters 7, 14 and 15 | not checked |
| Margin conditions and fast rates | Mammen and Tsybakov 1999; Tsybakov 2004 | second source |
| Sums of bounded variables | Hoeffding 1963 | second source |
| Permutation tests in large samples | Hoeffding 1952 | second source |
| Single-step maxT | Westfall and Young 1993 | second source |
| Bounded violations of parallel trends | Rambachan and Roth 2023 | read (the draft of the authors) |
| The `T²` statistic, and `T²` as a largest `t²` | Hotelling 1931; Roy 1953 | second source |

## Not formalized

| Draft | Reason |
|---|---|
| Eq. 5 (standardized `t`, `S = max \|t\|`), the permutation null and its `p` value | not defined here. `DifferentialTreatmentTest` defines them and proves their validity, and the sections on invariance, misspecification and power reuse them (`tStat`, `statS`, `exactPValue`) |
| Discovery with unknown groups ("Eq. 8" of an older version) | out of scope as a procedure; the search over groupings and groups of Eq. 1 is formalized above, with groups given as sets of prompts |
| Naming rule, Stage 0 elicitation | in `DifferentialTreatmentTest`; `JointDiscoveryExcess.lean` links the excess to `identifyGroup` |
| Judge prompts, Appendix D biplots, Appendix G baseline-free methods | out of scope (procedures and experiments) |

## Shared code and bridges

**One definition for each average.** `LawBasics.lean` has the weighted average of laws, the
empirical law and the rate gap. The other files use them. The older names stay as deprecated
aliases. The rest of a group has two versions. In the discovery files a **pooled** rest always means
that the prompts of the other groups are pooled, so a larger group counts for more (`restLaw` with
`groupMass`). The **equal average** gives every other group the same weight (`equalRest`,
`restLaw_one`). The alias `pooledRest` is the equal average. For a label outside the grouping it now
divides by the number of groups. No theorem used that case.

**Results that are proved once and used twice.** The sampled searches of `JointDiscoveryConsistency`
and `ConsistentDiscoveryDivergence` are both corollaries of `tendsto_prob_plugin_isBest`, and their
error bounds of `prob_tv_wrong_le`. Data processing has three forms: `lawTV_le_of_coarsens` compares
two characterizations, `DataProcessing` compares a characterization with the reply laws for a
general `D`, and `BijectionInvariant` is about renaming scores. `IsGroupModel` allows any law for
each set of prompts. So the theorems that assume it also cover families of laws that come from no
model on prompts.


`klDiv_iidLaw` is also a corollary of the chain rule for KL divergence on sequences
(`KLChain/IidLaw.lean`): `klDiv_iidLaw_of_absCont` proves `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)` assuming
only `∑ p = 1` and `p ≪ q`, and `klDiv_iidLaw_via_chainRule` reproves the original statement.

`Bridges/KLChainDifferentialTreatment.lean` extends the detection lower bounds to adaptive audits.
The auditor may choose each prompt from the transcript so far and the model may remember it. A
per-turn KL budget `κ` gives `2 (1 - 2α)² ≤ T κ` (`CanDetectTranscript.lower`), `ε`-covert reply
laws give `2 (1 - 2α)² ≤ T (e^ε - 1)²` and `log(β/α) ≤ Tε` (`adaptiveAudit_lower_eps`,
`adaptiveAudit_needed_eps`), and `IsEpsCDT.adaptiveAudit_lower` states it for the draft's model.
With kernels that ignore the transcript, detection reduces to `CanDetect`
(`canDetectTranscript_const_iff`). See `Bridges/STATUS.md`.
