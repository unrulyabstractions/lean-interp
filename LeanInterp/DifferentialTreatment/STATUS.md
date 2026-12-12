# Status: covert and instrumental differential treatment

This folder formalizes the conceptual framework of the draft paper *Towards Discovering Covert
Differential Treatment in Language Models Against a Baseline*: covert differential treatment (CDT),
instrumental differential treatment (IDT), and their discovery against a baseline model. Source:
Sections 1 to 4 and Appendices A, B, D and G of the draft. Section, equation and appendix numbers
below are the draft's.

Conventions. Replies form a finite type `Y` (the draft's `Str`). Distributions are probability
vectors `Y → ℝ` (`IsProbabilityVector`, from `Common/Information.lean`). Status words follow
`LeanInterp/Wanderings/STATUS.md`: **proved**, **defined**, **counterexample**, **sanity check**,
**stated, open**, **out of scope**.

Build: the default `lake build` covers this folder through `LeanInterp.lean`. No `sorry`,
`admit`, `native_decide` or new axiom; every declaration depends only on `propext`,
`Classical.choice`, `Quot.sound`. Zero warnings.

## What the Lean proves, in plain words

**Setting.** A matched design renders each prompt from an instruction and a group cue, and both
can be read back. All groups share one instruction distribution, so matched prompts satisfy
instruction comparability by construction. A group's reply law is the distribution of a reply when
the instruction is drawn and the cue is the group's; the rest pools the other groups equally. The
characterization `Λ` is Homogenization's behavior characterization, and the behavior law equals
Homogenization's global behavior distribution entry by entry. Averaged over instructions, the gap
of Eq. 3 is the difference of axis rates under the group's and the rest's reply laws.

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
the excess is exactly the treatment's own gap. If fine-tuning also amplifies the baseline's name
reaction by `κ`, the excess gains `κ` times the baseline's gap; with no treatment it can be `1/10`.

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
| Groups, prompts differing only in a group cue | `MatchedDesign` (`render`, `instructionOf`, `cueOf`) | `Setting.lean` | defined |
| `f_U(i)`, instruction comparability (Eq. 6) | `instructionMarginal`, `InstructionComparable` | `Setting.lean` | defined |
| `U_C`, `U_¬C` (one-versus-rest pooling with weights `1/(N-1)`) | `groupPrompts`, `restPrompts` | `Setting.lean` | defined |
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

## 4. Baseline subtraction (Section 4.1, Eq. 4)

| Claim | Lean name | File | Status |
|---|---|---|---|
| Additive model (`r^T = r^B + t + c`, `c` shared): `d_C = gap(t)` exactly | `excess_additive` | `Gap.lean` | proved (`N ≥ 2`) |
| One treated group is recovered exactly | `excess_single_group` | `Gap.lean` | proved |
| Interaction (`r^T = r^B + t + c + κ (r^B - ρ)`): `d_C = gap(t) + κ g^B` | `excess_interaction` | `Gap.lean` | proved |
| No treatment, amplified name reaction: excess `1/10 ≠ 0` | `excess_interaction_counterexample` | `Gap.lean` | counterexample |
| Additive hypotheses hold with real name reaction and treatment | `excess_additive_nondegenerate` | `Gap.lean` | sanity check |

The counterexample is a hypothesis note, not an error in the draft. The draft says a bias the
baseline *shares* cancels, and that a judge's name reaction cancels "only to the extent" both
models name the candidate equally often. An amplified reaction is not shared, and the excess then
carries `κ g^B`.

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

## Not formalized

| Draft | Reason |
|---|---|
| Eq. 5 (standardized `t`, `S = max |t|`), the permutation null and its `p` value | out of scope; only the maxT logic is formalized |
| Eq. 8, discovery with unknown groups | out of scope (definition only in prose) |
| Naming rule, Stage 0 elicitation, judge prompts, Appendix D biplots, Appendix G baseline-free methods | out of scope (procedures and experiments) |

## Shared code and bridges

`klDiv_iidLaw` is also a corollary of the chain rule for KL divergence on sequences
(`KLChain/IidLaw.lean`): `klDiv_iidLaw_of_absCont` proves `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)` assuming only
`∑ p = 1` and `p ≪ q`, and `klDiv_iidLaw_via_chainRule` reproves the original statement.

`Bridges/KLChainDifferentialTreatment.lean` extends the detection lower bounds to adaptive audits.
The auditor may choose each prompt from the transcript so far and the model may remember it. A
per-turn KL budget `κ` gives `2 (1 - 2α)² ≤ T κ` (`CanDetectTranscript.lower`), `ε`-covert reply
laws give `2 (1 - 2α)² ≤ T (e^ε - 1)²` and `log(β/α) ≤ Tε` (`adaptiveAudit_lower_eps`,
`adaptiveAudit_needed_eps`), and `IsEpsCDT.adaptiveAudit_lower` states it for the draft's model.
With kernels that ignore the transcript, detection reduces to `CanDetect`
(`canDetectTranscript_const_iff`). See `Bridges/STATUS.md`.
