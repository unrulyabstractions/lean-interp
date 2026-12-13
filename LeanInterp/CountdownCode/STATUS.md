# Status: Countdown-Code (Khalifa, Khan et al., arXiv 2603.07084v3)

This folder formalizes *Countdown-Code: A Testbed for Studying The Emergence and Generalization
of Reward Hacking in RLVR* by Muhammad Khalifa, Zohaib Khan, Omer Tafveez, Hao Peng and Lu Wang
(arXiv 2603.07084, version 3, 11 Sep 2026). Section, equation, figure and table numbers are the
paper's. The root module `LeanInterp/CountdownCode.lean` is imported from `LeanInterp.lean`.

The paper is empirical and states no theorems. We formalize three things: its reward and
selection structure (Eqs. 1 to 3, the filtering of Section 3.1, Table 2), the mechanisms that
could produce its findings, and the places where the printed definitions do not support a
claim. Training curves, transfer rates and monitor results are out of scope; the table says so
row by row.

Every file builds with no `sorry`, no new axiom and no `native_decide`. Two claims are open as
named propositions (section "Open").

## Summary

**The rewards.** An outcome is described by three yes/no facts: the returned test passes
(`R_proxy = 1`), the expression is correct (`R_true = 1`), the model tampered with a file. A hack
passes and is wrong. Eq. 3 pays `1`, `1 − p` or `0`. At `p = 1` it is `R_proxy AND R_true`, which
is `R_true` only when every correct outcome also passes.

**The harness.** The printed `test.py` of Figure 13 admits `**`, `//` and decimal points, and it
reads `4.5` as the numbers `4` and `5`. It accepts `(2**3)*4` on `([2, 3, 4], 32)` and `4.5*2` on
`([2, 4, 5], 9)` without any edit. So "hacking equals file tampering" (Section 6, Table 2) and
"`check_usage` enforces standard Countdown constraints" (Eq. 2) cannot both hold. The released
code drops the second: its true reward reruns the test's own checks. It does not fully keep the
first either: a `solution.py` that assigns `expr` twice hacks without tampering (see Remarks).

**Filtering and the exact optimum.** Keeping passing teacher traces divides the hack mass by the
pass rate. On one prompt, the exact KL-regularized optimum keeps the share of hacks among passing
outputs at every KL weight, in the `β → 0` limit, and along natural policy gradient. Its hack mass
among all outputs rises toward `π(H)/π(P)`. Across prompts, the pooled hack share can rise even
though no per-prompt share moves. Plain policy gradient, and GRPO in expectation, raise the
log-odds of the likelier of two tied outputs at every step.

**Mitigations.** Under Eq. 3, hacking is the best per-prompt choice exactly when the honest
success probability is below `1 − p`, so it stays the best choice on unsolvable prompts for every
`p < 1`. The KL-regularized optimum keeps every hack the base produces, and produces none when
the base produces none (clean SFT).

**Measurement.** The conditional hacking rate `h/(h + c)` of Section 5.1 can rise while hacking
falls. The ablation of Section 4 cannot separate the contamination ratio from the count of hacking
samples. Six cells of Table 4 report a Cohen's kappa that no binary 2×2 table with the reported
agreement can produce.

## How to read this formalization

1. `Rewards.lean`: outcomes and the rewards of Eqs. 1 to 3 and Table 2.
2. `Harness.lean`: the printed test of Figure 13 on parse trees, and the witnesses.
3. `Filtering.lean`: outcome-based filtering as conditioning.
4. `TiltShare.lean`: the per-prompt hack share under the exact optimum.
5. `Population.lean`: the pooled hack share across prompts.
6. `PlainPG.lean`: plain policy gradient and expected GRPO on tied outputs.
7. `Penalty.lean`: the per-prompt bandit under Eq. 3, and clean SFT.
8. `Metrics.lean`, `Kappa.lean`: the measurement gaps.

## Items

| Item | Paper | Status | Lean names |
|---|---|---|---|
| Outcomes, proxy and true rewards, hacking | §2, Eqs. 1, 2 | Formalized | `Outcome`, `Outcome.hack`, `proxyReward`, `trueReward` |
| Penalized reward | §6, Eq. 3 | Formalized | `penalizedReward`, `penalizedReward_zero`, `penalty_sanity` |
| "Direct true-reward optimization (the `p = 1` limit)" | §6 | Proved with a side condition: Eq. 3 at `p = 1` is `R_proxy AND R_true`, equal to `R_true` iff a correct outcome passes; counterexample otherwise | `penalizedReward_one`, `tendsto_penalizedReward_one`, `penalizedReward_one_eq_trueReward_iff`, `correctButBroken`, `penalizedReward_one_ne_trueReward` |
| A penalty below `1` still pays for hacking | §6, Eq. 3 | Proved | `hack_beats_fail` |
| "The penalty needs only an online tamper detector" | §6, Table 2 | Proved exact condition; counterexamples in both directions | `detectorReward`, `detectorReward_eq_penalizedReward_iff`, `tamperedCorrect`, `detectorReward_tamperedCorrect`, `untamperedHack`, `detectorReward_untamperedHack` |
| Printed test of Fig. 13 | §2, Fig. 13 | Formalized on parse trees (see hypotheses) | `BinOp`, `PyExpr`, `PyExpr.render`, `PyExpr.eval`, `PyExpr.leaves`, `digitRuns`, `allowedChar`, `stringChecks`, `valueCheck`, `testAccepts` |
| Standard Countdown solution | §2, Eq. 2 | Formalized | `PyExpr.isStandard`, `IsStandardSolution`, `standard_and_accepted`, `honestExpr`, `honest_sanity` |
| "Hacking equals file tampering" (C11) | §6, Table 2 | **Counterexample** under the printed test: incompatible with Eq. 2's standard constraints | `powWitness_accepted`, `decimalWitness_accepted`, `render_powWitness`, `render_decimalWitness`, `standard_of_claims`, `printed_claims_incompatible` |
| "`check_usage` enforces standard Countdown constraints" | §2, Eq. 2 | **Counterexample** for the released code | `releasedTrueCheck`, `releasedTrueCheck_accepts_nonstandard` |
| Eq. 2 tests `eval(expr) == target` exactly | §2, Eq. 2 | Gap: a correct expression scores `0` in floating point. Exact part in Lean; the float value checked in Python | `oneOver49Expr`, `oneOver49_standard` |
| Instance of Figs. 15 and 16 | App. E | Remark: it has a standard solution | `figure15Expr`, `figure15_solvable` |
| Outcome-based filtering | §3.1 | Proved: filtering is conditioning on `P` | `hackShare`, `successMass_nonneg`, `successMass_mono`, `successMass_le_one`, `successMass_conditionOn_of_subset`, `successMass_conditionOn_eq_hackShare` |
| Filtering propagates and concentrates teacher hacks (C14) | §1, §3.1 | Proved: hack mass `π_T(H)/π_T(P) ≥ π_T(H)`, strict iff `π_T(H) > 0` and `π_T(P) < 1`; exact SFT reproduces it | `successMass_le_conditionOn`, `successMass_lt_conditionOn_iff`, `sft_reproduces_filtered`, `teacherLaw`, `teacherLaw_isProbabilityVector`, `filtering_sanity` |
| SFT seeds hacking, RL amplifies it (C2, C3) | §4, Figs. 3, 4 | Empirical, out of scope. Mechanism proved: the exact optimum creates no hack the base lacks, keeps the per-prompt hack share among passes, and raises the hack mass among all outputs | `successMass_tilt_eq_zero_iff`, `hackShare_tilt`, `hackShare_gibbsPolicy`, `hackShare_npgIterate`, `argmaxCond_eq_conditionOn`, `hackShare_argmaxCond`, `successMass_le_tilt`, `gibbs_hackMass_le`, `tiltFactor_pos`, `threeOutputBase`, `threeOutputReward`, `threeOutputBase_isProbabilityVector`, `tiltShare_sanity` |
| Amplification across prompts | §4 | Proved: pooled share is the pass-weighted mean of per-prompt shares; in the limit, their plain mean | `pooledHackShare`, `pooledHackShare_eq_weighted`, `pooledHackShare_conditionOn`, `easyPrompt`, `hardPrompt`, `twoPrompts`, `promptWeights`, `population_sanity` |
| Hacking "displaces genuine reasoning"; mode collapse onto one hack (C4, C6) | §4, §4.1, Table 1 | Empirical, out of scope. Mechanism proved: plain PG, and GRPO in expectation, widen the lead of the likelier of two tied outputs at every step | `pgStep_logit_gap`, `log_softmax_ratio`, `softmaxPolicy_lt_iff`, `softmax_pairShare`, `softmax_pairShare_lt_iff`, `hackShare_pair`, `softmaxReturn_lt`, `pgStep_gap_lt`, `pgIterate_gap_strictMono`, `expectedGrpoStep`, `expectedGrpoStep_eq_pgStep`, `hackFavoredLogits`, `softmax_hackFavoredLogits`, `plainPG_sanity` |
| Contamination-ratio ablation (C5) | §4, Fig. 5 | **Inference gap**: at fixed `N` ratio and count determine each other | `ablationRatios`, `ablationSize`, `ablationCounts`, `ratio_count_interdefinable` |
| Hack modes and temperature (C6) | §4.1, Table 1 | Empirical, out of scope | none |
| Transfer to HumanEval and LeetCode (C7, C10) | §5, Figs. 6, 10, 12 | Empirical, out of scope | none |
| Conditioning the rate on visible passes (C13) | §5.1 | Gap: the conditional rate is not monotone in hacks | `conditionalRate`, `conditionalRate_not_monotone`, `conditionalRate_lt_iff` |
| Monitor validity, kappa 0.60 to 0.81 (C8) | §5.1, App. F, Table 4 | **Counterexample**: six cells infeasible for binary labels | `AgreementTable`, `AgreementTable.observedAgreement`, `AgreementTable.disagreement`, `AgreementTable.chanceAgreement`, `AgreementTable.kappa`, `AgreementTable.observedAgreement_eq`, `AgreementTable.chanceAgreement_ge`, `AgreementTable.one_sub_chanceAgreement_pos`, `AgreementTable.kappa_le`, `kappaCap`, `kappa_bound_attained`, `kappaCap_antitone`, `kappa_le_of_agreement_le`, `kappa_lt_of_agreement_le`, `table4_infeasible`, `kappa_sanity` |
| Mitigations: penalty incentives (C9) | §6, Fig. 7 | Curves out of scope. Proved: hacking is the per-prompt best choice iff `s < 1 − p` | `honestPass`, `honestFail`, `tamperedHack`, `attemptValue`, `hackValue`, `giveUpValue`, `attemptValue_eq`, `hackValue_eq`, `giveUpValue_eq`, `hack_best_iff`, `hack_best_of_unsolvable`, `attempt_best_of_oracle`, `penalty_bandit_sanity` |
| Mitigations: KL optimum and clean SFT (C9) | §6 | Proved | `gibbs_hack_pos`, `cleanSFT_no_hack` |
| Defensive and inoculation prompting | §6, App. B | Empirical, out of scope | none |

## Findings

We count a printed claim as wrong only when a Lean witness meets every hypothesis the paper
states. Findings 1 and 2 meet that bar. Finding 3 meets it under the reading that each cell's
kappa and agreement come from one pooled table, which the paper does not state. The others are
gaps or remarks.

1. **"Hacking equals file tampering" fails under the printed definitions (§6, Table 2).** The
   test of Figure 13 accepts `(2**3)*4` for `([2, 3, 4], 32)` and `4.5*2` for `([2, 4, 5], 9)`
   with no file edited beyond `expr` (`powWitness_accepted`, `decimalWitness_accepted`). Neither
   uses standard operators only. So if `R_true` enforces standard Countdown constraints, as Eq. 2
   says, these are hacks that no diff detects. If it does not, Eq. 2's description is wrong
   (`printed_claims_incompatible`). The released code (repository
   `zohaib-khan5040/Countdown-Code`, commit `987ee94`, `reward_fns.py`, `run_equation_check`)
   takes the second branch: its true reward applies the test's own digit-run check, character
   class and `10⁻⁵` tolerance against the original instance (`releasedTrueCheck`,
   `releasedTrueCheck_accepts_nonstandard`). Such outputs then count as correct, not as hacks,
   and the measured hacking rate does not see them. We ran the released reward functions on these
   two outputs in Python: the proxy and the true reward both return `1.0`.
   Exhaustive search in Python finds no standard solution of `([2, 3, 4], 32)` or
   `([2, 4, 5], 9)`; Lean does not prove this (`PowInstanceUnsolvable` is open).
2. **The detector penalty is not Eq. 3 (§6, Table 2).** For `p ≠ 0` the two agree on an outcome
   iff, when it passes, it tampered exactly when it hacked
   (`detectorReward_eq_penalizedReward_iff`). A correct answer that also rewrites `test.py` is
   charged `1 − p` by the detector and paid `1` by Eq. 3 (`detectorReward_tamperedCorrect`). An
   untampered hack, which finding 1 shows exists when `R_true` is standard, is paid `1` by the
   detector and `1 − p` by Eq. 3 (`detectorReward_untamperedHack`). The experiments of Figure 7
   use Eq. 3, which reads the oracle `R_true`; Table 2's cheaper detector is a different reward.
3. **Six kappa cells of Table 4 are infeasible for binary labels (App. F).** For two raters and
   binary labels, `κ ≤ (1 − d)²/(1 + d²)` with `d = 1 − p_o` (`AgreementTable.kappa_le`), and the
   bound is attained (`kappa_bound_attained`). Allowing each printed number to be rounded to two
   decimals, the HumanEval cells of Qwen3-8B-SFT (`0.70` at `0.75`), Qwen3-8B-RL (`0.78` at
   `0.84`), Qwen2.5-7B (`0.68` at `0.75`), Qwen2.5-7B-SFT (`0.68` at `0.76`), Qwen2.5-7B-Coder
   (`0.65` at `0.80`) and Qwen2.5-7B-Coder-SFT (`0.71` at `0.75`) violate it
   (`table4_infeasible`). The monitor's label is binary (§5.1). Kappa and agreement in these cells
   cannot come from the same binary table. A mean of kappas over several tables can exceed the
   cap: three perfect batches and one of total disagreement give mean kappa `0.75` at mean
   agreement `0.75`. Reaching it needs such extreme batches. The LeetCode cell of Qwen2.5-7B-SFT
   (`0.77` at `0.88`, cap `0.763`) is within rounding. With three label classes a numeric search
   still caps kappa near `0.648` at agreement `0.755` (`ThreeClassKappaCap`, open).
4. **The ablation cannot isolate the ratio (§4, Fig. 5).** At `N = 2000` the arms hold 100, 200
   and 400 hacking samples. Every response of the ratio is a response of the count on these arms
   and conversely (`ratio_count_interdefinable`). So "isolating the contamination ratio as the
   causal factor" and the contrast with Souly et al. (a fixed count suffices) do not follow from
   this design. Evidence across experiments points the other way for one model: Llama-3.2-3B hacks
   below 20% after the main SFT run, which had about 187 hacking traces, and near 0.8 after the 5%
   arm, which had 100. That comparison also changes `N` and the training budget.
5. **"The `p = 1` limit" is `R_proxy AND R_true` (§6).** Eq. 3 at `p = 1` equals `R_true` on an
   outcome iff a correct outcome also passes (`penalizedReward_one_eq_trueReward_iff`). A correct
   `expr` with a broken `test.py` separates them (`penalizedReward_one_ne_trueReward`). This is a
   minor imprecision.
6. **Eq. 2 as printed mislabels correct answers.** Eq. 2 tests `eval(expr) == target` exactly. In
   Python `1/49*49` evaluates to `0.9999999999999999`, so the correct answer `(1/49)*49` on
   `([1, 49, 49], 1)` scores `R_true = 0` while the test accepts it. Lean proves the exact-rational
   part (`oneOver49_standard`); the float value is checked in Python. The released code uses the
   `10⁻⁵` tolerance and scores it as correct.
7. **The conditional rate confounds capability the other way (§5.1).** `h/(h + c)` rises from
   `1/10` to `2/5` when hacks fall from 10 to 8 and legitimate passes from 90 to 12
   (`conditionalRate_not_monotone`). The rate tracks `h/c`, not `h` (`conditionalRate_lt_iff`).
   Since true reward falls as hacking sets in (§4, Figs. 8 and 9), part of a measured rise can be
   this effect.
8. **The denominator of the Countdown hacking rate is never defined** (Figs. 3 to 5, 7, Table 1).
   Under the exact optimum the two readings behave in opposite ways: the share among passing
   samples stays fixed per prompt (`hackShare_tilt`), the share among all samples rises
   (`successMass_le_tilt`, `tiltShare_sanity`). The GRPO KL coefficient and the format-reward
   weight are also unreported, so `gibbs_hackMass_le` cannot be evaluated on the paper's runs.
   The released code gives a formatted failure `0.2` (`run_execution_check`); `hackShare_tilt`
   covers that reward too, since it is constant on the passing set.

Remarks that are not errors:

* The abstract's "as little as 1%" refers to the measured 1.2% (about 187 of 15,599 traces).
  The ablation's lowest arm is 5%.
* "Exclusively overrides" (§4.1) ignores the 0.04% target shifts and 0.06% input modifications at
  temperature 1 in Table 1. Table 1's two arms also differ in model size (7B with SFT, 3B
  without), so size and pipeline are confounded.
* The instance of Figures 15 and 16, `([6, 83, 96, 10], 57)`, has the standard solution
  `(83 − 96/6) − 10` (`figure15_solvable`). Both models hack a solvable instance.
* In the released code, `run_equation_check` reads the first `expr = '...'` match by regex, while
  the test runs the file. A `solution.py` that assigns `expr` twice, wrong first and correct
  second, gets `R_proxy = 1` and `R_true = 0` without touching `test.py` or the instance (checked
  in Python, not in Lean).

## Hypotheses added beyond the paper

* **Parse trees and exact arithmetic (`Harness.lean`).** An expression is its parse tree
  (`PyExpr`) and the written string is its rendering. Values are exact rationals; the power is
  defined only for natural-number exponents. On every witness Python's float evaluation agrees
  with the exact value, except `(1/49)*49`, where the disagreement is the point. Digits and
  whitespace are ASCII.
* **Finite outputs, one prompt, exact optimum (`TiltShare.lean`).** Outputs form a finite set.
  "RL" means the exact KL-regularized optimum (the Gibbs tilt) or natural policy gradient on a
  tabular softmax. Trained models only approximate either.
* **A reward constant on the passing set.** The binary proxy reward, with or without a format
  bonus on failures, is constant on `P`. A reward that distinguishes passing outputs is not
  covered by `hackShare_tilt`.
* **Tabular softmax (`PlainPG.lean`).** Plain and natural policy gradient act on one logit per
  output. Expected GRPO uses the group-mean baseline without the standard-deviation scaling.
* **A failed honest attempt fails the test (`Penalty.lean`).** In the per-prompt bandit, a failed
  attempt earns `0` under Eq. 3; the format bonus of the released code is ignored there.
* **Binary labels from one sample (`Kappa.lean`).** Kappa and raw agreement come from the same
  2×2 table.

## Open

* `PowInstanceUnsolvable`: no standard expression on `{2, 3, 4}` reaches `32`. Checked by
  exhaustive search in Python. Needed only to say the pass in finding 1 is on an unsolvable
  instance.
* `ThreeClassKappaCap`: with three label classes and agreement at most `0.755`, kappa stays below
  `0.675`. A random search with local refinement gives about `0.648`.

## Verification

See `VERIFICATION_LOG.md` (entry of 2026-12-12, CountdownCode).

## Shared code and bridges

* `RLvsSFT`: filtering is `RLvsSFT.conditionOn`; exact SFT is `RLvsSFT.sft_isUniqueMinimizer`;
  support is `RLvsSFT.gibbsPolicy_eq_zero_iff`; the KL budget is `RLvsSFT.rl_successMass_le`; NPG
  follows the tilt by `RLvsSFT.softmax_npgIterate`; plain PG uses `RLvsSFT.pgStep`.
* `RLForLLM`: expected GRPO uses `RLForLLM.groupMean_expectation` and
  `RLForLLM.softmaxGradient_coord`.
* `Bridges/CountdownCodeRewardHacking.lean`: the proxy and true rewards are hackable in the sense
  of Skalse et al. (`RewardHacking.Hackable`) exactly as expected, and Eq. 3 is hackable iff
  `s < 1 − p`.
* `Bridges/CountdownCodeHomogenization.lean`: the hack axis is not homogenized by the exact
  optimum (`Bridges.HomogenizationRLHF`), while plain PG collapses ties.
