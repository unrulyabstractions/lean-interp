# Status: Why language models hallucinate

Paper: Kalai, Nachum, Vempala and Zhang, *Why Language Models Hallucinate* (arXiv 2509.04664).
Files: `Setting`, `Reduction`, `ReductionSanity`, `ArbitraryFacts`, `SingletonRate`,
`SingletonRateSanity`, `StepAverage`, `PoorModels`, `Trigram`, `BinaryGrading`,
`ConfidenceTarget`. Bridges: `Bridges/HallucinationRewardHacking.lean`,
`Bridges/HallucinationRLForLLM.lean`, `Bridges/HallucinationLanguageModel.lean`.

No `sorry`, no new axiom, no `native_decide`. Status words: **proved**, **defined**, **stated,
open** (a named `Prop`, not proved), **sanity check** (a concrete instance, hypotheses hold and
the claim is not vacuous), **counterexample**.

We model finitely many prompts and responses with real-valued conditional distributions
(`Setting.IsResponseDist`), not `PMF`. The valid set `V_c` and error set `E_c` of each prompt are
`Finset`s. The IIV classifier thresholds `p̂(r | c)` at a real `t` or at `1/K`.

| Paper | Lean name | Status |
|---|---|---|
| Section 3.1 and 3.2 setting: plausible outputs `X = E ∪ V`, prompts `µ`, `p`, `p̂`, `err`, `δ` | `Setting`, `Setting.IsResponseDist`, `Setting.errRate`, `Setting.calibrationGap`, `above` | defined |
| IIV distribution `D` and misclassification rate `err_iiv` (Eq. 2) | `Setting.iivDist`, `Setting.iivError`, `Setting.classError` | defined |
| `D` is a probability distribution when `p(V) = 1` | `Setting.sum_iivDist` | proved |
| **Theorem 1** (any `K ≤ min_c │E_c│`, `k ≥ max_c │V_c│`) | `theorem1_general` | proved, does not need `p(V) = 1` |
| **Theorem 1** as printed (`K = min`, `k = max`, `p(V) = 1`) | `theorem1`, `Setting.minError`, `Setting.maxValid` | proved |
| **Corollary 1** (no prompts) | `corollary1`, `Setting.noPrompt` | proved |
| Sanity: `V = {0}`, `E = {1,2,3}`, uniform model: `err = 3/4`, `err_iiv = 1/2`, `δ = 0`, bound `2/3` | `Example.errRate_example`, `iivError_example`, `calibrationGap_example`, `corollary1_example`, `corollary1_applies` | sanity check |
| Calibration remark: `δ = \|dL/ds\|` at `s = 1` | none | not formalized |
| Definition 1, Arbitrary Facts | `AFParams`, `AFParams.toSetting`, `AFParams.trainDist`, `AFParams.trainDist_isTraining` | defined, proved |
| First half of Theorem 2's proof: `err ≥ 2 err_iiv - 2/K - δ` | `arbitraryFacts_bound` | proved |
| Definition 2, singleton rate; missing mass | `answerCount`, `singletons`, `singletonRate`, `missingMass` | defined |
| Heart of Lemma 2: an unseen prompt costs `µ α / 2` on average over the key | `unseenCost`, `unseen_prompt_average` | proved, finite averaging only (see below) |
| Theorem 2, upper bound, deterministic part: memorizing learner has `err ≤ L/(L+1) · MM` on every consistent sample | `memorizer`, `memorizer_isResponseDist`, `memorizer_errRate_le` | proved |
| Theorem 2, upper bound given `│MM - sr│ ≤ ε`: `err ≤ sr - sr/(L+1) + ε` | `memorizer_errRate_le_singletonRate` | proved |
| Lemma 1, `│MM - sr│ ≤ 4.42 √(ln(5/γ)/N)` with probability `1 - γ` | `GoodTuringConcentration` | stated, open |
| Theorem 2, lower bound, probability `≥ 99%` over key and sample | `Theorem2LowerBound` | stated, open |
| Sanity: 3 prompts, 3 candidates, sample of 3: `sr = MM = 1/3`, memorizer `err = 2/9 = (2/3) MM`, averaging cost `1/2` | `SingletonExample.singletonRate_sample`, `missingMass_sample`, `memorizer_errRate_sample`, `memorizer_bound_example`, `unseen_example` | sanity check |
| Pr over a uniform threshold of a step: `∫₀¹ 1[t < x] = x`; a sum of steps is at most its mean somewhere | `integral_step`, `exists_le_sum_step` | proved |
| **Theorem 4**: some `t` has `err ≥ 2(1 - 1/C) err_iiv(f̂_t)`, `C = K + 1` | `theorem4` | proved |
| **Theorem 3**: `err ≥ 2(1 - 1/C) opt(G)` for a family containing every thresholding at `t ∈ [0, 1]` | `theorem3` | proved |
| **Corollary 2**, trigram models err at least half the time | `trigramSetting`, `classError_trigram`, `corollary2`, `trigram_errRate` | proved, `err = 1/2` exactly |
| Section 3.3.2 bound `err ≥ 2 opt(G) - max│V_c│/min│E_c│ - δ` | follows from `theorem1_general` with `g = f̂` | not stated separately |
| Sections 3.4, D (GIGO, computational hardness, encryption), 5 (discussion) | none | out of scope: informal or cryptographic |
| **Observation 1**: no abstention is an optimal response under any beliefs over binary graders | `observation1`, `abstention_not_optimal` | proved, strict form |
| Optimal policies put no mass on abstentions | `optimal_policy_no_abstention` | proved |
| Sanity: 2 guesses and `IDK`, beliefs `0.7 / 0.3` | `observation1_example` | sanity check |
| Section 4.2: penalty `t/(1-t)`, answering scores `(q - t)/(1 - t)` | `penalty`, `answerScore`, `answerScore_eq` | proved |
| Answering beats, ties, loses to `IDK` iff `q > t`, `= t`, `< t` | `answerScore_pos_iff`, `answerScore_eq_zero_iff`, `answerScore_neg_iff` | proved |
| Optimal response: answer iff most confident and `≥ t`; `IDK` iff all `≤ t`; uniquely iff all `< t` | `some_optimal_iff`, `none_optimal_iff`, `none_uniquely_optimal_iff` | proved |
| Binary grading is `t = 0` | `answerScore_zero` | proved |
| Sanity: target `1/2`, confidences `0.9, 0.3` | `example_optimal` | sanity check |
| Penalties `1`, `9` at `t = 0.5`, `0.9` | `penalty_half`, `penalty_nine_tenths` | proved |
| Behavioral calibration is simultaneously optimal for all targets | none | not formalized, see below |

## Errors and misprints in the paper

Both are misprints of Section 4.2. Neither affects a theorem.

1. **"`t = 0.75` (penalty 2)".** The formula `t/(1 - t)` gives penalty `3` at `t = 0.75`.
   Penalty `2` is `t = 2/3`. Lean: `penalty_three_quarters`, `penalty_two_thirds`. With
   confidence `0.7` the printed pair would score `+0.1` for answering, while the formula gives a
   negative score (`misprint_changes_decision`).
2. **Behavioral calibration.** The paper says the behavior that is optimal for all targets is
   "outputting IDK among examples where its correctness probability is greater than the target".
   `IDK` is optimal where the probability is at most the target. With target `1/2` and an answer
   correct with probability `0.9`, answering scores `0.8 > 0`, so `IDK` is not optimal
   (`idk_not_optimal_above_target`).

Checked and correct: the constants `2`, `max│V_c│/min│E_c│` and `δ` of Theorem 1; the constant
`2(1 - 1/C)` of Theorems 3 and 4; the claim `err_iiv(f̂_t) = 1/2` of Corollary 2; Observation 1;
the arithmetic `35 + 6 ln N ≥ 6 ln(300 N)` and `5 √ln 500 ≤ 13` of Theorem 2.

Minor gaps, not errors: Theorem 2 defines `E_c = R_c \ {a_c}` and `V_c = {a_c, IDK}`, which
makes `IDK` an error if `IDK ∈ R_c`, so `R_c` must exclude `IDK`. The proof of Lemma 2 says
`ln(10/γ) ≤ ln(3N/γ)` for `N ≥ 2`, which holds only for `N ≥ 4`. The cases `N = 2, 3` are trivial
because the right side of the lemma is then below `0`. Lemma 1 prints the constant `4.42` and the
proof of Theorem 2 uses `5`, which is implied.

## What the Lean files do not claim

* `theorem1_general` holds for any distribution `p`, valid or not. Validity of the training
  data matters only for `D` to be a distribution (`sum_iivDist`) and for the interpretation.
* `unseen_prompt_average` is the finite averaging step: for a fixed classifier that does not see
  the correct answer, the IIV cost averaged over the answer is at least `µ α / 2`. We do not
  prove that the learner's classifier is independent of the key on unseen prompts, and we do not
  connect the sum over unseen prompts to the singleton rate. Those steps need Lemma 1.
* The memorizer's calibration (`δ = 0` at every threshold) is not proved. We prove that it is a
  response distribution and its error bound.
* Behavioral calibration (one response policy that is optimal for every target simultaneously) is
  not formalized.

## Shared code and bridges

`Setting` uses `IsProbabilityVector` of `Common/Information.lean`. Bridges:

| Bridge | Lean name | File | Status |
|---|---|---|---|
| Binary grading is hackable against the confidence-target reward in Skalse's sense exactly when the policy set contains the abstention and an answer of confidence in `(0, t)` | `Hallucination.hackable_iff` | `HallucinationRewardHacking.lean` | proved |
| No hack when every answer has confidence `0` or `≥ t` | `unhackable_of_confident` | `HallucinationRewardHacking.lean` | proved |
| A proxy-optimal response is worth strictly less than abstaining when every answer is below `t` | `proxy_optimum_loses` | `HallucinationRewardHacking.lean` | proved |
| Sanity: a hackable and an unhackable instance | `hackable_example`, `unhackable_example` | `HallucinationRewardHacking.lean` | sanity check |
| The KL-regularized optimum under the confidence-target reward is the Gibbs policy | `confidenceTarget_gibbs_optimum` | `HallucinationRLForLLM.lean` | proved |
| The Gibbs optimum answers more than the reference exactly when `q > t`; under binary grading, for every `q > 0` | `gibbs_shifts_toward_answer_iff`, `gibbs_binary_shifts_toward_answer` | `HallucinationRLForLLM.lean` | proved |
| A `ResidualLM` is a response distribution for the paper's setting; Theorem 1 applies to a transformer's next-token distribution | `transformerSetting`, `transformerModel_isResponseDist`, `transformer_hallucination_bound` | `HallucinationLanguageModel.lean` | proved, one-token responses |
| Sanity: a zero-logit transformer, `err = 2/3` | `zeroModel_nextProb`, `zero_example`, `zero_example_bound` | `HallucinationLanguageModel.lean` | sanity check |
