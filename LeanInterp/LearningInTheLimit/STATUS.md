# Learning in the limit: status

Paper: Li, Han, Jiang, Gao, "Contrastive Identification and Generation in the Limit",
arXiv 2605.06211.

## Generation (files `Closure`, `NonUniform`, `Generation`, `Witnesses`, `Examples`)

All rows are proved (no sorry, standard axioms only). Domain assumptions beyond the paper are
named: `[Nonempty X]` for generators with a default output, `[Countable X]` where a presentation
is built from a countable set.

| Paper | Lean | Status |
| --- | --- | --- |
| Def 6.1 version space, closure | `versionSpace`, `edgeClosure` | defined (`⊥` is `∅`) |
| Def 6.2 uniform generation | `CtrGenerator.UniformWith`, `UniformlyCtrGeneratable` | defined |
| Def 6.3 hollow set, dimension | `Hollow`, `closureDim` | defined |
| Thm 6.4 | `closureDim_lt_top_iff`, `uniformWith_iff`, `closureGenerator_uniformWith` | proved (optimal complexity `d+1`, and `1` when the dimension is `0`) |
| Remark 6.5 | `closureDim_disjointPair`, `not_uniformlyCtrGeneratable_disjointPair` | proved |
| Def 6.2 non-uniform, Thm 6.7 | `nonUniformlyCtrGeneratable_iff` | proved |
| Prop 6.9 safe cores | `ctrGeneratable_of_safeCore` | proved |
| Def 6.11, Prop 6.12 | `IsEventualCore`, `ctrGeneratable_of_eventualCore`, `txtGeneratable_of_eventualCore` | proved (no UUS hypothesis needed) |
| Prop 6.13 | `not_ctrGeneratable_of_confusable` | proved |
| Lemma 6.15 | `coverableCore_eq_empty_or_confusable` | proved |
| Def 6.21, Thm 6.22(a), (b) | `CompatibleWitness`, `ctrGeneratable_of_compatible`, `exists_compatible_iff` | proved |
| Thm 6.16 (finite classes) | `ctrGeneratable_iff_confusable_infinite` | proved, both directions |
| Example 6.14 | `not_ctrGeneratable_triple`, `triple_pairwise_infinite` | proved over `ℕ` |
| Thm 6.19 (countable class `class619`) | `finite_confusable_infinite`, `finite_subclass_ctrGeneratable` (first half); `exists_phase_end`, `not_ctrGeneratable_class619`, `theorem619NotGeneratable` (second half, `Adversary619.lean`) | proved, both halves; the stream is coded by the list of phase lengths |
| Ex 6.8, 6.10, disjoint pair (Table 1) | `ctrGeneratable_puncturedClass`, `txtGeneratable_puncturedClass`, `ctrGeneratable_augmentedClass`, `not_ctrGeneratable_disjointPair`, `txtGeneratable_disjointPair` | generation memberships proved |

## Open (generation)

* Example 6.17 (consistency is not confusability): not formalized. It follows from
  `ctrGeneratable_iff_confusable_infinite` by checking seven subfamilies of a six-cell class.
* Remark 6.20: not formalized.
* The identification side of Table 1 (not in `TxtId`, not in `CtrId`) is in the diamond file.
## Angluin, Gold and robustness (`Angluin`, `Robust`, `Rates`, `BlockClass`, `Progress`)

| Paper item | Lean name | Status |
|---|---|---|
| Thm 3.5 Gold, informants | `gold_informant` | proved (countable class) |
| Thm 3.6 Angluin, sufficiency | `txtIdentifiable_zero_of_tellTale` | proved |
| Thm 3.6 Angluin, necessity | `tellTale_of_txtIdentifiable_zero` (locking sequences: `exists_lockingSequence`) | proved, needs a countable domain |
| Thm 3.6 iff | `txtIdentifiable_zero_iff_tellTale` | proved |
| `(k+1)`-TxtId implies `k`-TxtId | `TxtIdentifiable.mono_budget` | proved |
| Thm 7.2 text fragility | `coSingleton_not_txtIdentifiable_one` | proved |
| Cor 7.5(b) small holes | `not_txtIdentifiable_of_small_holes` | proved |
| Thm 7.3 co-singleton in Fin-CtrId | `coSingleton_finCtrIdentifiable`, `algorithm1_eventually` | proved (tie-break arbitrary) |
| Example 7.4 trace | `trace_absenceCounts`, `trace_algorithm1` | proved by `decide` |
| Def 7.9, Prop 7.10 no unbounded budget | `IsRateCorrupted`, `exists_rateCorrupted_shared`, `not_identifiable_of_unbounded_rate` | proved (nondecreasing unbounded `φ`, countable domain); sanity `evens_odds_not_identifiable_at_linear_rate` |
| Lemma 4.4(a) (pair crossing both) | `exists_commonCrossing` | proved (distinctness not needed) |
| Lemma 4.9 for honest positives | `viol_ge_card_of_disjoint_holes` | proved, from `charging_disjoint_holes` |
| Prop 7.11 progress beats corruption | `leastViolation_eventually` | proved (least-violation rule over an enumeration; holes pairwise disjoint for distinct members, at most `c` points) |
| Cor 7.5(a) disjoint holes, sufficiency | `finCtrIdentifiable_of_small_disjoint_holes` | proved with bounded holes and infinite supports |
| Cor 7.5(a) full iff | `DisjointHolesCharacterization` | open (Thm 5.2 for `k = Fin` is now proved; what is missing is the case of unbounded holes) |
| Example 7.6 co-`r` classes | `coBlockClass_example` | proved over `ℕ` for every `r ≥ 1` (Fin-CtrId and not `r`-TxtId) |
| Thm 7.8, `k`-CtrId vs `k`-TxtId incomparable | `corrupted_incomparable`, `blockClass_nat`, `blockClass_txtIdentifiable`, `blockClass_not_ctrIdentifiable` | proved over `ℕ` for every `k ≥ 1`; the block class avoids Cor 5.4 by an explicit shared presentation |
| Budgets are monotone | `TxtIdentifiable.anti`, `CtrIdentifiable.anti`, `FinCtrIdentifiable.ctrIdentifiable` | proved |

Notes. Algorithm 1 breaks ties by an arbitrary choice, not by an enumeration, so it is noncomputable
here; the proof works for every tie-break. The text-side theorems take `[Countable X]` where a
presentation must exist. No paper errors were found in these results.

## Defects, charging and identification of classes (`Defects`, `Charging`, `Identification`, `SharedCorrupted`, `UnknownBudget`, `TwoHypotheses`, `RobustTellTales`, `FinIdentification`, `NecessityTellTale`, `TheoremFive2`)

All rows are proved (no sorry, standard axioms only). Domain assumptions beyond the paper:
`[Countable X]` where a stream is built from a countable set, and `ProperClass` (every member
nonempty and not the whole domain), which is the paper's "proper nontrivial".

| Paper item | Lean name | Status |
|---|---|---|
| Lemma 4.2, Cor 4.3 (antipodal cells) | `crosses_all_iff_antipodal`, `exists_sharedPresentation_iff` (in `Contrastive`) | proved |
| Lemma 4.4(b) trichotomy | `pair_trichotomy` | proved |
| Def 4.5 defects | `defect`, `jointDefect` | defined as sets |
| Prop 4.6 defect formula, four rows | `defect_formula_cover`, `defect_formula_sub`, `defect_formula_sup`, `defect_formula_none`, `jointDefect_encard` | proved (rows 1 to 3 need `h, g ≠ univ`) |
| Cor 4.7 eliminability, shared clean presentation | `not_eliminable_iff`, `defect_eq_empty_iff`, `jointDefect_eq_empty_iff`, `sharedClean_iff` | proved |
| Lemma 4.8 charging | `charging`, `charging_core`, `exists_forall_le_viol` | proved |
| Lemma 4.9 disjoint holes | `charging_disjoint_holes` | proved |
| Thm 5.1(a) | `ctrIdentifiable_pair_iff`, `exists_shared_iff` (least budget `⌈κ̄/2⌉` as `κ̄ ≤ 2k`) | proved |
| Thm 5.1(b) | `finCtrIdentifiable_pair_iff`, `not_finCtrIdentifiable_of_ssubset` (adversary for nested pairs) | proved |
| Example after 5.1 (evens, `ℕ \ {1}`) | `evens_notOne_pair` | proved |
| Thm 5.2, finite `k` | `ctrIdentifiable_iff_robust` (necessity of (I): `incomparableOverlap_of_ctrIdentifiable`; of (II): `robustTellTale_of_ctrIdentifiable`; sufficiency: `ctrIdentifiable_of_robust`) | proved |
| Thm 5.2, `k = Fin` | `finCtrIdentifiable_iff` (`incomparableOverlapFin_of_fin`, `noNesting_of_fin`, `finCtrIdentifiable_of_robust`) | proved |
| Cor 5.4 (i) iff (iii) | `ctrIdentifiable_zero_iff` | proved; (ii), the shared-presentation form, is not stated |
| Cor 5.5 | `ctrIdentifiable_subset_txtIdentifiable`, `evens_odds_separation` | proved |
| Cor 5.7 strict budget hierarchy | `hierarchy_example` (`(k+1)`-CtrId ⊊ `k`-CtrId, class by class); `⋂ k-CtrId ⊋ Fin-CtrId` by `evens_notOne_pair` | proved |
| Example 5.3 (pairwise thresholds do not suffice) | not stated | open (Theorem 5.2 shows the mechanism) |

Notes. Charging is stated as `|W| ≤ viol_g + k`, not `viol_g ≥ |W| - k`, to stay in `ℕ`. The
robust tell-tale necessity is proved by a compactness step (`exists_limit_set`, subsequence of
indicator functions in `X → Bool`) and a reduction to Angluin's theorem on the class
`{g \ L} ∪ {f}` (`false_of_approximants`). The sufficiency learner for `k = Fin` uses the least
index with fewest violations over the first `n` hypotheses (Remark 5.8) and is noncomputable here.

## The diamond (`Diamond`)

On UUS classes over `ℕ` (`UUSClass`: countable, proper nontrivial, all supports infinite).

| Paper item | Lean name | Status |
|---|---|---|
| Thm 6.23 `CtrId ⊆ TxtId` | `ctrIdClasses_subset_txtIdClasses` | proved |
| Thm 6.23 `CtrId ⊆ CtrGen` | `ctrIdClasses_subset_ctrGenClasses` (`ctrGeneratable_of_ctrIdentifiable`) | proved |
| Thm 6.23 `TxtId ⊆ TxtGen` | `txtIdClasses_subset_txtGenClasses` (`txtGeneratable_of_txtIdentifiable`) | proved |
| Thm 6.23 `CtrGen ⊆ TxtGen` | `ctrGenClasses_subset_txtGenClasses` | proved assuming `KleinbergMullainathanTheorem` |
| Thm 3.7 Kleinberg and Mullainathan | `KleinbergMullainathanTheorem` (the `Prop`), `Bridges.LearningInTheLimitHallucinationRates.kleinbergMullainathanTheorem` | proved over `ℕ`, from `HallucinationRates.kmCountable` and the dedup converse bridge (`LearningInTheLimitKM.lean`) |
| Table 1, disjoint pair | `disjointPair_separation`, `uusClass_disjointPair` | proved: in `TxtId`, `TxtGen`; not in `CtrId`, `CtrGen` |
| Table 1, punctured supports | `puncturedClass_separation`, `not_txtIdentifiable_puncturedClass`, `uusClass_puncturedClass` | proved: in `CtrGen`, `TxtGen`; not in `TxtId` |
| Table 1, augmented supports | `augmentedClass_separation`, `not_ctrIdentifiable_augmentedClass`, `uusClass_augmentedClass` | proved: in `CtrGen`; not in `CtrId` |
| Thm 6.23 packaged | `diamond` (assuming the `Prop`), `Bridges.LearningInTheLimitHallucinationRates.diamond_unconditional` | proved; the unconditional form lives in the bridge file because the Kleinberg and Mullainathan proof does |
| Non-degeneracy | `ctrIdClasses_nonempty` | sanity check |

Model note. A pair is `Sym2 X`, which also contains one-point pairs `s(x, x)`. The paper's pairs
have two distinct points. All adversary streams of the identification results use genuine two-point
pairs (`coverPairs_not_isDiag`, `adversaryStream_not_isDiag` for Thm 5.2 necessity of (II);
the other adversaries build pairs `s(x, y)` with `x` and `y` on opposite sides of a cut), so
the necessity results hold in the paper's model as well. A one-point pair never crosses a set, so
it counts as corrupt. Thm 5.2 necessity of (II) is proved for `Sym2` identifiers; the adversary
uses only two-point pairs, so it also defeats identifiers that are only required to work on
streams of two-point pairs.
