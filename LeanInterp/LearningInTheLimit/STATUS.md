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
| Cor 7.5(a) full iff | `DisjointHolesCharacterization` | open (needs Thm 5.2 for `k = Fin`, and unbounded holes) |
| Example 7.6 co-`r` classes | `coBlockClass_example` | proved over `ℕ` for every `r ≥ 1` (Fin-CtrId and not `r`-TxtId) |
| Thm 7.8, `k`-CtrId vs `k`-TxtId incomparable | `corrupted_incomparable`, `blockClass_nat`, `blockClass_txtIdentifiable`, `blockClass_not_ctrIdentifiable` | proved over `ℕ` for every `k ≥ 1`; the block class avoids Cor 5.4 by an explicit shared presentation |
| Budgets are monotone | `TxtIdentifiable.anti`, `CtrIdentifiable.anti`, `FinCtrIdentifiable.ctrIdentifiable` | proved |

Notes. Algorithm 1 breaks ties by an arbitrary choice, not by an enumeration, so it is noncomputable
here; the proof works for every tie-break. The text-side theorems take `[Countable X]` where a
presentation must exist. No paper errors were found in these results.
