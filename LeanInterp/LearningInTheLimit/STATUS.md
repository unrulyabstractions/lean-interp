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
| Ex 6.8, 6.10, disjoint pair (Table 1) | `ctrGeneratable_puncturedClass`, `txtGeneratable_puncturedClass`, `ctrGeneratable_augmentedClass`, `not_ctrGeneratable_disjointPair`, `txtGeneratable_disjointPair` | generation memberships proved |

## Open (generation)

* Example 6.17 (consistency is not confusability): not formalized. It follows from
  `ctrGeneratable_iff_confusable_infinite` by checking seven subfamilies of a six-cell class.
* Theorem 6.19 second half, `Theorem619NotGeneratable` (the class `class619` is not generatable):
  open. It needs an adversary that builds an infinite stream phase by phase by recursion on the
  generator. The first half is proved: `finite_confusable_infinite` and
  `finite_subclass_ctrGeneratable` (every finite subclass is generatable).
* Remark 6.20: not formalized.
* The identification side of Table 1 (not in `TxtId`, not in `CtrId`) is in the diamond file.
## Angluin, Gold and robustness (`Angluin.lean`, `Robust.lean`)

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
