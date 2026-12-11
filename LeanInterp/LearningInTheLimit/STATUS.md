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
* Theorem 6.19 (countable class all of whose finite subclasses are generatable but which is not):
  not formalized. It needs an adversary that builds an infinite stream by recursion on the
  generator; see `LeanInterp/LearningInTheLimit/GenerationCountable.lean` if present.
* Remark 6.20: not formalized.
* The identification side of Table 1 (not in `TxtId`, not in `CtrId`) is in the diamond file.
