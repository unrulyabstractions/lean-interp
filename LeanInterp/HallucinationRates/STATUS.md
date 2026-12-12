# Status: hallucination rates in language generation

Paper: Panigrahi, Wei and Zhang, *Hallucination Rates in Language Generation* (arXiv 2607.23361).
Status words: **proved** (a theorem that typechecks), **defined**, **stated, open** (a named `Prop`,
not proved), **sanity check**. Every file builds with no `sorry`, no new axiom and no
`native_decide`.

## Conventions and differences from the paper

* Time starts at `1`. The adversary's enumeration is `e : ℕ → U`, so the paper's `x_t` is `e (t-1)`.
  The enumeration is injective and lists exactly the target language (Section 2.1).
* A `Generator` carries a proof that its output is never an example (Definition 2.1). Lower
  bounds therefore range over valid generators, as in the paper.
* The rate is the literal `limsup` of `|W_t| / t`. `limsup_errorFraction_le_iff` and
  `rateAtMost_iff` unfold it to an explicit `ε`-bound.
* The paper's collections use strings named by tuples. We use pairs `(node, index)` with nodes as
  lists, and 0-indexed sequences. This is a renaming. The hierarchy files live in the namespace
  `LeanInterp.HallucinationRates.Hierarchy`, because their tree has branching `q_i + 1`, while the
  tree of `C₀` is binary.
* In Theorem 1.2 the paper takes sequences with `p_i / q_i ≤ β` and `p_i / q_i → β`. A `Schedule`
  records this as `p k ≤ β q k` and the limit.
* Shared code: none. `LearningInTheLimit` defines the same game for arbitrary presentations; the
  bridge `Bridges/LearningInTheLimitHallucinationRates.lean` relates the two.

## Definitions (Section 2)

| Paper | Lean name | Status |
|---|---|---|
| Adversary enumeration (distinct strings) | `IsEnumeration` | defined |
| Definition 2.1, generator algorithm | `Generator` | defined |
| Correct step, set `W_t` of wrong steps | `Correct`, `errorCount`, `errorFraction` | defined |
| Definition 2.2, generation with finite error | `Generator.FiniteError`, `GeneratableFiniteError` | defined |
| Definition 2.4, `β`-generation in the limit | `Generator.RateAtMost`, `BetaGeneratable` | defined |
| Lemma 2.5 (correct fraction), in the `ε` form | `limsup_errorFraction_le_iff`, `rateAtMost_iff` | proved |
| Finite error is rate `0` | `Generator.FiniteError.rateAtMost_zero`, `betaGeneratable_of_finiteError` | proved |
| Definition 2.6, generation without repetitions | `Generator.NoRepeat`, `BetaGeneratableNoRep` | defined |
| Without repetition, wrong steps are wrong strings, and equal the output strings outside `K` | `outputAt_injOn`, `errorCount_eq_card_wrong`, `errorCount_eq_card_outputs_notMem` | proved |
| `NoRepeat` asks for distinct outputs only on enumerations of languages of `C`, where the paper asks it on every input; only those inputs occur | `Generator.NoRepeat` | defined |

## Section 3, with repetitions

| Paper | Lean name | Status |
|---|---|---|
| Theorem 1.3, the collection of all infinite languages is not `β`-generatable for `β < 1`; the generator never names a correct string | `not_betaGeneratable_allInfinite`, `exists_adversary_never_correct` | proved |
| Lemma 3.2, a string of a language of `C₀` brings its whole block | `block_subset_of_mem` | proved |
| Lemma 3.1, `C₀` is `0`-generatable (errors on `O(√t)` steps) | `treeGenerator_rateAtMost_zero`, `treeCollection_betaGeneratable_zero` | proved |
| Lemma 3.3, `C₀` is not generatable with finite error | `exists_adversary_tree`, `not_generatableFiniteError_treeCollection` | proved |
| **Theorem 1.1**, rate `0` is strictly stronger than finite error | `theorem_1_1` | proved |
| Lemma 3.4, the generator for `C_β` has at most `β t` wrong steps at every time `t` (Lemma 3.6, counted by nodes) | `Hierarchy.Schedule.upperGenerator`, `Hierarchy.fiber_bound`, `Hierarchy.Schedule.errorCount_le`, `Hierarchy.Schedule.betaGeneratable` | proved |
| Lemma 3.7, an adaptive stage adversary makes the last `p_i` steps of each stage wrong, so no `β' < β` works | `Hierarchy.not_correct_stage`, `Hierarchy.not_betaGeneratable_of_lt` | proved |
| **Theorem 1.2**, strict hierarchy by rate, for every `β ∈ (0, 1]` | `Hierarchy.theorem_1_2` | proved |
| Sequences `p_i`, `q_i` with `p_i ≤ β q_i` and `p_i / q_i → β` exist for every `β ∈ (0, 1]` | `Hierarchy.exists_schedule` | proved |
| Sanity: `C_β` contains an explicit infinite language | `Hierarchy.Schedule.explicitLanguage_mem`, `Hierarchy.Schedule.explicitLanguage_infinite` | sanity check |
| Sanity: `C₀` has infinite languages and is uncountable | `rayLanguage_infinite`, `rayLanguage_injective`, `treeCollection_not_countable` | sanity check |
| Kleinberg and Mullainathan: every countable collection of infinite languages is generatable with finite error | `generatableFiniteError_of_countable`, `kmCountable` (the `Prop` is `KMCountable`) | proved, over an infinite universe; the generator is `kmGenerator` (critical languages) |
| Consequence: a collection not generatable with finite error is uncountable | `not_countable_of_not_generatableFiniteError` | proved |

## Breadth (Section 2.2 and Section 3.3)

| Paper | Lean name | Status |
|---|---|---|
| Upper and lower density of a set in a language, for an order given by a (not necessarily injective) rank | `densityCount`, `densityRatio`, `upperDensity`, `lowerDensity` | defined |
| Definition 2.3, generation with upper or lower density `α` | `Generator.UpperDensityAtLeast`, `Generator.LowerDensityAtLeast` | defined |
| Rate and breadth together | `BetaGeneratableWithUpper`, `BetaGeneratableWithLower` | defined |
| Lower density implies upper density | `Generator.LowerDensityAtLeast.upper`, `BetaGeneratableWithLower.upper` | proved |
| Theorem 1.4, a collection generatable with no error and upper density `0` that no generator generates with positive upper density at any rate (the paper's `A` is the powers of two) | `theorem_1_4`, `supersetsOfPowers_generatableFiniteError`, `not_generatable_with_upper_density` | proved |
| Sanity: the adversary's target lies in the collection; the density notion is not constantly zero | `sanity_adversary_target`, `upperDensity_self_nat` | sanity check |
| Theorem 1.5, hierarchy by rate and breadth | `BreadthHierarchy` | stated, open: needs the bin-tree collection `C_{β,α}` (Lemmas 3.8 to 3.10) and an order from a partition of `ℕ` into sets of density `2α`, `0`, `1-2α` |

## Section 4, without repetitions

| Paper | Lean name | Status |
|---|---|---|
| Theorem 1.6, hierarchy without repetitions | `TheoremOneSix` | stated, open: Lemma 4.1 needs the stage-by-stage error bookkeeping with `q_i = o(i)`, Lemma 4.2 an adversary that mirrors the generator and reserves sparse cleanup times |
| Theorem 1.7, breadth hierarchy without repetitions (Lemmas 4.3 to 4.6, product of gadget collections) | `TheoremOneSeven`, `BetaGeneratableNoRepWithLower`, `BetaGeneratableNoRepWithUpper` | stated, open |

## Bridges

| Claim | Lean name | File | Status |
|---|---|---|---|
| Same prefix and seen set as `LearningInTheLimit` | `prefixList_eq_streamPrefix`, `seen_eq_seenAt` | `Bridges/LearningInTheLimitHallucinationRates.lean` (written by the learning-in-the-limit side) | proved |
| Generation in the limit (Kleinberg and Mullainathan) implies finite error here, after repairing repeats | `finiteError_of_generates`, `generatableFiniteError_of_generatableInTheLimit` | same | proved |
| The converse (the adversary may or may not repeat strings, [BPZ26]) | `HallucinationConverse` | same | stated, open |
| Consistency and homogenization: finite error drives the membership-axis deviance to `0`; on Theorem 1.4's collection every generator collapses in breadth, so the collapse is no price of consistency; whether breadth is ever such a price is open | `tendsto_runDeviance_membership_of_finiteError`, `every_generator_collapses`, `ConsistencyCostsBreadth` | `Bridges/ConsistencyHomogenization.lean` | proved; the price question stated, open (rows in `Bridges/STATUS.md`) |
| Breadth price, for the order `rank = id`: no generator has breadth above `1/2`; every witness has level at most `1/2`; the candidate collection and every collection identifiable in the limit are no witness | `le_half_of_upperDensityAtLeast`, `witness_le_half`, `candidate_not_witness`, `identifiable_not_witness` | `Bridges/BreadthPriceCap.lean`, `Bridges/BreadthPrice.lean` | proved; rows in `Bridges/STATUS.md` |
