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
  lists, and 0-indexed sequences. This is a renaming.
* Shared code: none. `LearningInTheLimit` defines the same game for arbitrary presentations; the
  bridge `Bridges/HallucinationRatesLearningInTheLimit.lean` relates the two.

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
| Without repetition, wrong steps are wrong strings | `outputAt_injOn`, `errorCount_eq_card_wrong` | proved |

## Section 3, with repetitions

| Paper | Lean name | Status |
|---|---|---|
| Theorem 1.3, the collection of all infinite languages is not `β`-generatable for `β < 1`; the generator never names a correct string | `not_betaGeneratable_allInfinite`, `exists_adversary_never_correct` | proved |
| Lemma 3.2, a string of a language of `C₀` brings its whole block | `block_subset_of_mem` | proved |
| Lemma 3.1, `C₀` is `0`-generatable (errors on `O(√t)` steps) | `treeGenerator_rateAtMost_zero`, `treeCollection_betaGeneratable_zero` | proved |
| Lemma 3.3, `C₀` is not generatable with finite error | `exists_adversary_tree`, `not_generatableFiniteError_treeCollection` | proved |
| **Theorem 1.1**, rate `0` is strictly stronger than finite error | `theorem_1_1` | proved |
| Sanity: `C₀` has infinite languages and is uncountable | `rayLanguage_infinite`, `rayLanguage_injective`, `treeCollection_not_countable` | sanity check |
| Kleinberg and Mullainathan: every countable collection is generatable with finite error | `KMCountable` | stated, open: the proof needs the critical-language argument, which neither this folder nor `LearningInTheLimit` proves |

## Section 4, without repetitions

| Paper | Lean name | Status |
|---|---|---|
| Theorem 1.6, hierarchy without repetitions | `TheoremOneSix` | stated, open |

## Bridges

| Claim | Lean name | File | Status |
|---|---|---|---|
| Same prefix and seen set as `LearningInTheLimit` | `prefixList_eq_streamPrefix`, `seen_eq_seenAt` | `Bridges/LearningInTheLimitHallucinationRates.lean` (written by the learning-in-the-limit side) | proved |
| Generation in the limit (Kleinberg and Mullainathan) implies finite error here, after repairing repeats | `finiteError_of_generates`, `generatableFiniteError_of_generatableInTheLimit` | same | proved |
| The converse (the adversary may or may not repeat strings, [BPZ26]) | `HallucinationConverse` | same | stated, open |
