import LeanInterp.LearningInTheLimit.Basic
import LeanInterp.HallucinationRates.Basic

/-!
# Bridge: generation in the limit and generation with finite error

Two formalizations define the same task, generation in the limit of Kleinberg and Mullainathan.

* `LearningInTheLimit` (Li, Han, Jiang, Gao, arXiv 2605.06211, via `Basic.lean`): a generator is a
  function `List X → X`, a presentation is any stream whose range is the language (repeats
  allowed), and success means every output from some round on lies in `K` and is unseen.
* `HallucinationRates` (Panigrahi, Wei, Zhang, arXiv 2607.23361, Definitions 2.1 and 2.2): a
  generator is a function whose output is never one of the examples, an enumeration never
  repeats, and `FiniteError` asks that every step from some time on is correct.

The two differ in exactly two places. First, the second formalization demands injective
enumerations, so its adversary is weaker. Second, its generators must output an unseen string at
every step, which is a syntactic constraint. This file proves what the differences cost.

* `prefixList_eq_streamPrefix`, `seen_eq_seenAt`: the two readings of "the first `t` examples"
  agree.
* `finiteError_of_generates`: on an infinite domain, a generator that generates `K` in the
  `LearningInTheLimit` sense, made to output a fresh string whenever it would repeat, has finite
  error on `K` in the `HallucinationRates` sense.
* `generatableFiniteError_of_generatableInTheLimit`: the same for a class.

The converse needs infinite languages and a deduplication argument. It is `HallucinationConverse`,
proved as `hallucinationConverse` in `LearningInTheLimitKM.lean`.
-/

namespace LeanInterp.Bridges.LearningInTheLimitHallucinationRates

open LeanInterp

variable {U : Type*}

/-- The two lists of the first `t` examples are the same list. -/
theorem prefixList_eq_streamPrefix (e : ℕ → U) (t : ℕ) :
    HallucinationRates.prefixList e t = LearningInTheLimit.streamPrefix e t := by
  unfold HallucinationRates.prefixList LearningInTheLimit.streamPrefix
  apply List.ext_getElem <;> simp

/-- The two sets of seen strings are the same set. -/
theorem seen_eq_seenAt (e : ℕ → U) (t : ℕ) :
    HallucinationRates.seen e t = LearningInTheLimit.seenAt e t := by
  ext x
  rw [← HallucinationRates.mem_prefixList, prefixList_eq_streamPrefix]
  rfl

/-- The `HallucinationRates` generator built from a plain generator `G`: output `G l` unless it
repeats an example, and output a fresh string then. It needs an infinite domain, so a fresh
string always exists. -/
noncomputable def toGenerator [Infinite U] (G : LearningInTheLimit.Generator U) :
    HallucinationRates.Generator U where
  out l := by
    classical exact if G l ∈ l then (Infinite.exists_notMem_finset l.toFinset).choose else G l
  out_notMem l := by
    classical
    by_cases h : G l ∈ l
    · simp only [h, ite_true]
      intro hmem
      exact (Infinite.exists_notMem_finset l.toFinset).choose_spec (List.mem_toFinset.2 hmem)
    · simp [h]

/-- A generator that generates `K` in the limit has finite error on `K`, in the sense of
Definition 2.2 of Panigrahi, Wei and Zhang, after the repair `toGenerator`. -/
theorem finiteError_of_generates [Infinite U] {G : LearningInTheLimit.Generator U}
    {K : Set U} (h : G.Generates K) : (toGenerator G).FiniteError K := by
  intro e he
  obtain ⟨N, hN⟩ := h e he.range_eq
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨hK, hs⟩ := hN t ht
  have hnot : G (LearningInTheLimit.streamPrefix e t) ∉ LearningInTheLimit.streamPrefix e t :=
    hs
  have hout : (toGenerator G).outputAt e t = G (LearningInTheLimit.streamPrefix e t) := by
    classical
    unfold HallucinationRates.Generator.outputAt toGenerator
    rw [prefixList_eq_streamPrefix]
    simp [hnot]
  refine ⟨?_, ?_⟩
  · rw [hout]; exact hK
  · rw [hout, seen_eq_seenAt]; exact hs

/-- A class generatable in the limit is generatable with finite error, on an infinite domain. -/
theorem generatableFiniteError_of_generatableInTheLimit [Infinite U] {C : Set (Set U)}
    (h : LearningInTheLimit.GeneratableInTheLimit C) :
    HallucinationRates.GeneratableFiniteError C :=
  let ⟨G, hG⟩ := h
  ⟨toGenerator G, fun K hK => finiteError_of_generates (hG K hK)⟩

/-- The converse of `generatableFiniteError_of_generatableInTheLimit` for a class of infinite
languages: a generator with finite error on injective enumerations yields a generator in the limit
on all presentations. It is proved as `hallucinationConverse` in `LearningInTheLimitKM.lean`, by
deduplicating the prefix. -/
def HallucinationConverse : Prop :=
  ∀ {U : Type} [Infinite U] (C : Set (Set U)), (∀ K ∈ C, K.Infinite) →
    HallucinationRates.GeneratableFiniteError C → LearningInTheLimit.GeneratableInTheLimit C

end LeanInterp.Bridges.LearningInTheLimitHallucinationRates
