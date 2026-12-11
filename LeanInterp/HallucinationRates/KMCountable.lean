import LeanInterp.HallucinationRates.Basic

/-!
# The Kleinberg-Mullainathan theorem for countable collections

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Section 1, citing Kleinberg and Mullainathan,
"Language generation in the limit" (NeurIPS 2024).

**Plain intuition.** Every countable collection of infinite languages is generatable with finite
error. This is the baseline against which the paper shows that infinite hallucination adds power:
by this theorem a collection that is not generatable with finite error must be uncountable.

We state the theorem and do not prove it. The proof builds, from an enumeration of the collection,
the critical languages, those that are subsets of every earlier consistent language, and outputs
a string of the last critical language. Neither this folder nor `LeanInterp/LearningInTheLimit`
formalizes that argument.

## Main declarations

* `KMCountable`: the theorem as a `Prop` (stated, open).
* `not_countable_of_not_generatableFiniteError`: the consequence used in the paper, assuming
  `KMCountable`.
-/

namespace LeanInterp.HallucinationRates

/-- **Kleinberg and Mullainathan** (stated, open). Every countable collection of infinite languages
over a countably infinite universe, here `ℕ`, is generatable with finite error. -/
def KMCountable : Prop :=
  ∀ C : Set (Set ℕ), C.Countable → (∀ K ∈ C, K.Infinite) → GeneratableFiniteError C

/-- Assuming `KMCountable`, a collection of infinite languages that is not generatable with finite
error is uncountable. This is why the separating collections of the paper are uncountable. -/
theorem not_countable_of_not_generatableFiniteError (h : KMCountable) {C : Set (Set ℕ)}
    (hinf : ∀ K ∈ C, K.Infinite) (hC : ¬ GeneratableFiniteError C) : ¬ C.Countable :=
  fun hc => hC (h C hc hinf)

end LeanInterp.HallucinationRates
