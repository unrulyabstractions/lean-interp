import LeanInterp.HallucinationRates.NoRepetition
import LeanInterp.HallucinationRates.BreadthDefs

/-!
# Breadth without repetitions

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Section 4.2, Theorem 1.7.

**Plain intuition.** Theorem 1.5 separates collections by hallucination rate and breadth when
the generator may repeat strings. Theorem 1.7 gives the same separation when the generator may
not. The collections differ from those of Theorem 1.5.

## Main declarations

* `BetaGeneratableNoRepWithLower`, `BetaGeneratableNoRepWithUpper`: rate `β` and breadth `α`
  together, for a non-repeating generator.
* `TheoremOneSeven`: Theorem 1.7 (stated, open).
-/

namespace LeanInterp.HallucinationRates

variable {U : Type*}

/-- `C` is **`β`-generatable without repetitions with lower density `α`**: one non-repeating
generator `β`-generates `C` and generates with lower density `α`. -/
def BetaGeneratableNoRepWithLower (C : Set (Set U)) (rank : U → ℕ) (β α : ℝ) : Prop :=
  ∃ G : Generator U, G.NoRepeat C ∧ G.RateAtMost C β ∧ G.LowerDensityAtLeast C rank α

/-- `C` is **`β`-generatable without repetitions with upper density `α`**. -/
def BetaGeneratableNoRepWithUpper (C : Set (Set U)) (rank : U → ℕ) (β α : ℝ) : Prop :=
  ∃ G : Generator U, G.NoRepeat C ∧ G.RateAtMost C β ∧ G.UpperDensityAtLeast C rank α

/-- **Theorem 1.7 (open).** For every breadth `α ∈ [0, 1/2]` and rate `β ∈ (0, 1]` there is a
collection `C`, with an ordering `rank` of its universe, that is `β`-generatable without
repetitions with lower density `α`, is not `β'`-generatable without repetitions for any `β' < β`,
and is not `γ`-generatable without repetitions with upper density `α' > α` for any `γ ≤ 1`.

Status: **stated, open.** The proof of the paper builds three gadget collections (Lemmas 4.3 to
4.5, each with its own adversary and a stage-by-stage error count), glues two of them by the
product `C₁ × C₂` (Lemma 4.6), and orders the union of the universes by groups of prescribed
density. None of this is formalized. The clause `(rank '' K).Infinite` rules out a degenerate
order, as for `BreadthHierarchy`. -/
def TheoremOneSeven : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 → ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∃ (U : Type) (C : Set (Set U)) (rank : U → ℕ), (∀ K ∈ C, (rank '' K).Infinite) ∧
      BetaGeneratableNoRepWithLower C rank β α ∧
      (∀ β' : ℝ, β' < β → ¬ BetaGeneratableNoRep C β') ∧
      (∀ α' γ : ℝ, α < α' → γ ≤ 1 → ¬ BetaGeneratableNoRepWithUpper C rank γ α')

end LeanInterp.HallucinationRates
