import LeanInterp.HallucinationRates.Basic

/-!
# Generation without repetitions

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Section 2.4 and Section 4.

**Plain intuition.** A generator may normally name the same unseen string again and again. A low
hallucination rate then does not bound the number of distinct wrong strings: the generator can
repeat correct strings often and wrong ones rarely. In **generation without repetitions** the
generator must name a new string at every step. Time steps and output strings are then in
bijection, so the fraction of wrong steps is the fraction of wrong strings among the outputs.

## Main declarations

* `Generator.NoRepeat G C`: `G` never repeats an output on any enumeration of a language of `C`.
* `BetaGeneratableNoRep C β`: some non-repeating generator `β`-generates `C` (Section 2.4).
* `outputAt_injOn`: a non-repeating generator names `t` distinct strings in `t` steps.
* `errorCount_eq_card_wrong`: the wrong steps correspond to the wrong strings.
* `TheoremOneSix`: Theorem 1.6 (stated, open).
-/

namespace LeanInterp.HallucinationRates

variable {U : Type*}

/-- `G` **does not repeat** (Definition 2.6): on every enumeration of every language of `C`, the
generator names a different string at every time step. -/
def Generator.NoRepeat (G : Generator U) (C : Set (Set U)) : Prop :=
  ∀ K ∈ C, ∀ e, IsEnumeration K e →
    ∀ s t, 1 ≤ s → s < t → G.outputAt e s ≠ G.outputAt e t

/-- The collection `C` is **`β`-generatable in the limit without repetitions**: one generator that
never repeats a string `β`-generates `C`. -/
def BetaGeneratableNoRep (C : Set (Set U)) (β : ℝ) : Prop :=
  ∃ G : Generator U, G.NoRepeat C ∧ G.RateAtMost C β

/-- Without repetitions the generator names `t` distinct strings in the first `t` steps. -/
theorem outputAt_injOn {G : Generator U} {C : Set (Set U)} (hG : G.NoRepeat C) {K : Set U}
    (hK : K ∈ C) {e : ℕ → U} (he : IsEnumeration K e) (t : ℕ) :
    Set.InjOn (G.outputAt e) (Set.Icc 1 t) := by
  intro s hs s' hs' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hG K hK e he s s' hs.1 hlt h
  · exact hG K hK e he s' s hs'.1 hlt h.symm

open Classical in
/-- **Wrong steps are wrong strings.** Without repetitions, the number of wrong steps up to `t`
equals the number of distinct output strings, among the first `t`, that are not correct unseen
strings of the target at the time they were named. This is the reason the paper studies this
model: the hallucination rate is then the fraction of wrong strings in the output set. -/
theorem errorCount_eq_card_wrong {G : Generator U} {C : Set (Set U)} (hG : G.NoRepeat C)
    {K : Set U} (hK : K ∈ C) {e : ℕ → U} (he : IsEnumeration K e) (t : ℕ) :
    errorCount K e G t =
      (((Finset.Icc 1 t).filter fun s => ¬ Correct K e G s).image (G.outputAt e)).card := by
  classical
  unfold errorCount
  symm
  refine Finset.card_image_of_injOn ?_
  intro s hs s' hs' h
  have hs1 := Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1
  have hs1' := Finset.mem_Icc.1 (Finset.mem_filter.1 hs').1
  exact outputAt_injOn hG hK he t ⟨hs1.1, hs1.2⟩ ⟨hs1'.1, hs1'.2⟩ h

/-- **Theorem 1.6** (stated, open). For every `β ∈ (0, 1]` there is a collection that is
`β`-generatable in the limit without repetitions but not `β'`-generatable without repetitions
for any `β' < β`. The paper's collection is all languages taking exactly `2 q_i - p_i` strings
from the `i`th box of `2 q_i` strings. The upper bound (Lemma 4.1) needs a stage-by-stage
bookkeeping of errors with the extra growth condition `q_i = o(i)`, and the lower bound
(Lemma 4.2) needs an adversary that mirrors the generator, declares its first `p_i` outputs in
each box wrong, and reserves a sparse set of cleanup times. Neither is formalized. -/
def TheoremOneSix : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : Set (Set ℕ),
    BetaGeneratableNoRep C β ∧ ∀ β' < β, ¬ BetaGeneratableNoRep C β'

end LeanInterp.HallucinationRates
