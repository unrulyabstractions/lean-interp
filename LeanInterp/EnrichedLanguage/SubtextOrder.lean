import LeanInterp.TextMagnitude.Texts

/-!
# Subtexts versus prefixes (Sections 1.2 and 2.2)

The paper writes `x ≤ y` for "`x` is a subtext of `y`" and illustrates it with substrings: `red`
extends to `bright red ruby`. Bradley and Vigneaux order their texts by prefix. We compare.

* On raw token strings the two orders differ: `[b]` is an infix of `[a, b]` but not a prefix
  (`infix_not_prefix_example`).
* On Bradley and Vigneaux's texts they agree (`isInfix_toSymbols_iff`). Every text starts with
  `⊥`, and `⊥` occurs nowhere else, so an infix that contains `⊥` is a prefix.

So the paper's "subtext" is Bradley and Vigneaux's order once the start symbol is part of a
text. The paper's own examples, which use strings without `⊥`, would give a different, larger
order.
-/

namespace EnrichedLanguage

open TextMagnitude

/-- **The two orders differ on raw token strings.** Over `Bool`, `[false]` is an infix of
`[true, false]`, but not a prefix. -/
theorem infix_not_prefix_example :
    [false] <:+: [true, false] ∧ ¬ [false] <+: [true, false] := by
  refine ⟨⟨[true], [], by simp⟩, ?_⟩
  rintro ⟨t, ht⟩
  simp at ht

variable {A : Type*} {N : ℕ}

/-- The start symbol occurs only at the front of a text. -/
theorem bos_not_mem_tail (y : Text A N) : Symbol.bos ∉ y.toSymbols.tail := by
  unfold Text.toSymbols
  simp only [List.tail_cons, List.mem_append, List.mem_map, reduceCtorEq, and_false,
    exists_false, false_or]
  split_ifs <;> simp

/-- **On texts, the subtext order is the prefix order.** The string of `x` is an infix of the
string of `y` exactly when `x ≤ y`. -/
theorem isInfix_toSymbols_iff {x y : Text A N} :
    x.toSymbols <:+: y.toSymbols ↔ x ≤ y := by
  constructor
  · rintro ⟨pre, suf, h⟩
    cases pre with
    | nil => exact ⟨suf, by simpa using h⟩
    | cons a pre' =>
      exfalso
      have hy : y.toSymbols = Symbol.bos :: y.toSymbols.tail := by simp [Text.toSymbols]
      have hx : x.toSymbols = Symbol.bos :: x.toSymbols.tail := by simp [Text.toSymbols]
      apply bos_not_mem_tail y
      rw [← h]
      rw [hx]
      simp
  · intro hxy
    exact hxy.isInfix

end EnrichedLanguage
