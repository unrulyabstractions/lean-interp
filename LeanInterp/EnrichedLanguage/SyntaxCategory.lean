import LeanInterp.EnrichedLanguage.CartesianClosure
import LeanInterp.TextMagnitude.ModelExamples

/-!
# The syntax category `L` (Section 2.2)

Definition 4 of the paper: `L(x, y) = π(y | x)`, the probability that the text `y` extends the
text `x`. We do not redefine it. Bradley and Vigneaux's category of texts is already the
`[0, 1]`-category `LanguageModel.unitIntervalCategory` (`TextMagnitude/Enrichment.lean`), with
objects the texts `Text A N` and hom `π(y | x) = p.prob y x`. This file reads the paper's
statements about `L` off that category and checks where the two papers differ.

**Where the definitions differ.**

* *The order.* The paper says `x ≤ c` means "`x` is a subtext of `c`", and its examples use
  substrings (`red` extends to `bright red ruby`). Bradley and Vigneaux order texts by prefix.
  Their texts start with `⊥`, and `⊥` occurs only at the start. So on their texts the two
  orders agree (`isInfix_toSymbols_iff`). The orders differ on raw token strings
  (`infix_not_prefix_example`).
* *Termination and cutoff.* Bradley and Vigneaux add an end symbol `†` and a length cutoff `N`.
  The paper has neither. A finished text is maximal in their order.
* *Equation 8.* The paper writes `π(z | y) π(y | x) = π(z | x)` "for all texts". This holds
  when `x ≤ y ≤ z` (`prob_mul`, Equation 6 of Bradley and Vigneaux), and only the inequality
  holds for all triples (`prob_mul_le`). When `y < x = z` the left side is `0` and the right
  side is `1` (`eq_eight_fails`). The paper's next claim that both inequalities of the
  enrichment hold "with equal" is wrong in the same way, and so is the claim in Section 5 that
  `M(x, y) + M(y, z) = M(x, z)` (`triangle_not_equality`). The category itself is fine.

Main declarations: `LanguageModel.syntaxCategory` (Definition 4), `syntaxCategory_isSkeletal`,
`representable_syntax_apply` (Equation 12), `weight_mul_representable_le` (Section 3.2),
`eq_eight_of_chain`, `eq_eight_fails`, `triangle_not_equality`, `not_adjunction_syntax`.
-/

noncomputable section

open scoped unitInterval
open TextMagnitude

namespace EnrichedLanguage

variable {A : Type*} [Fintype A] {N : ℕ} (p : LanguageModel A)

/-- **Definition 4. The syntax category `L`.** The objects are the texts. The hom from `x` to
`y` is `π(y | x)`. It is the enriched category of Proposition 2.16 of Bradley and Vigneaux. -/
abbrev _root_.TextMagnitude.LanguageModel.syntaxCategory : VCategory I (Text A N) :=
  p.unitIntervalCategory

/-- The hom of `L` is the conditional probability `π(y | x)`. -/
@[simp] theorem syntax_hom (x y : Text A N) : (p.syntaxCategory.hom x y : ℝ) = p.prob y x := rfl

/-- `L` is skeletal: if `π(y | x) = π(x | y) = 1` then `x = y`, since each is a prefix of the
other. This makes the Yoneda embedding injective. -/
theorem syntaxCategory_isSkeletal : IsSkeletal (p.syntaxCategory (N := N)) := fun x y hxy hyx =>
  le_antisymm
    (p.le_of_prob_ne_zero (by
      rw [show p.prob y x = 1 from congrArg Subtype.val hxy]; exact one_ne_zero))
    (p.le_of_prob_ne_zero (by
      rw [show p.prob x y = 1 from congrArg Subtype.val hyx]; exact one_ne_zero))

/-- **Equation 12.** The meaning `h^x` of the text `x` is `c ↦ π(c | x)`, which is `0` unless
`x ≤ c`. -/
theorem representable_syntax_apply (x c : Text A N) :
    (representable p.syntaxCategory x c : ℝ) =
      by classical exact if x ≤ c then p.prob c x else 0 := by
  classical
  by_cases h : x ≤ c
  · simp [h]
  · simp [h, p.prob_of_not_le h]

/-- **The Yoneda embedding of texts is injective** (Section 3.2). Different texts have different
meanings. -/
theorem representable_syntax_injective :
    Function.Injective (representable (p.syntaxCategory (N := N))) :=
  representable_injective (syntaxCategory_isSkeletal p)

/-- **Section 3.2, "continuing an expression restricts the contexts".**
`π(y | x) · h^y(c) ≤ h^x(c)`: a text `y` that extends `x` with weight `a` has the contexts of
`x`, scaled by `a`, as an upper bound. -/
theorem weight_mul_representable_le (x y c : Text A N) :
    p.syntaxCategory.hom x y * representable p.syntaxCategory y c ≤
      representable p.syntaxCategory x c :=
  (representable p.syntaxCategory x).mul_le y c |> fun h => by
    simpa [mul_comm] using p.syntaxCategory.hom_mul_hom_le x y c

/-! ### Equation 8 -/

/-- **Equation 8 for chains.** If `x ≤ y ≤ z` then `π(z | y) π(y | x) = π(z | x)`. -/
theorem eq_eight_of_chain {x y z : Text A N} (hxy : x ≤ y) (hyz : y ≤ z) :
    p.prob z y * p.prob y x = p.prob z x := by
  rw [mul_comm]
  exact p.prob_mul hxy hyz

/-- **Equation 8 does not hold for all triples.** If `y < x`, then `π(x | y) π(y | x) = 0`, but
`π(x | x) = 1`. Take `z = x` in Equation 8. -/
theorem eq_eight_fails {x y : Text A N} (hyx : y < x) :
    p.prob x y * p.prob y x ≠ p.prob x x := by
  have h1 : p.prob y x = 0 := p.prob_of_not_le (fun h => absurd hyx (not_lt_of_ge h))
  rw [h1, mul_zero, p.prob_self]
  exact zero_ne_one

/-- **The triangle inequality of `M` is not an equality** (Section 5 says "in fact equalities").
For `y < x`, `d(x, y) + d(y, x) = ∞` but `d(x, x) = 0`. -/
theorem triangle_not_equality {x y : Text A N} (hyx : y < x) :
    p.dist x y + p.dist y x ≠ p.dist x x := by
  have : p.dist x y = ⊤ := p.dist_eq_top_of_not_le (fun h => absurd hyx (not_lt_of_ge h))
  rw [this]
  simp

/-- **Sanity check for `eq_eight_fails`.** For the uniform model on `Bool` with cutoff `2`, the
root `⊥` is strictly below `⊥ true`, so the hypothesis holds. -/
example : ∃ x y : Text Bool 2, y < x ∧
    (LanguageModel.uniform Bool).prob x y * (LanguageModel.uniform Bool).prob y x ≠
      (LanguageModel.uniform Bool).prob x x := by
  have hN : 1 ≤ 2 := by norm_num
  let r : Text Bool 2 := Text.root hN
  have hr : r.finished = false := rfl
  have hl : r.length < 2 := by rw [Text.root_length]; norm_num
  refine ⟨r.extend (some true) hr hl, r, ?_, ?_⟩
  · exact lt_of_le_of_ne (Text.root_le hN _) (fun h => by
      have := congrArg Text.length h
      simp [Text.extend_length, r, Text.root_length] at this)
  · refine eq_eight_fails _ ?_
    exact lt_of_le_of_ne (Text.root_le hN _) (fun h => by
      have := congrArg Text.length h
      simp [Text.extend_length, r, Text.root_length] at this)

/-! ### The adjunction fails for every syntax category -/

/-- **Section 4.4 fails in every language model.** `L̂` is not enriched Cartesian closed. Take
constant copresheaves; the proof of `not_adjunction` applies since `L` has an object. -/
theorem not_adjunction_syntax [Nonempty (Text A N)] :
    ∃ h f g : Copresheaf (p.syntaxCategory (N := N)),
      funHom (product h f) g ≠ funHom h (implication f g) :=
  not_adjunction

end EnrichedLanguage
