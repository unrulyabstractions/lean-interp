import LeanInterp.TextMagnitude.FinalRemarks

/-!
# A worked example: a biased coin that may stop

This file runs the paper's constructions on the smallest interesting case. The alphabet has
two tokens, `true` (heads) and `false` (tails), and the cutoff is `N = 3`. So the texts are

* `⊥`, then `⊥H`, `⊥T`, `⊥†` (length 2),
* then `⊥HH`, `⊥HT`, `⊥H†`, `⊥TH`, `⊥TT`, `⊥T†` (length 3).

The model ignores its prompt. It says heads with probability `1/2`, tails with `1/4`, and
stops with `1/4`.

Main declarations:

* `coinModel`: the language model.
* `textHT`: the text `⊥HT`, with `π(⊥HT | ⊥) = 1/8` (`prob_textHT`).
* `perplexity_textHT`: Section 4's perplexity formula applied to `⊥HT`.
* `diversity_halfHalf`: Section 4's diversity formula on two equally likely outputs.
-/

namespace TextMagnitude

namespace WorkedExample

/-- The next-symbol distribution of the coin: heads `1/2`, tails `1/4`, stop `1/4`. -/
noncomputable def coin : Option Bool → ℝ
  | some true => 1 / 2
  | some false => 1 / 4
  | none => 1 / 4

/-- **The coin model**: a language model on the alphabet `{true, false}` that ignores its
prompt and always uses `coin`. -/
noncomputable def coinModel : LanguageModel Bool where
  next _ c := coin c
  next_nonneg _ c := by cases c with
    | none => norm_num [coin]
    | some b => cases b <;> norm_num [coin]
  sum_next _ := by
    rw [Fintype.sum_option]
    simp [coin]
    norm_num

/-- The cutoff of the example. -/
abbrev N : ℕ := 3

theorem one_le_N : 1 ≤ N := by norm_num

/-- The text `⊥HT`: heads, then tails, not finished. -/
def textHT : Text Bool N := ⟨[true, false], false, by simp [stringLength]⟩

/-- `π(⊥HT | ⊥) = 1/2 · 1/4 = 1/8`. -/
theorem prob_textHT : coinModel.prob textHT (Text.root one_le_N) = 1 / 8 := by
  rw [coinModel.prob_of_unfinished (Text.root_le one_le_N textHT) rfl]
  simp [textHT, Text.root, LanguageModel.stopFactor, coinModel, coin]
  norm_num

/-- **Perplexity of `⊥HT`** (Section 4). The text has two generated symbols, so
`PPL(⊥HT) = 1 / ζ_{1/2}(⊥, ⊥HT) = (1/8)^{-1/2}`. This applies `perplexity_eq_inv_zeta` to a
text where its hypotheses hold. -/
theorem perplexity_textHT :
    coinModel.perplexity textHT = 1 / (1 / 8 : ℝ) ^ (1 / 2 : ℝ) := by
  have hlen : textHT.length = 3 := rfl
  have hpos : 0 < coinModel.prob textHT (Text.root one_le_N) := by
    rw [prob_textHT]; norm_num
  rw [coinModel.perplexity_eq_inv_zeta one_le_N textHT (by rw [hlen]; norm_num) hpos, hlen,
    coinModel.zeta_apply (by norm_num), prob_textHT]
  norm_num

/-- The finished text `⊥H†`. -/
def textHStop : Text Bool N := ⟨[true], true, by simp [stringLength]⟩

/-- The finished text `⊥T†`. -/
def textTStop : Text Bool N := ⟨[false], true, by simp [stringLength]⟩

theorem textHStop_ne_textTStop : textHStop ≠ textTStop := by
  intro h
  have := congrArg Text.body h
  simp [textHStop, textTStop] at this

/-- The weight `1/2` on each of the two finished texts `⊥H†` and `⊥T†`. -/
noncomputable def halfHalf (y : Text Bool N) : ℝ :=
  if y = textHStop ∨ y = textTStop then 1 / 2 else 0

/-- **Diversity of a fair choice between two outputs** (Section 4). The weight `halfHalf`
lives on terminal texts, so its diversity is its Shannon entropy, `ln 2`. This applies
`diversity_eq_shannonEntropy` to a weight with two terminal points in its support. -/
theorem diversity_halfHalf : coinModel.diversity 1 halfHalf = Real.log 2 := by
  rw [coinModel.diversity_eq_shannonEntropy one_pos]
  · unfold shannonEntropy
    rw [Fintype.sum_eq_add textHStop textTStop textHStop_ne_textTStop fun y hy => by
      simp [halfHalf, hy.1, hy.2]]
    simp only [halfHalf, true_or, or_true, ↓reduceIte, Real.negMulLog, one_div, Real.log_inv]
    ring
  · intro y hy
    unfold halfHalf at hy
    split_ifs at hy with h
    · rcases h with rfl | rfl <;> exact Or.inl rfl
    · exact absurd rfl hy

end WorkedExample

end TextMagnitude
