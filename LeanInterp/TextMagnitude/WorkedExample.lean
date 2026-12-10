import LeanInterp.TextMagnitude.FinalRemarks
import LeanInterp.TextMagnitude.MagnitudeFormula
import LeanInterp.TextMagnitude.Counting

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
* `prob_mul_lt`: the composition law of Proposition 2.16 can be strict.
* `perplexity_textHT`: Section 4's perplexity formula applied to `⊥HT`.
* `magnitudeFunction_coin`: `Mag(tM) = 10 - 3 ((1/2)^t + 2 (1/4)^t)` for `t > 0`, by hand
  from Proposition 3.10. At `t = 1` it is `7`, the number of possible outputs.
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

/-- The text `⊥H`. -/
def textH : Text Bool N := ⟨[true], false, by simp [stringLength, N]⟩

/-- The text `⊥HH`. -/
def textHH : Text Bool N := ⟨[true, true], false, by simp [stringLength]⟩

/-- **Composition can lose probability** (Section 2.15, footnotes 3 and 4). From `x = ⊥H`, both
`y = ⊥HH` and `z = ⊥HT` are likely, but `z` does not extend `y`. So
`π(y | x) π(z | y) = 1/2 · 0 < 1/4 = π(z | x)`: the composition law of Proposition 2.16 is a
strict inequality here. -/
theorem prob_mul_lt :
    coinModel.prob textHH textH * coinModel.prob textHT textHH < coinModel.prob textHT textH := by
  have hHH : textH ≤ textHH := (Text.le_iff_of_unfinished rfl).2 ⟨[true], rfl⟩
  have hHT : textH ≤ textHT := (Text.le_iff_of_unfinished rfl).2 ⟨[false], rfl⟩
  have hnot : ¬ textHH ≤ textHT := fun h => by
    have := Text.body_prefix_of_le h
    simp [textHH, textHT] at this
  rw [coinModel.prob_of_not_le hnot, mul_zero, coinModel.prob_of_unfinished hHT rfl]
  simp [textH, textHT, LanguageModel.stopFactor, coinModel, coin]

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

/-- **The magnitude function of the coin model**, by hand. There are `10` texts. The three
non-terminal ones `⊥`, `⊥H`, `⊥T` each contribute `Z(t) = (1/2)^t + (1/4)^t + (1/4)^t` to
Equation 10. So `Mag(tM) = 10 - 3 ((1/2)^t + 2 (1/4)^t)` for every `t > 0`. -/
theorem magnitudeFunction_coin {t : ℝ} (ht : 0 < t) :
    coinModel.magnitudeFunction (N := N) t = 10 - 3 * ((1 / 2 : ℝ) ^ t + 2 * (1 / 4 : ℝ) ^ t) := by
  obtain ⟨hcard, -, hnon⟩ := Text.card_text_bool_three
  rw [coinModel.magnitudeFunction_eq_card_sub_sum ht, hcard]
  have hZ : ∀ x : Text Bool N, ∑ c, coinModel.next x.body c ^ t =
      (1 / 2 : ℝ) ^ t + 2 * (1 / 4 : ℝ) ^ t := fun x => by
    rw [Fintype.sum_option]
    simp [coinModel, coin]
    ring
  simp only [hZ, Finset.sum_const, hnon, nsmul_eq_mul]
  norm_num

/-- **At `t = 1` the coin model has magnitude `7`**, the number `#T(⊥)` of its possible
outputs `⊥HH, ⊥HT, ⊥H†, ⊥TH, ⊥TT, ⊥T†, ⊥†` (Proposition 3.10 at `t = 1`). -/
theorem magnitudeFunction_coin_one : coinModel.magnitudeFunction (N := N) 1 = 7 := by
  rw [magnitudeFunction_coin one_pos, Real.rpow_one, Real.rpow_one]
  norm_num

/-- **The coin model at `t = 2`**: `Mag(2M) = 10 - 3 (1/4 + 2/16) = 71/8`. Since `t > 1`, this
exceeds `#T(⊥) = 7`, as the Introduction predicts for a model with uncertainty. -/
theorem magnitudeFunction_coin_two : coinModel.magnitudeFunction (N := N) 2 = 71 / 8 := by
  rw [magnitudeFunction_coin two_pos, Real.rpow_two, Real.rpow_two]
  norm_num

/-- **Proposition 3.10 gives the same value.** Each non-terminal text has
`H_2(p_x) = 1 - (1/4 + 1/16 + 1/16) = 5/8`, so `(2 - 1) · 3 · 5/8 + #T(⊥) = 15/8 + 7 = 71/8`.
This computes `Mag(2M)` a second way, through the Tsallis entropy form, and matches
`magnitudeFunction_coin_two`. -/
theorem magnitudeFunction_coin_two_via_tsallis :
    coinModel.magnitudeFunction (N := N) 2 = 71 / 8 := by
  obtain ⟨-, hterm, hnon⟩ := Text.card_text_bool_three
  rw [coinModel.magnitudeFunction_eq_tsallis one_le_N two_pos, hterm]
  have hH : ∀ x : Text Bool N, tsallisEntropy 2 (coinModel.next x.body) = 5 / 8 := fun x => by
    unfold tsallisEntropy
    rw [Fintype.sum_option]
    simp [coinModel, coin]
    norm_num
  simp only [hH, Finset.sum_const, hnon, nsmul_eq_mul]
  norm_num

end WorkedExample

end TextMagnitude
