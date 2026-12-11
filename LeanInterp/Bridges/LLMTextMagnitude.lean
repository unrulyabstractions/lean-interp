import LeanInterp.Common.LanguageModel
import LeanInterp.TextMagnitude.GenerationKernel

/-!
# Bridge: a transformer is a Bradley–Vigneaux language model

`LeanInterp.ResidualLM` is a transformer with its residual stream
(`LeanInterp/Common/LanguageModel.lean`). Bradley and Vigneaux (*The magnitude of categories of
texts enriched by language models*, Section 2.2) start from an autoregressive model: a next-symbol
distribution `p(- | ⊥a)` on `A ∪ {†}` for every prompt. This file proves that the first is the
second.

* `toLanguageModel`: the next-symbol distribution of a residual-stream model is the softmax of
  its logits, and it is a Bradley–Vigneaux model. Every definition and theorem of the text
  category, its enrichment over `[0, 1]` and `[0, ∞]`, and its magnitude now applies to a
  transformer through this map.
* `prob_extend_eq_softmax`, `dist_extend_eq`: the probability `π(xc | x)` of one more symbol
  and the text distance `d(x, xc)` are read off the logits. The distance is the surprisal
  `log ∑ exp(logit) - logit(c)`.
* `nextProb_eq_nextProb_iff`: two symbols are equally likely exactly when their logits are
  equal.
* `exampleModel`: a small model with a non-trivial layer, for which the maps above are
  checked on a concrete prompt.

This is a theorem, not an analogy. The map forgets the internals: many residual-stream models
give the same Bradley–Vigneaux model (`toLanguageModel_eq_of_logits_eq`).
-/

noncomputable section

namespace Bridges.LLMTextMagnitude

open LeanInterp TextMagnitude Finset

variable {A : Type*} [Fintype A] {H : Type*} [AddCommMonoid H]

/-- **A transformer is a Bradley–Vigneaux language model.** The next-symbol probability is the
softmax of the logits at the last position. -/
def toLanguageModel (m : ResidualLM A H) : LanguageModel A where
  next := m.nextProb
  next_nonneg := m.nextProb_nonneg
  sum_next := m.sum_nextProb

/-- The next-symbol probability of the model is the softmax of the logits. -/
theorem toLanguageModel_next (m : ResidualLM A H) (prompt : List A) (c : Option A) :
    (toLanguageModel m).next prompt c = softmax (m.logits prompt) c :=
  rfl

/-- Two residual-stream models with the same logits on every prompt are the same
Bradley–Vigneaux model, whatever their internals. -/
theorem toLanguageModel_eq_of_logits_eq {H' : Type*} [AddCommMonoid H'] (m : ResidualLM A H)
    (m' : ResidualLM A H') (h : ∀ prompt, m.logits prompt = m'.logits prompt) :
    toLanguageModel m = toLanguageModel m' := by
  have hnext : ∀ prompt, m.nextProb prompt = m'.nextProb prompt := fun prompt ↦ by
    funext c
    simp only [ResidualLM.nextProb, h prompt]
  have hfun : m.nextProb = m'.nextProb := funext hnext
  unfold toLanguageModel
  congr 1

/-- **One step of generation reads the softmax of the logits.** For an unfinished text `x` below
the cutoff, the probability `π(xc | x)` is the softmax of the logits at the prompt `x`. -/
theorem prob_extend_eq_softmax (m : ResidualLM A H) {N : ℕ} (x : Text A N) (c : Option A)
    (hx : x.finished = false) (hlen : x.length < N) :
    (toLanguageModel m).prob (x.extend c hx hlen) x =
      softmax (m.logits x.body) c :=
  (toLanguageModel m).prob_extend x c hx hlen

/-- **The text distance to a one-step continuation is a surprisal in the logits.** The distance
`d(x, xc) = -ln π(xc | x)` of Section 2.17 equals `log ∑ exp(logit) - logit(c)`. -/
theorem dist_extend_eq (m : ResidualLM A H) {N : ℕ} (x : Text A N) (c : Option A)
    (hx : x.finished = false) (hlen : x.length < N) :
    (toLanguageModel m).dist x (x.extend c hx hlen) =
      ENNReal.ofReal (Real.log (∑ c', Real.exp (m.logits x.body c')) - m.logits x.body c) := by
  have hpos : 0 < ∑ c', Real.exp (m.logits x.body c') :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  rw [LanguageModel.dist, prob_extend_eq_softmax m x c hx hlen, softmax,
    negLog_of_pos (div_pos (Real.exp_pos _) hpos), Real.log_div (Real.exp_pos _).ne' hpos.ne',
    Real.log_exp]
  congr 1
  ring

/-- **Two symbols are equally likely exactly when their logits are equal.** -/
theorem nextProb_eq_nextProb_iff (m : ResidualLM A H) (prompt : List A) (c c' : Option A) :
    m.nextProb prompt c = m.nextProb prompt c' ↔ m.logits prompt c = m.logits prompt c' := by
  have hpos : 0 < ∑ d, Real.exp (m.logits prompt d) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  unfold ResidualLM.nextProb softmax
  rw [div_left_inj₀ hpos.ne', Real.exp_eq_exp]

/-! ### Models that agree on some prompts have the same text distance there -/

/-- Two models give the same probability to appending the tokens `b` to the prompt `a` when they
agree on every prompt `a ++ b.take k` along the way. -/
theorem pathProb_congr (p q : LanguageModel A) (a b : List A)
    (h : ∀ k < b.length, p.next (a ++ b.take k) = q.next (a ++ b.take k)) :
    p.pathProb a b = q.pathProb a b := by
  induction b generalizing a with
  | nil => simp
  | cons c rest ih =>
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.append_nil] at h0
    rw [LanguageModel.pathProb_cons, LanguageModel.pathProb_cons, h0, ih]
    intro k hk
    have := h (k + 1) (by simp; omega)
    simpa [List.append_assoc] using this

/-- **Agreeing on the prompts between `x` and `y` fixes `π(y | x)`.** If two models have the same
next-symbol distribution on every prompt that lies between `x` and `y` in the prefix order, they
give the same probability to growing `x` into `y`. -/
theorem prob_congr (p q : LanguageModel A) {N : ℕ} (x y : Text A N)
    (h : ∀ a, x.body <+: a → a <+: y.body → p.next a = q.next a) :
    p.prob y x = q.prob y x := by
  by_cases hxy : x ≤ y
  · by_cases hx : x.finished = true
    · simp [LanguageModel.prob, hxy, hx]
    · have hx' : x.finished = false := by simpa using hx
      have hpre : x.body <+: y.body := (Text.le_iff_of_unfinished hx').1 hxy
      rw [p.prob_of_unfinished hxy hx', q.prob_of_unfinished hxy hx']
      congr 1
      · refine pathProb_congr p q _ _ fun k hk ↦ h _ ?_ ?_
        · exact List.prefix_append _ _
        · obtain ⟨d, hd⟩ := hpre
          have hdrop : y.body.drop x.body.length = d := by rw [← hd]; simp
          rw [hdrop] at hk ⊢
          rw [← hd]
          exact (List.prefix_append_right_inj _).2 (List.take_prefix k d)
      · unfold LanguageModel.stopFactor
        split_ifs
        · exact congrFun (h _ hpre (List.prefix_refl _)) none
        · rfl
  · rw [p.prob_of_not_le hxy, q.prob_of_not_le hxy]

/-- **The text distance agrees as well.** -/
theorem dist_congr (p q : LanguageModel A) {N : ℕ} (x y : Text A N)
    (h : ∀ a, x.body <+: a → a <+: y.body → p.next a = q.next a) :
    p.dist x y = q.dist x y := by
  rw [LanguageModel.dist, LanguageModel.dist, prob_congr p q x y h]

/-! ### A concrete model

A model over a one-token alphabet whose residual stream is one real number. Its single layer
writes the number of positions it reads, so the stream is not a function of the last token
alone. -/

section Example

/-- The residual-stream model over `Unit` with stream `ℝ`. The embedding of the token is `1`,
the start symbol is `0`, one layer writes the length of the prefix it reads, and the
unembedding scores the token by the stream value and the end symbol by `0`. -/
def exampleModel : ResidualLM Unit ℝ where
  depth := 1
  bos := 0
  embed := fun _ ↦ 1
  layer := fun _ seen ↦ seen.length
  unembed :=
    { toFun := fun h c ↦ c.elim 0 fun _ ↦ h
      map_zero' := by funext c; cases c <;> rfl
      map_add' := fun _ _ ↦ by funext c; cases c <;> simp }

/-- On a prompt of two tokens, the stream at the last position is `1 + 3`: the embedding plus
the length of the prefix `⊥, a, a`. -/
theorem exampleModel_logits_token :
    exampleModel.logits [(), ()] (some ()) = 4 := by
  simp [ResidualLM.logits, ResidualLM.stage, ResidualLM.streamPrefix, ResidualLM.inputStream,
    exampleModel, ResidualLM.lastPosition, List.range_succ]
  norm_num

/-- The end symbol always scores `0`. -/
theorem exampleModel_logits_stop (prompt : List Unit) :
    exampleModel.logits prompt none = 0 := by
  simp [ResidualLM.logits, exampleModel]

/-- The model's distribution on the same prompt is the softmax of `(4, 0)`: the token is
strictly more likely than `†`, so the model is not the uniform one. -/
theorem exampleModel_token_more_likely :
    (toLanguageModel exampleModel).next [(), ()] none <
      (toLanguageModel exampleModel).next [(), ()] (some ()) := by
  change exampleModel.nextProb _ _ < exampleModel.nextProb _ _
  have hne : exampleModel.logits [(), ()] none < exampleModel.logits [(), ()] (some ()) := by
    rw [exampleModel_logits_token, exampleModel_logits_stop]; norm_num
  have hpos : 0 < ∑ d, Real.exp (exampleModel.logits [(), ()] d) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 hne) hpos

end Example

end Bridges.LLMTextMagnitude
