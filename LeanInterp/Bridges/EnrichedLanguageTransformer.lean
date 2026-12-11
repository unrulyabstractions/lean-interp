import LeanInterp.Bridges.LLMTextMagnitude
import LeanInterp.EnrichedLanguage.SyntaxCategory

/-!
# Bridge: how the semantics of a transformer depends on its logits

Terms. The **logits** of a prompt `a` are the transformer's scores for the next symbol. The
**cutoff** `N` bounds the number of symbols of a text, counting `⊥` and `†`. `|a|` is the number
of tokens of the prompt `a`. The **syntax category** is the `[0, 1]`-category of texts with hom
`π(y | x)`.

A transformer (`LeanInterp.ResidualLM`) is a Bradley–Vigneaux language model
(`toLanguageModel`). That model gives the syntax category `L` of
Bradley, Terilla and Vlassopoulos, hence the semantic category `L̂` of copresheaves. We ask what
in the transformer `L̂` depends on.

* **Only the logits, and only up to a shift per prompt.** The softmax ignores a constant added to
  all logits of a prompt (`softmax_add_const`). So two transformers whose logits differ by a
  constant on each prompt have the same syntax category and the same `L̂`
  (`syntaxCategory_eq_of_logit_shift`).
* **Exactly that.** For cutoff `N`, the syntax categories of two transformers agree if and only
  if their logits agree up to a shift on every prompt `a` with `|a| + 2 ≤ N`
  (`syntaxCategory_eq_iff_logit_shift`). Only those prompts matter. A prompt of length `N - 1`
  never serves as a prompt of a hom.
* **`L̂` sees all of it.** The hom of `L̂` between representables is the hom of `L`, reversed
  (Corollary 1). So if two transformers have the same hom between all representables, they have
  the same syntax category and the same logits up to shifts
  (`logit_shift_of_representable_hom_eq`).
* **Stability.** If the logits of two transformers differ by at most `ε` at a prompt, the
  next-symbol probabilities differ by a factor of at most `e^{2ε}`
  (`softmax_le_exp_two_mul`). We do not formalize the resulting bound on the text distance.
-/

noncomputable section

open scoped unitInterval
open LeanInterp TextMagnitude EnrichedLanguage Finset
open Bridges.LLMTextMagnitude (toLanguageModel exampleModel)

namespace Bridges.EnrichedLanguageTransformer

variable {A : Type*} [Fintype A] {H : Type*} [AddCommMonoid H]

/-! ### The softmax and constant shifts -/

/-- **The softmax ignores a constant shift.** -/
theorem softmax_add_const {S : Type*} [Fintype S] (score : S → ℝ) (k : ℝ) :
    softmax (fun c => score c + k) = softmax score := by
  funext c
  unfold softmax
  simp only [Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos k).ne']

/-- **Softmax determines the scores up to a constant.** If two score vectors have the same
softmax, they differ by a constant. -/
theorem exists_const_of_softmax_eq {S : Type*} [Fintype S] [Nonempty S] {s s' : S → ℝ}
    (h : softmax s = softmax s') : ∃ k, ∀ c, s' c = s c + k := by
  have hZ : 0 < ∑ d, Real.exp (s d) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hZ' : 0 < ∑ d, Real.exp (s' d) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  refine ⟨Real.log (∑ d, Real.exp (s' d)) - Real.log (∑ d, Real.exp (s d)), fun c => ?_⟩
  have hc := congrFun h c
  unfold softmax at hc
  have := congrArg Real.log hc
  rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_div (Real.exp_pos _).ne' hZ'.ne',
    Real.log_exp, Real.log_exp] at this
  linarith

/-- **Stability of the softmax.** If every score moves by at most `ε`, every probability changes
by at most the factor `e^{2ε}`. -/
theorem softmax_le_exp_two_mul {S : Type*} [Fintype S] [Nonempty S] {s s' : S → ℝ} {ε : ℝ}
    (h : ∀ c, |s' c - s c| ≤ ε) (c : S) :
    softmax s' c ≤ Real.exp (2 * ε) * softmax s c := by
  have hZ : 0 < ∑ d, Real.exp (s d) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hup : Real.exp (s' c) ≤ Real.exp ε * Real.exp (s c) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h c)).2])
  have hdown : Real.exp (-ε) * ∑ d, Real.exp (s d) ≤ ∑ d, Real.exp (s' d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h d)).1])
  unfold softmax
  have hpos : 0 < Real.exp (-ε) * ∑ d, Real.exp (s d) := mul_pos (Real.exp_pos _) hZ
  calc Real.exp (s' c) / ∑ d, Real.exp (s' d)
      ≤ (Real.exp ε * Real.exp (s c)) / (Real.exp (-ε) * ∑ d, Real.exp (s d)) :=
        div_le_div₀ (by positivity) hup hpos hdown
    _ = Real.exp (2 * ε) * (Real.exp (s c) / ∑ d, Real.exp (s d)) := by
        have : Real.exp (2 * ε) = Real.exp ε / Real.exp (-ε) := by
          rw [← Real.exp_sub]; ring_nf
        rw [this]
        field_simp

/-! ### The syntax category of a transformer -/

/-- **A shift of the logits changes nothing.** If the logits of `m'` are those of `m` plus a
constant on each prompt, the two transformers are the same Bradley–Vigneaux model. -/
theorem toLanguageModel_eq_of_logit_shift {H' : Type*} [AddCommMonoid H'] (m : ResidualLM A H)
    (m' : ResidualLM A H')
    (h : ∀ a, ∃ k, ∀ c, m'.logits a c = m.logits a c + k) :
    toLanguageModel m = toLanguageModel m' := by
  have hnext : ∀ a, m.nextProb a = m'.nextProb a := fun a => by
    obtain ⟨k, hk⟩ := h a
    have : m'.logits a = fun c => m.logits a c + k := funext hk
    simp only [ResidualLM.nextProb, this, softmax_add_const]
  unfold toLanguageModel
  congr 1
  exact funext hnext

/-- **The syntax category, and so the semantic category, only sees the logits up to a shift per
prompt.** -/
theorem syntaxCategory_eq_of_logit_shift {H' : Type*} [AddCommMonoid H'] {N : ℕ}
    (m : ResidualLM A H) (m' : ResidualLM A H')
    (h : ∀ a, ∃ k, ∀ c, m'.logits a c = m.logits a c + k) :
    (toLanguageModel m).syntaxCategory (N := N) =
      (toLanguageModel m').syntaxCategory (N := N) := by
  rw [toLanguageModel_eq_of_logit_shift m m' h]

/-! ### Exactly which prompts matter -/

/-- **Agreeing on the prompts that a hom uses fixes the hom.** Only prompts `a` with
`|a| + 2 ≤ N` can occur: a prompt of length `N - 1` has no room for a next symbol. This sharpens
`Bridges.LLMTextMagnitude.prob_congr`, which also asks for agreement at such a prompt. -/
theorem prob_congr_of_length (p q : LanguageModel A) {N : ℕ} (x y : Text A N)
    (h : ∀ a, x.body <+: a → a <+: y.body → a.length + 2 ≤ N → p.next a = q.next a) :
    p.prob y x = q.prob y x := by
  by_cases hxy : x ≤ y
  · by_cases hx : x.finished = true
    · simp [LanguageModel.prob, hxy, hx]
    · have hx' : x.finished = false := by simpa using hx
      have hpre : x.body <+: y.body := (Text.le_iff_of_unfinished hx').1 hxy
      have hlen := y.length_le
      have hlen' : x.body.length ≤ y.body.length := hpre.length_le
      rw [p.prob_of_unfinished hxy hx', q.prob_of_unfinished hxy hx']
      congr 1
      · refine Bridges.LLMTextMagnitude.pathProb_congr p q _ _ fun k hk ↦ h _ ?_ ?_ ?_
        · exact List.prefix_append _ _
        · obtain ⟨d, hd⟩ := hpre
          have hdrop : y.body.drop x.body.length = d := by rw [← hd]; simp
          rw [hdrop] at hk ⊢
          rw [← hd]
          exact (List.prefix_append_right_inj _).2 (List.take_prefix k d)
        · simp only [List.length_append, List.length_take, List.length_drop] at hk ⊢
          simp only [stringLength] at hlen
          have := Bool.toNat_le y.finished
          omega
      · unfold LanguageModel.stopFactor
        split_ifs with hf
        · refine congrFun (h _ hpre (List.prefix_refl _) ?_) none
          simp only [stringLength, hf, Bool.toNat_true] at hlen
          omega
        · rfl
  · rw [p.prob_of_not_le hxy, q.prob_of_not_le hxy]

/-- Equal syntax categories force equal next-symbol distributions on every prompt `a` with
`|a| + 2 ≤ N`. -/
theorem next_eq_of_syntaxCategory_eq {N : ℕ} (p q : LanguageModel A)
    (h : p.syntaxCategory (N := N) = q.syntaxCategory (N := N)) (a : List A)
    (ha : a.length + 2 ≤ N) : p.next a = q.next a := by
  funext c
  have hlen : stringLength a false ≤ N := by simp [stringLength]; omega
  let x : Text A N := ⟨a, false, hlen⟩
  have hl : x.length < N := by simp [x, Text.length, stringLength]; omega
  have hhom := congrArg (fun C => ((C.hom x (x.extend c rfl hl) : I) : ℝ)) h
  simpa [LanguageModel.prob_extend] using hhom

/-- **The syntax category of a transformer is determined by its logits up to a shift per prompt,
and determines them.** For cutoff `N`, two transformers have the same syntax category exactly
when, on every prompt `a` with `|a| + 2 ≤ N`, their logits differ by a constant. -/
theorem syntaxCategory_eq_iff_logit_shift {H' : Type*} [AddCommMonoid H'] {N : ℕ}
    (m : ResidualLM A H) (m' : ResidualLM A H') :
    (toLanguageModel m).syntaxCategory (N := N) =
        (toLanguageModel m').syntaxCategory (N := N) ↔
      ∀ a : List A, a.length + 2 ≤ N → ∃ k, ∀ c, m'.logits a c = m.logits a c + k := by
  constructor
  · intro h a ha
    have hn := next_eq_of_syntaxCategory_eq _ _ h a ha
    exact exists_const_of_softmax_eq hn
  · intro h
    have key : ∀ x y : Text A N, (toLanguageModel m).prob y x =
        (toLanguageModel m').prob y x := fun x y =>
      prob_congr_of_length _ _ x y fun a _ _ ha => by
        obtain ⟨k, hk⟩ := h a ha
        have : m'.logits a = fun c => m.logits a c + k := funext hk
        change m.nextProb a = m'.nextProb a
        simp only [ResidualLM.nextProb, this, softmax_add_const]
    refine VCategory_ext fun x y => Subtype.ext (key x y)

/-- **The semantic category sees the logits.** If `Ĉ(h^x, h^y)` agrees for all pairs of texts
in two transformers, their logits agree up to a shift on every short prompt. The hom between
representables is the syntax hom, reversed (Corollary 1), so nothing is lost. -/
theorem logit_shift_of_representable_hom_eq {H' : Type*} [AddCommMonoid H'] {N : ℕ}
    (m : ResidualLM A H) (m' : ResidualLM A H')
    (h : ∀ x y : Text A N,
      funHom (representable (toLanguageModel m).syntaxCategory x)
          (representable (toLanguageModel m).syntaxCategory y) =
        funHom (representable (toLanguageModel m').syntaxCategory x)
          (representable (toLanguageModel m').syntaxCategory y)) :
    ∀ a : List A, a.length + 2 ≤ N → ∃ k, ∀ c, m'.logits a c = m.logits a c + k := by
  refine (syntaxCategory_eq_iff_logit_shift m m').1 ?_
  refine VCategory_ext fun x y => ?_
  have := h y x
  rwa [yoneda_hom, yoneda_hom] at this

/-! ### Sanity checks -/

/-- **Sanity check for `softmax_le_exp_two_mul`.** Scores `0, 0` move to `0, 1`: a move of
exactly `ε = 1`, so the hypothesis is tight and the bound is not trivial. -/
example : softmax (fun c : Bool => if c then (1 : ℝ) else 0) true ≤
    Real.exp (2 * 1) * softmax (fun _ : Bool => (0 : ℝ)) true :=
  softmax_le_exp_two_mul (fun c => by cases c <;> simp) true

/-- **Sanity check for `syntaxCategory_eq_iff_logit_shift`.** The transformer of
`Bridges.LLMTextMagnitude.exampleModel` has logits that depend on the prompt length, so it is
not a constant model. It meets the shift condition with itself (`k = 0`), and the theorem
returns equality of its syntax category with cutoff `4`. -/
example :
    (toLanguageModel exampleModel).syntaxCategory (N := 4) =
      (toLanguageModel exampleModel).syntaxCategory (N := 4) :=
  (syntaxCategory_eq_iff_logit_shift _ _).2 fun a _ => ⟨0, fun c => by simp⟩

end Bridges.EnrichedLanguageTransformer
