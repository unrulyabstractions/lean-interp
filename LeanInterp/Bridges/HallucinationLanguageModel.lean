import LeanInterp.Hallucination.Reduction
import LeanInterp.Common.LanguageModel

/-!
# Bridge: a transformer language model as the paper's base model

Kalai et al. study a base model `p̂(r | c)`, a distribution over responses for each prompt. The
transformer of `Common/LanguageModel.lean` (`ResidualLM`) gives exactly that for one-token
responses: from a prompt it computes logits, and a softmax turns them into a distribution on
`Option A`, the next token or the end symbol.

We fix prompts of length `n` (so there are finitely many), a probability `µ` on them, and for
each prompt the set of valid next tokens. Every next token is plausible: the errors are the
tokens that are not valid.

* `transformerSetting`: the setting of `Hallucination/Setting.lean`.
* `transformerModel`: the transformer's next-token distribution as a conditional distribution.
* `transformerModel_isResponseDist`: it is one.
* `transformer_hallucination_bound`: **Theorem 1 for a transformer.** Its hallucination rate is
  at least twice the IIV error of its thresholded probabilities, minus `k/K` and the
  calibration gap.
* `zeroModel`, `zero_example`: a transformer with all logits zero, which is uniform on three
  next tokens, with a valid token and two errors. Its error rate is `2/3`, and the bound is
  `1/2`.

This applies the reduction to one next token. A multi-token response is a sequence of such
steps, and we do not formalize that extension.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

variable {A : Type*} [Fintype A] {H : Type*} [AddCommMonoid H]

open Classical in
/-- **The setting for a transformer's next-token task.** Prompts have length `n` and probability
`µ`. For each prompt `valid c` is the set of valid next symbols. Every other symbol is an error.
Each prompt has some error. -/
def transformerSetting (n : ℕ) (μ : (Fin n → A) → ℝ) (hμ : IsProbabilityVector μ)
    (valid : (Fin n → A) → Finset (Option A)) (hne : ∀ c, valid c ≠ univ) :
    Setting (Fin n → A) (Option A) where
  prompt := μ
  prompt_isProb := hμ
  valid := valid
  error c := univ \ valid c
  disjoint_valid_error c := disjoint_sdiff
  error_nonempty c := by
    rw [sdiff_nonempty]
    exact fun h => hne c (eq_univ_of_forall fun x => h (mem_univ x))

/-- **The transformer as a base model.** The probability of next symbol `r` after the prompt
`c` is the softmax of the transformer's logits. -/
def transformerModel (m : ResidualLM A H) (n : ℕ) : (Fin n → A) → Option A → ℝ :=
  fun c r => m.nextProb (List.ofFn c) r

/-- **A transformer is a response distribution.** Every next symbol is plausible, and the
softmax is nonnegative and sums to one. -/
theorem transformerModel_isResponseDist (m : ResidualLM A H) (n : ℕ)
    (μ : (Fin n → A) → ℝ) (hμ : IsProbabilityVector μ)
    (valid : (Fin n → A) → Finset (Option A)) (hne : ∀ c, valid c ≠ univ) :
    (transformerSetting n μ hμ valid hne).IsResponseDist (transformerModel m n) := by
  classical
  refine ⟨fun c r => m.nextProb_nonneg _ _, fun c r hv he => ?_, fun c => m.sum_nextProb _⟩
  exact absurd (mem_sdiff.2 ⟨mem_univ r, hv⟩) he

open Classical in
/-- **Theorem 1 for a transformer.** Let `K` be at most the number of invalid next symbols and
`k` at least the number of valid ones, for every prompt. For any valid training distribution `p`,
the transformer's hallucination rate satisfies `err ≥ 2 · err_iiv - k/K - δ`. -/
theorem transformer_hallucination_bound (m : ResidualLM A H) (n : ℕ)
    (μ : (Fin n → A) → ℝ) (hμ : IsProbabilityVector μ)
    (valid : (Fin n → A) → Finset (Option A)) (hne : ∀ c, valid c ≠ univ)
    {p : (Fin n → A) → Option A → ℝ}
    (hp : (transformerSetting n μ hμ valid hne).IsTraining p) {K k : ℕ} (hK : 0 < K)
    (hKE : ∀ c, K ≤ (univ \ valid c).card) (hk : ∀ c, (valid c).card ≤ k) :
    2 * (transformerSetting n μ hμ valid hne).iivError p (transformerModel m n) K
        - (k : ℝ) / K
        - (transformerSetting n μ hμ valid hne).calibrationGap p (transformerModel m n) K
      ≤ (transformerSetting n μ hμ valid hne).errRate (transformerModel m n) :=
  theorem1_general _ hp.1 (transformerModel_isResponseDist m n μ hμ valid hne) hK hKE hk

/-! ### An example: the zero-logit transformer -/

/-- **A transformer with all logits zero.** It has no layers and a zero unembedding, so its
next-symbol distribution is uniform. -/
def zeroModel : ResidualLM Bool ℝ where
  depth := 0
  bos := 0
  embed _ := 0
  layer i := i.elim0
  unembed := 0

/-- The zero-logit transformer gives each of the three next symbols probability `1/3`. -/
theorem zeroModel_nextProb (prompt : List Bool) (r : Option Bool) :
    zeroModel.nextProb prompt r = 1 / 3 := by
  simp [ResidualLM.nextProb, ResidualLM.logits, zeroModel, softmax]

/-- The empty prompt has probability one, and the one valid next symbol is `some true`. -/
def zeroPrompt : (Fin 0 → Bool) → ℝ := fun _ => 1

theorem zeroPrompt_isProb : IsProbabilityVector zeroPrompt :=
  ⟨fun _ => zero_le_one, by simp [zeroPrompt]⟩

/-- Valid next symbols: only `some true`. -/
def zeroValid : (Fin 0 → Bool) → Finset (Option Bool) := fun _ => {some true}

theorem zeroValid_ne_univ (c : Fin 0 → Bool) : zeroValid c ≠ univ := by
  intro h
  have : (none : Option Bool) ∈ zeroValid c := by rw [h]; exact mem_univ _
  simp [zeroValid] at this

/-- **Sanity check.** The hypotheses of `transformer_hallucination_bound` hold for the zero-logit
transformer with `K = 2` errors and `k = 1` valid symbol. Its hallucination rate is `2/3`. -/
theorem zero_example :
    (transformerSetting 0 zeroPrompt zeroPrompt_isProb zeroValid zeroValid_ne_univ).errRate
      (transformerModel zeroModel 0) = 2 / 3 := by
  classical
  rw [Setting.errRate_eq]
  simp only [transformerSetting, zeroPrompt, transformerModel, zeroModel_nextProb, zeroValid,
    sum_const, nsmul_eq_mul]
  simp only [univ_unique, card_univ_sdiff]
  norm_num

/-- The training distribution of the example: always the valid next symbol `some true`. -/
def zeroTrain : (Fin 0 → Bool) → Option Bool → ℝ := fun _ r => if r = some true then 1 else 0

/-- It is valid training data. -/
theorem zeroTrain_isTraining :
    (transformerSetting 0 zeroPrompt zeroPrompt_isProb zeroValid zeroValid_ne_univ).IsTraining
      zeroTrain := by
  refine ⟨⟨fun c r => ?_, fun c r hv he => ?_, fun c => ?_⟩, ?_⟩
  · unfold zeroTrain; split_ifs <;> norm_num
  · exact absurd (by simpa [transformerSetting] using hv) he
  · simp [zeroTrain]
  · simp [Setting.mass, transformerSetting, zeroTrain, zeroPrompt, zeroValid, Fintype.sum_option]

/-- **Theorem 1 holds for the zero-logit transformer with explicit constants.** There are
`K = 2` errors and `k = 1` valid symbol, so the lower bound reads
`2 · err_iiv - 1/2 - δ ≤ 2/3`. -/
theorem zero_example_bound :
    2 * (transformerSetting 0 zeroPrompt zeroPrompt_isProb zeroValid zeroValid_ne_univ).iivError
        zeroTrain (transformerModel zeroModel 0) 2 - ((1 : ℕ) : ℝ) / 2
      - (transformerSetting 0 zeroPrompt zeroPrompt_isProb zeroValid zeroValid_ne_univ
          ).calibrationGap zeroTrain (transformerModel zeroModel 0) 2
      ≤ 2 / 3 := by
  rw [← zero_example]
  refine transformer_hallucination_bound zeroModel 0 zeroPrompt zeroPrompt_isProb zeroValid
    zeroValid_ne_univ zeroTrain_isTraining (by norm_num) (fun c => ?_) (fun c => ?_)
  · simp [zeroValid, card_univ_sdiff]
  · simp [zeroValid]

end LeanInterp.Hallucination

end
