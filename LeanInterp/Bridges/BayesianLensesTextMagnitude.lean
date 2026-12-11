import LeanInterp.BayesianLenses.Composition
import LeanInterp.TextMagnitude.GenerationKernel
import LeanInterp.TextMagnitude.WorkedExample

/-!
# Bridge: which prompt produced this text? (Smithe and Bradley–Vigneaux)

Bradley and Vigneaux (*The Magnitude of Categories of Texts Enriched by Language Models*,
Section 2.2) read a language model as a channel. Running its step kernel `n` times from a prompt
`x` gives a generated text `y` with probability `π(y | x)` when `y` can be reached in `n` steps
(`TextMagnitude.LanguageModel.iterate_stepKernel_apply`).

Smithe's Bayesian inversion answers the reverse question. Put a prior `ρ` on prompts and observe
a generated text `y`. The **prompt posterior** is the Bayesian inversion of the generation channel
at `ρ`. We prove three facts.

* **Bayes' rule for prompts** (`promptPosterior_apply`). The posterior of `x` is
  `ρ(x) π(y | x)` divided by the probability of `y`, restricted to prompts that reach `y` in `n`
  steps.
* **The posterior lives on prefixes of the text** (`mem_support_promptPosterior`). A prompt that
  cannot be extended to `y` has posterior probability zero.
* **Inverting the generation channel step by step** (`promptPosterior_succ`). Inverting `n + 1`
  steps is inverting the first step, preceded by inverting the last `n` steps at the prior pushed
  through the first. This is Smithe's Theorem 5.2 for the iterated step kernel.

`promptPosterior_example` is a non-degenerate case in the coin model of the paper's worked
example: two different prompts both explain the same terminal text.
-/

noncomputable section

namespace Bridges.BayesianLensesTextMagnitude

open CategoryTheory LeanInterp BayesianLenses TextMagnitude
open scoped ENNReal

universe u

section General

variable {A : Type u} [Fintype A] {N : ℕ} (p : LanguageModel A)

/-- The **prompt posterior** after `n` generation steps: the Bayesian inversion of the `n`-step
generation channel at the prompt prior `ρ`. Given a generated text `y`, it is a distribution over
prompts. -/
def promptPosterior (n : ℕ) (ρ : PMF (Text A N)) : DStoch.of (Text A N) ⟶ DStoch.of (Text A N) :=
  bayesInverse (DStoch.iterate p.stepKernel n) ρ

open Classical in
/-- **Bayes' rule for prompts.** If the text `y` can be generated from the prior, the posterior
probability of a prompt `x` is the prior `ρ(x)` times the generation probability `π(y | x)`, for
prompts that reach `y` in `n` steps, divided by the probability of `y`. -/
theorem promptPosterior_apply (n : ℕ) (ρ : PMF (Text A N)) {y : Text A N}
    (hy : (ρ.bind (DStoch.iterate p.stepKernel n)) y ≠ 0) (x : Text A N) :
    promptPosterior p n ρ y x =
      ((ρ.bind (DStoch.iterate p.stepKernel n)) y)⁻¹ *
        (ρ x * if Text.StepCondition n x y then ENNReal.ofReal (p.prob y x) else 0) := by
  rw [promptPosterior, bayesInverse_apply _ _ hy, p.iterate_stepKernel_apply]

open Classical in
/-- **The posterior lives on prefixes.** A prompt with positive posterior probability is a
prefix of the generated text, and the text is reachable from it in `n` steps. -/
theorem mem_support_promptPosterior (n : ℕ) (ρ : PMF (Text A N)) {y x : Text A N}
    (hy : (ρ.bind (DStoch.iterate p.stepKernel n)) y ≠ 0)
    (hx : x ∈ (promptPosterior p n ρ y).support) : x ≤ y ∧ Text.StepCondition n x y := by
  rw [PMF.mem_support_iff, promptPosterior_apply p n ρ hy] at hx
  by_contra h
  have hc : ¬ Text.StepCondition n x y := fun hc => h ⟨hc.1, hc⟩
  simp [hc] at hx

/-- **Inverting `n + 1` steps of generation** (Smithe Theorem 5.2 for the iterated step kernel).
The posterior over prompts after `n + 1` steps is almost-equal to the following two-stage
inference: first infer the text one step in, from the text after `n` more steps, using the prior
pushed through the first step. Then infer the prompt from that text. -/
theorem promptPosterior_succ (n : ℕ) (ρ : PMF (Text A N)) :
    AlmostEq (ρ.bind (DStoch.iterate p.stepKernel (n + 1)))
      (promptPosterior p (n + 1) ρ)
      (promptPosterior p n (ρ.bind p.stepKernel) ≫ bayesInverse p.stepKernel ρ) := by
  have h := bayesInverse_comp p.stepKernel (DStoch.iterate p.stepKernel n) ρ
  rw [← DStoch.iterate_succ] at h
  exact h

end General

/-! ### A non-degenerate instance in the coin model -/

open WorkedExample

/-- The text `⊥H†` has length 3. -/
theorem len_textHStop : (textHStop : Text Bool N).length = 3 := by
  simp [Text.length, stringLength, textHStop]

/-- The text `⊥H` has length 2. -/
theorem len_textH : (textH : Text Bool N).length = 2 := by
  simp [Text.length, stringLength, textH]


/-- The root is a prefix of `⊥H†`. -/
theorem root_le_stop : Text.root one_le_N ≤ (textHStop : Text Bool N) := Text.root_le one_le_N _


/-- `⊥H` is a prefix of `⊥H†`. -/
theorem textH_le_stop : (textH : Text Bool N) ≤ textHStop := by
  rw [Text.le_iff_of_unfinished (by rfl)]
  simp [textH, textHStop]


/-- In the coin model, `π(⊥H† | ⊥) = 1/2 · 1/4 = 1/8`. -/
theorem prob_stop_root : coinModel.prob textHStop (Text.root one_le_N) = 1 / 8 := by
  rw [coinModel.prob_of_unfinished root_le_stop rfl]
  simp [LanguageModel.stopFactor, textHStop, Text.root, coinModel, coin]
  norm_num


/-- In the coin model, `π(⊥H† | ⊥H) = 1/4`. -/
theorem prob_stop_textH : coinModel.prob textHStop textH = 1 / 4 := by
  rw [coinModel.prob_of_unfinished textH_le_stop rfl]
  simp [LanguageModel.stopFactor, textHStop, textH, coinModel, coin]

/-- The two prompts. -/
def twoPrompts : Finset (Text Bool N) := {Text.root one_le_N, textH}


/-- The root and `⊥H` are different texts, since their lengths differ. -/
theorem root_ne_textH : (Text.root one_le_N : Text Bool N) ≠ textH := by
  intro h
  have := congrArg Text.length h
  rw [Text.root_length, len_textH] at this
  omega

open Classical in
/-- A prior that puts probability one half on each of two prompts. -/
def twoPromptPrior : PMF (Text Bool N) :=
  PMF.ofFinset (fun x => if x ∈ twoPrompts then 2⁻¹ else 0) twoPrompts (by
    rw [twoPrompts, Finset.sum_pair root_ne_textH]
    simp [ENNReal.inv_two_add_inv_two])
    (fun x hx => by simp [hx])

open Classical in
/-- The prior gives the root probability one half. -/
theorem twoPromptPrior_apply_root : twoPromptPrior (Text.root one_le_N) = 2⁻¹ := by
  simp [twoPromptPrior, PMF.ofFinset_apply, twoPrompts]

open Classical in
/-- The prior gives `⊥H` probability one half. -/
theorem twoPromptPrior_apply_textH : twoPromptPrior textH = 2⁻¹ := by
  simp [twoPromptPrior, PMF.ofFinset_apply, twoPrompts]


/-- `⊥H†` is reachable from the root in two steps. -/
theorem cond_root : Text.StepCondition 2 (Text.root one_le_N) (textHStop : Text Bool N) :=
  ⟨root_le_stop, Or.inl (by rw [len_textHStop, Text.root_length])⟩


/-- `⊥H†` is reachable from `⊥H` in two steps, since it is terminal. -/
theorem cond_textH : Text.StepCondition 2 (textH : Text Bool N) textHStop :=
  ⟨textH_le_stop, Or.inr ⟨Or.inl rfl, by rw [len_textHStop, len_textH]; omega⟩⟩

open Classical in
/-- Two steps from the root reach `⊥H†` with probability `1/8`. -/
theorem iterate_two_root :
    DStoch.iterate coinModel.stepKernel 2 (Text.root one_le_N) textHStop =
      ENNReal.ofReal (1 / 8) := by
  rw [coinModel.iterate_stepKernel_apply]
  simp only [cond_root, ↓reduceIte, prob_stop_root]

open Classical in
/-- Two steps from `⊥H` reach `⊥H†` with probability `1/4`. -/
theorem iterate_two_textH :
    DStoch.iterate coinModel.stepKernel 2 textH textHStop = ENNReal.ofReal (1 / 4) := by
  rw [coinModel.iterate_stepKernel_apply]
  simp only [cond_textH, ↓reduceIte, prob_stop_textH]

open Classical in
/-- **A non-degenerate prompt posterior.** In the coin model, with a prior that splits its mass
between the prompts `⊥` and `⊥H`, the terminal text `⊥H†` can come from either prompt. Both
prompts have positive posterior probability, and the text has positive probability, so the
hypothesis of `promptPosterior_apply` holds and the posterior is not a point mass. -/
theorem promptPosterior_example :
    (twoPromptPrior.bind (DStoch.iterate coinModel.stepKernel 2)) textHStop ≠ 0 ∧
    Text.root one_le_N ∈ (promptPosterior coinModel 2 twoPromptPrior textHStop).support ∧
    textH ∈ (promptPosterior coinModel 2 twoPromptPrior textHStop).support ∧
    (Text.root one_le_N : Text Bool N) ≠ textH := by
  have hmarg : (twoPromptPrior.bind (DStoch.iterate coinModel.stepKernel 2)) textHStop ≠ 0 := by
    refine (PMF.mem_support_iff _ _).1 ((PMF.mem_support_bind_iff _ _ _).2
      ⟨Text.root one_le_N, (PMF.mem_support_iff _ _).2 ?_, (PMF.mem_support_iff _ _).2 ?_⟩)
    · rw [twoPromptPrior_apply_root]; simp
    · rw [iterate_two_root]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hinv : ((twoPromptPrior.bind (DStoch.iterate coinModel.stepKernel 2)) textHStop)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (PMF.apply_ne_top _ _)
  refine ⟨hmarg, ?_, ?_, root_ne_textH⟩
  · rw [PMF.mem_support_iff, promptPosterior_apply coinModel 2 _ hmarg, twoPromptPrior_apply_root]
    simp only [cond_root, ↓reduceIte, prob_stop_root]
    refine mul_ne_zero hinv (mul_ne_zero (by simp) ?_)
    exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  · rw [PMF.mem_support_iff, promptPosterior_apply coinModel 2 _ hmarg, twoPromptPrior_apply_textH]
    simp only [cond_textH, ↓reduceIte, prob_stop_textH]
    refine mul_ne_zero hinv (mul_ne_zero (by simp) ?_)
    exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'

end Bridges.BayesianLensesTextMagnitude
