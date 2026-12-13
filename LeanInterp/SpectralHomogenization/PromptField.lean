import LeanInterp.Homogenization.Simpson

/-!
# Prompt fields: diversity within prompts and disagreement between them

A **prompt field** is a model seen across many prompts at once. It has a law on prompts, the
**prompt weight** `π`, and at each prompt `x` a law `p(x)` on responses. Its **pooled law**
draws a prompt from `π`, then a response from `p(x)`.

Fix a behavior characterization `B`. We measure three quantities, each a mean square deviance
`E[∂²]` of the paper (Rios-Sialer, Section 4 and Appendix B.9.3).

* **Within** is `∑ₓ π(x) E_{p(x)}[∂_x²]`. It is the average diversity at single prompts.
* **Between** is `∑ₓ π(x) RMS(μ_x − μ)²`. It is the spread of the per-prompt defaults `μ_x`
  around the pooled default `μ`.
* **Pooled** is `E[∂²]` of the pooled law, measured from the pooled default.

The law of total variance says pooled equals within plus between. Every result of this folder
reads a dynamics through this split. A filter across prompts moves diversity from between to
within. Finite-sample refitting removes it from the pool.

The definitions reuse the Homogenization library: `withinPromptSpread`, `betweenPromptSpread`,
`meanSqDeviance` and its decomposition `meanSqDeviance_bind_eq`.

## Main declarations

* `PromptField`: a prompt weight and a response law at each prompt.
* `PromptField.within`, `PromptField.between`, `PromptField.pooled`: the three quantities.
* `PromptField.pooled_eq_within_add_between`: pooled equals within plus between.
* `PromptField.coinField_split`: a field where both terms are positive.
-/

namespace LeanInterp.SpectralHomogenization

open LeanInterp.Homogenization

variable {X Y : Type*} {n : ℕ}

/-- **A prompt field.** A law `weight` on prompts and, at each prompt `x`, a law `law x` on
responses. It is a model observed across a population of prompts. -/
structure PromptField (X Y : Type*) where
  /-- The prompt weight `π`: how often each prompt is asked. -/
  weight : PMF X
  /-- The response law `p(x)` of the model at prompt `x`. -/
  law : X → PMF Y

namespace PromptField

/-- **The pooled law** of a prompt field: draw a prompt from the weight, then a response from
the law at that prompt. -/
noncomputable def pooledLaw (F : PromptField X Y) : PMF Y :=
  F.weight.bind F.law

/-- **The global default** `μ = ∑ₓ π(x) μ_x`: the weighted average of the per-prompt default
behaviors. It is the default behavior of the pooled law (`defaultBehavior_bind`). -/
noncomputable def globalDefault (F : PromptField X Y) (B : BehaviorCharacterization Y n) :
    Fin n → ℝ :=
  globalDefaultBehavior F.weight F.law B

/-- **Within**, `∑ₓ π(x) E_{p(x)}[∂_x²]`: the average diversity at single prompts. Each response
is measured from the default of its own prompt. -/
noncomputable def within (F : PromptField X Y) (B : BehaviorCharacterization Y n) : ℝ :=
  withinPromptSpread F.weight F.law B

/-- **Between**, `∑ₓ π(x) RMS(μ_x − μ)²`: how far the per-prompt defaults spread around the
global default. It is zero exactly when the prompts agree on average. -/
noncomputable def between (F : PromptField X Y) (B : BehaviorCharacterization Y n) : ℝ :=
  betweenPromptSpread F.weight F.law B

/-- **Pooled**, the mean square deviance `E[∂²]` of the pooled law, measured from the global
default. -/
noncomputable def pooled (F : PromptField X Y) (B : BehaviorCharacterization Y n) : ℝ :=
  meanSqDeviance F.pooledLaw B

/-- **Pooled equals within plus between.** This is the law of total variance for a prompt
field, `meanSqDeviance_bind_eq` read in the field's terms. -/
theorem pooled_eq_within_add_between [Finite X] [Finite Y] (F : PromptField X Y)
    (B : BehaviorCharacterization Y n) : F.pooled B = F.within B + F.between B :=
  meanSqDeviance_bind_eq F.weight F.law B

/-- Between is nonnegative. -/
theorem between_nonneg [Finite X] (F : PromptField X Y) (B : BehaviorCharacterization Y n) :
    0 ≤ F.between B :=
  betweenPromptSpread_nonneg F.weight F.law B

/-- Within is at most pooled. The gap is the between term. -/
theorem within_le_pooled [Finite X] [Finite Y] (F : PromptField X Y)
    (B : BehaviorCharacterization Y n) : F.within B ≤ F.pooled B :=
  withinPromptSpread_le_meanSqDeviance_bind F.weight F.law B

/-- **A field where both terms are positive.** Two equally weighted prompts each flip a biased
coin, with the biases of `modelB` from the Simpson file. Within is `9/100`, between is `4/25`,
and pooled is their sum `1/4`. -/
theorem coinField_split :
    let F : PromptField Bool Bool := ⟨uniformResponses Bool, modelB⟩
    F.within evenSplit = 9 / 100 ∧ F.between evenSplit = 4 / 25 ∧
      F.pooled evenSplit = 1 / 4 := by
  obtain ⟨-, -, hw, hb⟩ := simpson_reversal_split
  refine ⟨hw, hb, ?_⟩
  rw [pooled_eq_within_add_between]
  simp only [within, between, hw, hb]
  norm_num

end PromptField

end LeanInterp.SpectralHomogenization
