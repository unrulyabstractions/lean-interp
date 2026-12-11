import LeanInterp.Homogenization.PlugIn
import LeanInterp.Homogenization.PopulationsGroup
import LeanInterp.Homogenization.PopulationsVariance

/-!
# Simpson's paradox for homogenization (Rios-Sialer, Section 4 and Appendix B.9.3)

The paper measures homogenization at one prompt. The **default** `μ_x` at prompt `x` is the
average score vector `E[B(y)]` of the model's responses there. The **deviance** of a response is
`∂_x(y) = RMS(B(y) − μ_x)`, with `RMS(v) = √(∑ᵢ vᵢ² / n)`.

An evaluation often pools prompts. It draws a prompt `x` with weight `w(x)`, then a response from
the model's law `P_x` at that prompt. It measures every response from the one pooled default
`μ = ∑ₓ w(x) μ_x`. The pooled law is the mixture
`P = ∑ₓ w(x) P_x`. In Lean it is `U.bind llm`: draw `x` from the prompt law `U` (with `U x = w(x)`),
then `y` from the model's law `llm x`.

The mean square deviance of the pooled law splits as a law of total variance:

  `E_P[∂²] = ∑ₓ w(x) E_{P_x}[∂_x²] + ∑ₓ w(x) RMS(μ_x − μ)²`   (within plus between).

The within term is the average diversity at single prompts. The between term is the spread of the
per-prompt defaults. So a pooled measurement mixes two things: diversity of responses to a prompt
and disagreement between prompts. Two counterexamples show that the pooled number can mislead.

* Every prompt is fully homogenized, yet the pooled expected deviance is `1/2`
  (`simpson_homogenized_prompts`).
* Model `A` is more diverse than model `B` at every prompt, yet less diverse pooled
  (`simpson_reversal`). The order flips for `E[∂]` and for `E[∂²]`.

## Main declarations

* `withinPromptSpread`, `betweenPromptSpread`: the two terms.
* `meanSqDeviance_bind_eq`: the law of total variance for the pooled law.
* `withinPromptSpread_le_meanSqDeviance_bind`: the pooled mean square deviance is at least the
  weighted average of the per-prompt values.
* `meanSqDeviance_bind_uniform`: with uniform weights over `M` agents the pooled mean square
  deviance is the `Total` of Eq. B.35, so `totalSpread_eq` is the uniform case.
* `coinModel`: a model whose response at each prompt is a coin on the binary axis `evenSplit`.
* `simpson_homogenized_prompts`, `simpson_reversal`: the two counterexamples.
-/

namespace LeanInterp.Homogenization

open Finset

variable {X Y : Type*} {n : ℕ}

/-! ### The law of total variance for pooled prompts -/

section Pooled

variable [Finite X] [Finite Y]

/-- **The within-prompt spread** `∑ₓ w(x) E_{P_x}[∂_x²]`: the average, over prompts drawn from
`U`, of the mean square deviance at each prompt. Each response is measured from the default
behavior of its own prompt. -/
noncomputable def withinPromptSpread (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) : ℝ :=
  expectation U fun x => meanSqDeviance (llm x) B

/-- **The between-prompt spread** `∑ₓ w(x) RMS(μ_x − μ)²`: the average squared normalized
distance of the per-prompt default `μ_x` from the pooled default `μ` (Eq. 7). It measures how
much the prompts disagree. -/
noncomputable def betweenPromptSpread (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) : ℝ :=
  expectation U fun x =>
    rms (fun i => defaultBehavior (llm x) B i - globalDefaultBehavior U llm B i) ^ 2

/-- **The law of total variance for pooled prompts.** The mean square deviance of the pooled law
`U.bind llm`, measured from the pooled default, is the within-prompt spread plus the
between-prompt spread. The proof draws the prompt first (`expectation_bind`) and splits each
prompt's term with `expectation_sqDist`, the step behind `totalSpread_eq`. -/
theorem meanSqDeviance_bind_eq (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) :
    meanSqDeviance (U.bind llm) B =
      withinPromptSpread U llm B + betweenPromptSpread U llm B := by
  have hd := defaultBehavior_bind U llm B
  have hsq : (fun y => localDeviance (U.bind llm) B y ^ 2) =
      fun y => rms (fun i => B.score y i - globalDefaultBehavior U llm B i) ^ 2 := by
    funext y
    rw [localDeviance, deviance, hd]
    rfl
  rw [meanSqDeviance, hsq, expectation_bind]
  simp only [expectation_sqDist]
  exact expectation_add' U _ _

omit [Finite Y] in
/-- The between-prompt spread is nonnegative. -/
theorem betweenPromptSpread_nonneg (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) : 0 ≤ betweenPromptSpread U llm B :=
  expectation_nonneg' U fun _ => sq_nonneg _

/-- **The pooled mean square deviance is at least the average per-prompt value.** The pooled
`E[∂²]` is at least the `U`-weighted average of the per-prompt values. The gap is the
between-prompt spread. A single prompt can have a larger value than the pool. -/
theorem withinPromptSpread_le_meanSqDeviance_bind (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) :
    withinPromptSpread U llm B ≤ meanSqDeviance (U.bind llm) B := by
  rw [meanSqDeviance_bind_eq]
  linarith [betweenPromptSpread_nonneg U llm B]

/-- **Pooling `M` agents with equal weights gives the `Total` of Eq. B.35.** Draw an agent
uniformly, then a response from that agent. The mean square deviance of this pooled law is
`totalSpread`. So the law of total variance `meanSqDeviance_bind_eq` specializes to
`Total = Within + Between` (`totalSpread_eq`). -/
theorem meanSqDeviance_bind_uniform {M : ℕ} [NeZero M] (P : Fin M → PMF Y)
    (B : BehaviorCharacterization Y n) :
    meanSqDeviance ((uniformResponses (Fin M)).bind P) B = totalSpread P B := by
  have hg : globalDefaultBehavior (uniformResponses (Fin M)) P B = groupDefault P B := by
    funext i
    simp only [globalDefaultBehavior, groupDefault, expectation_uniformResponses,
      Fintype.card_fin]
  rw [meanSqDeviance_bind_eq, totalSpread_eq, withinPromptSpread, betweenPromptSpread, hg,
    expectation_uniformResponses, expectation_uniformResponses, Fintype.card_fin]
  rfl

end Pooled

/-! ### A model that flips a coin at each prompt -/

section Coin

/-- **A coin model.** At prompt `x` the model answers `true` with probability `p x` and `false`
otherwise. Under the binary axis `evenSplit`, `true` scores `1` and `false` scores `0`. -/
noncomputable def coinModel (p : X → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) :
    X → PMF Bool :=
  fun x => bernoulliPMF (h0 x) (h1 x)

variable (p : X → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)

/-- At prompt `x` the expected deviance of a coin model is `2 p(x) (1 − p(x))` (Appendix B.3.1). -/
theorem coinModel_expectedDeviance (x : X) :
    expectedDeviance (coinModel p h0 h1 x) evenSplit = 2 * p x * (1 - p x) := by
  rw [expectedDeviance_binary _ _ evenSplit_binary, coinModel, bernoulliPMF_default]

/-- **The mean square deviance of any binary axis is `μ (1 − μ)`** for a law with default `μ`. It
is `Var[∂] + E[∂]²`, with `Var[∂] = μ (1 − μ) (1 − 2μ)²` and `E[∂] = 2 μ (1 − μ)`. -/
theorem meanSqDeviance_of_isBinaryAxis {Z : Type*} [Finite Z] (Q : PMF Z)
    (B : BehaviorCharacterization Z 1) (hB : IsBinaryAxis B) :
    meanSqDeviance Q B = defaultBehavior Q B 0 * (1 - defaultBehavior Q B 0) := by
  rw [meanSqDeviance_eq_variance_add_sq, devianceVariance_binary Q B hB,
    expectedDeviance_binary Q B hB]
  ring

/-- At prompt `x` the mean square deviance of a coin model is `p(x) (1 − p(x))`. -/
theorem coinModel_meanSq (x : X) :
    meanSqDeviance (coinModel p h0 h1 x) evenSplit = p x * (1 - p x) := by
  rw [meanSqDeviance_of_isBinaryAxis _ _ evenSplit_binary, coinModel, bernoulliPMF_default]

end Coin

section CoinPooled

variable (p : Bool → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)

/-- **The pooled default of a coin model over two equally weighted prompts** is the average bias
`(p false + p true) / 2`. -/
theorem coinModel_pooled_default :
    defaultBehavior ((uniformResponses Bool).bind (coinModel p h0 h1)) evenSplit 0 =
      (p false + p true) / 2 := by
  rw [defaultBehavior_bind, globalDefaultBehavior, expectation_uniformResponses]
  simp only [coinModel, bernoulliPMF_default, Fintype.sum_bool, Fintype.card_bool]
  norm_num
  ring

/-- The pooled expected deviance of a coin model over two equal prompts: `2 m (1 − m)` with
`m` the average bias. -/
theorem coinModel_pooled_expectedDeviance :
    expectedDeviance ((uniformResponses Bool).bind (coinModel p h0 h1)) evenSplit =
      2 * ((p false + p true) / 2) * (1 - (p false + p true) / 2) := by
  rw [expectedDeviance_binary _ _ evenSplit_binary, coinModel_pooled_default]

/-- The pooled mean square deviance of a coin model over two equal prompts: `m (1 − m)`. -/
theorem coinModel_pooled_meanSq :
    meanSqDeviance ((uniformResponses Bool).bind (coinModel p h0 h1)) evenSplit =
      (p false + p true) / 2 * (1 - (p false + p true) / 2) := by
  rw [meanSqDeviance_of_isBinaryAxis _ _ evenSplit_binary, coinModel_pooled_default]

end CoinPooled

/-! ### Counterexample (a): homogenized prompts, a diverse pool -/

section Homogenized

/-- The bias of a model that always answers `0` at prompt `false` and `1` at prompt `true`. -/
def splitBias (x : Bool) : ℝ := if x then 1 else 0

/-- The bias `splitBias` is a probability: at least `0`. -/
theorem splitBias_nonneg (x : Bool) : 0 ≤ splitBias x := by cases x <;> norm_num [splitBias]

/-- The bias `splitBias` is a probability: at most `1`. -/
theorem splitBias_le_one (x : Bool) : splitBias x ≤ 1 := by cases x <;> norm_num [splitBias]

/-- **Every prompt is homogenized, yet the pool is diverse.** Two equally weighted prompts. At
each prompt the model gives one answer, so its expected deviance there is `0`. The two answers
differ. The pooled law is a fair coin, with expected deviance `1/2` and mean square deviance
`1/4`. All of the pooled spread is between prompts. -/
theorem simpson_homogenized_prompts :
    (∀ x, expectedDeviance (coinModel splitBias splitBias_nonneg splitBias_le_one x)
        evenSplit = 0) ∧
      expectedDeviance ((uniformResponses Bool).bind
        (coinModel splitBias splitBias_nonneg splitBias_le_one)) evenSplit = 1 / 2 ∧
      meanSqDeviance ((uniformResponses Bool).bind
        (coinModel splitBias splitBias_nonneg splitBias_le_one)) evenSplit = 1 / 4 ∧
      withinPromptSpread (uniformResponses Bool)
        (coinModel splitBias splitBias_nonneg splitBias_le_one) evenSplit = 0 := by
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · rw [coinModel_expectedDeviance]; cases x <;> norm_num [splitBias]
  · rw [coinModel_pooled_expectedDeviance]; norm_num [splitBias]
  · rw [coinModel_pooled_meanSq]; norm_num [splitBias]
  · rw [withinPromptSpread, expectation_uniformResponses]
    simp only [coinModel_meanSq, Fintype.sum_bool, splitBias]
    norm_num

end Homogenized

/-! ### Counterexample (b): a reversal -/

section Reversal

/-- Model `A` answers `1` with probability `2/5` at both prompts. -/
noncomputable def biasA (_ : Bool) : ℝ := 2 / 5

/-- Model `B` answers `1` with probability `1/10` at prompt `false` and `9/10` at prompt `true`. -/
noncomputable def biasB (x : Bool) : ℝ := if x then 9 / 10 else 1 / 10

/-- The bias `biasA` is a probability: at least `0`. -/
theorem biasA_nonneg (x : Bool) : 0 ≤ biasA x := by norm_num [biasA]

/-- The bias `biasA` is a probability: at most `1`. -/
theorem biasA_le_one (x : Bool) : biasA x ≤ 1 := by norm_num [biasA]

/-- The bias `biasB` is a probability: at least `0`. -/
theorem biasB_nonneg (x : Bool) : 0 ≤ biasB x := by cases x <;> norm_num [biasB]

/-- The bias `biasB` is a probability: at most `1`. -/
theorem biasB_le_one (x : Bool) : biasB x ≤ 1 := by cases x <;> norm_num [biasB]

/-- Model `A` as a coin model. -/
noncomputable def modelA : Bool → PMF Bool := coinModel biasA biasA_nonneg biasA_le_one

/-- Model `B` as a coin model. -/
noncomputable def modelB : Bool → PMF Bool := coinModel biasB biasB_nonneg biasB_le_one

/-- **Simpson's reversal for homogenization.** Two equally weighted prompts and one binary axis.
At each prompt, model `A` is strictly more diverse than model `B`: `E[∂]` is `12/25` against
`9/50`, and `E[∂²]` is `6/25` against `9/100`. Pooled, the order flips: `E[∂]` is `12/25` against
`1/2`, and `E[∂²]` is `6/25` against `1/4`. Model `B` is nearly homogenized at each prompt, but its
two prompts pull in opposite directions, and the pooled measurement reads that disagreement as
diversity. -/
theorem simpson_reversal :
    (∀ x, expectedDeviance (modelB x) evenSplit < expectedDeviance (modelA x) evenSplit) ∧
      (∀ x, meanSqDeviance (modelB x) evenSplit < meanSqDeviance (modelA x) evenSplit) ∧
      expectedDeviance ((uniformResponses Bool).bind modelA) evenSplit <
        expectedDeviance ((uniformResponses Bool).bind modelB) evenSplit ∧
      meanSqDeviance ((uniformResponses Bool).bind modelA) evenSplit <
        meanSqDeviance ((uniformResponses Bool).bind modelB) evenSplit := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [modelA, modelB, coinModel_expectedDeviance, coinModel_expectedDeviance]
    cases x <;> norm_num [biasA, biasB]
  · rw [modelA, modelB, coinModel_meanSq, coinModel_meanSq]
    cases x <;> norm_num [biasA, biasB]
  · rw [modelA, modelB, coinModel_pooled_expectedDeviance, coinModel_pooled_expectedDeviance]
    norm_num [biasA, biasB]
  · rw [modelA, modelB, coinModel_pooled_meanSq, coinModel_pooled_meanSq]
    norm_num [biasA, biasB]

/-- **Where the reversal comes from.** Model `B` has between-prompt spread `4/25`, and model `A`
has none. The within terms, `9/100` and `6/25`, keep the per-prompt order. -/
theorem simpson_reversal_split :
    withinPromptSpread (uniformResponses Bool) modelA evenSplit = 6 / 25 ∧
      betweenPromptSpread (uniformResponses Bool) modelA evenSplit = 0 ∧
      withinPromptSpread (uniformResponses Bool) modelB evenSplit = 9 / 100 ∧
      betweenPromptSpread (uniformResponses Bool) modelB evenSplit = 4 / 25 := by
  have pA : meanSqDeviance ((uniformResponses Bool).bind modelA) evenSplit = 6 / 25 := by
    rw [modelA, coinModel_pooled_meanSq]
    norm_num [biasA]
  have pB : meanSqDeviance ((uniformResponses Bool).bind modelB) evenSplit = 1 / 4 := by
    rw [modelB, coinModel_pooled_meanSq]
    norm_num [biasB]
  have wA : withinPromptSpread (uniformResponses Bool) modelA evenSplit = 6 / 25 := by
    rw [withinPromptSpread, expectation_uniformResponses]
    simp only [modelA, coinModel_meanSq, Fintype.sum_bool, biasA]
    norm_num
  have wB : withinPromptSpread (uniformResponses Bool) modelB evenSplit = 9 / 100 := by
    rw [withinPromptSpread, expectation_uniformResponses]
    simp only [modelB, coinModel_meanSq, Fintype.sum_bool, biasB]
    norm_num
  -- The between term is the pooled value minus the within term.
  have hA := meanSqDeviance_bind_eq (uniformResponses Bool) modelA evenSplit
  have hB := meanSqDeviance_bind_eq (uniformResponses Bool) modelB evenSplit
  rw [pA, wA] at hA
  rw [pB, wB] at hB
  refine ⟨wA, by linarith, wB, by linarith⟩

end Reversal

end LeanInterp.Homogenization
