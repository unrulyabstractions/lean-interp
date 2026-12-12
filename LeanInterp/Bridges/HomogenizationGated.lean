import LeanInterp.Bridges.HomogenizationModular
import LeanInterp.Homogenization.Simpson

/-!
# Bridge: context-gated homogenization (Section 8 and Appendix B.9.3)

A deployment can apply a reward only in some contexts. A **gate** is a finite set `S` of prompts.
The **gated model** tilts the model's law at prompt `x` by the reward `r x` at strength `s` when
`x ∈ S`, and leaves it alone otherwise (`gatedModel`, `gateStrength`). Gating is the cleanest form
of modular homogenization: the homogenized behavior lives in some contexts, and the other contexts
keep their diversity.

We measure a pool of prompts with the within and between terms of `Homogenization/Simpson.lean`.

* `gatedModel_of_not_mem`: an ungated prompt keeps its law at every strength.
* `withinPromptSpread_gated`: the within-prompt spread splits into a gated part and a fixed
  ungated part.
* `tendsto_withinPromptSpread_gated`: let every law have full support, every reward attain its
  maximum, and the characterization have an axis. If at every gated prompt the reward maximizers
  share one behavior vector, the within-prompt spread tends to the ungated part alone.
* `gated_between_rises`, `gated_between_falls`: **the between-prompt spread can go either way.**
  Two prompts, one binary axis, the reward "show the behavior" at strength `log 3` on prompt
  `false` only. With base shares `(1/2, 1/2)` the between term rises from `0` to `1/64`. With base
  shares `(1/4, 1/2)` it falls from `1/64` to `0`.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

/-! ### Gated tilts -/

section Gate

/-- **The gated model.** At prompt `x`, the model's law tilted by the reward `r x` at strength
`t x`. -/
noncomputable def gatedModel (llm : X → PMF Y) (r : X → Y → ℝ) (t : X → ℝ) : X → PMF Y :=
  fun x => tiltPMF (llm x) (r x) (t x)

/-- **Gated strengths.** Strength `s` on the prompts of the gate `S` and `0` elsewhere. -/
def gateStrength [DecidableEq X] (S : Finset X) (s : ℝ) (x : X) : ℝ := if x ∈ S then s else 0

variable [DecidableEq X] (U : PMF X) (llm : X → PMF Y) (r : X → Y → ℝ) (S : Finset X)
  (B : BehaviorCharacterization Y n)

omit [Fintype X] in
/-- **An ungated prompt keeps its law.** -/
theorem gatedModel_of_not_mem {x : X} (hx : x ∉ S) (s : ℝ) :
    gatedModel llm r (gateStrength S s) x = llm x := by
  simp only [gatedModel, gateStrength, hx, ↓reduceIte, tiltPMF_zero]

omit [Fintype X] in
/-- A gated prompt is tilted at strength `s`. -/
theorem gatedModel_of_mem {x : X} (hx : x ∈ S) (s : ℝ) :
    gatedModel llm r (gateStrength S s) x = tiltPMF (llm x) (r x) s := by
  simp only [gatedModel, gateStrength, hx, ↓reduceIte]

/-- **The within-prompt spread splits at the gate.** It is the weighted spread of the tilted
gated prompts plus the weighted spread of the untouched ungated prompts. -/
theorem withinPromptSpread_gated (s : ℝ) :
    withinPromptSpread U (gatedModel llm r (gateStrength S s)) B =
      ∑ x ∈ S, (U x).toReal * meanSqDeviance (tiltPMF (llm x) (r x) s) B +
        ∑ x ∈ univ.filter (fun x => x ∉ S), (U x).toReal * meanSqDeviance (llm x) B := by
  rw [withinPromptSpread, expectation_eq_sum,
    ← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun x hx => by rw [gatedModel_of_mem llm r S hx]
  · exact sum_congr rfl fun x hx => by rw [gatedModel_of_not_mem llm r S (mem_filter.1 hx).2]

/-- **Gated homogenization.** Let every model law have full support and let each reward `r x`
attain its maximum `M x`. If at every gated prompt the maximizers of `r x` share one behavior
vector, then as `s → ∞` the within-prompt spread tends to the spread of the ungated prompts
alone. -/
theorem tendsto_withinPromptSpread_gated (hP : ∀ x y, llm x y ≠ 0) {M : X → ℝ}
    (hM : ∀ x y, r x y ≤ M x) (hA : ∀ x, ∃ y, r x y = M x) (hn : 0 < n)
    (hconst : ∀ x ∈ S, ∀ y z, r x y = M x → r x z = M x → B.score y = B.score z) :
    Tendsto (fun s => withinPromptSpread U (gatedModel llm r (gateStrength S s)) B) atTop
      (𝓝 (∑ x ∈ univ.filter (fun x => x ∉ S), (U x).toReal * meanSqDeviance (llm x) B)) := by
  simp only [withinPromptSpread_gated]
  have hgated : Tendsto (fun s => ∑ x ∈ S, (U x).toReal * meanSqDeviance
      (tiltPMF (llm x) (r x) s) B) atTop (𝓝 0) := by
    rw [← show ∑ x ∈ S, (U x).toReal * (0 : ℝ) = 0 by simp]
    exact tendsto_finsetSum _ fun x hx => (((tendsto_meanSqDeviance_tilt_atTop_zero_iff (llm x)
      (hP x) (hM x) (hA x) B hn).2 (hconst x hx))).const_mul _
  simpa only [zero_add] using hgated.add_const _

end Gate

/-! ### The between-prompt spread can go either way -/

section Between

omit [Fintype Y] in
/-- With two equally weighted prompts and one axis, the between-prompt spread is the square of
half the gap between the two defaults. -/
theorem betweenPromptSpread_two (llm : Bool → PMF Y) (B : BehaviorCharacterization Y 1) :
    betweenPromptSpread (uniformResponses Bool) llm B =
      ((defaultBehavior (llm false) B 0 - defaultBehavior (llm true) B 0) / 2) ^ 2 := by
  simp only [betweenPromptSpread, globalDefaultBehavior, expectation_uniformResponses,
    rms_one_axis, sq_abs, Fintype.sum_bool, Fintype.card_bool]
  ring

/-- The reward "show the behavior": `1` on `true` and `0` on `false`. -/
noncomputable def showBehavior (_ : Bool) (y : Bool) : ℝ := if y then 1 else 0

/-- **A coin tilted at strength `log 3`.** The coin with share `μ`, tilted by `showBehavior`, has
share `3μ / (1 + 2μ)`. -/
theorem coin_tilt_log_three_default {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (x : Bool) :
    defaultBehavior (tiltPMF (bernoulliPMF h0 h1) (showBehavior x) (Real.log 3)) evenSplit 0 =
      3 * μ / (1 + 2 * μ) := by
  have h3 : exp (Real.log 3) = 3 := exp_log (by norm_num)
  simp only [defaultBehavior, expectation_eq_sum, Fintype.sum_bool, tiltPMF_toReal, tilt_eq,
    tiltNorm, bernoulliPMF, IsProbabilityVector.toPMF_toReal, bernoulliWeights, showBehavior,
    evenSplit, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, exp_zero, h3]
  rw [add_zero, show μ * 3 + (1 - μ) = 1 + 2 * μ by ring, mul_comm]

/-- The gate of the examples: prompt `false` only. -/
def gateFalse : Finset Bool := {false}

/-- Two prompts, each answered by a fair coin. -/
noncomputable def halfCoins : Bool → PMF Bool :=
  coinModel (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num)

/-- Each fair coin gives each answer probability `1/2`. -/
theorem halfCoins_toReal (x y : Bool) : (halfCoins x y).toReal = 1 / 2 := by
  rw [halfCoins, coinModel, bernoulliPMF, IsProbabilityVector.toPMF_toReal, bernoulliWeights]
  split_ifs <;> norm_num

/-- **Sanity check for `tendsto_withinPromptSpread_gated`.** Two fair coins, the reward "show the
behavior", gate on prompt `false`. Every hypothesis holds: full support, the maximum `1` is
attained, and the only maximizer is `true`. The within-prompt spread starts at `1/4` and tends
to `1/8`, the half contributed by the ungated prompt. -/
theorem gated_within_limit :
    withinPromptSpread (uniformResponses Bool) halfCoins evenSplit = 1 / 4 ∧
      Tendsto (fun s => withinPromptSpread (uniformResponses Bool)
        (gatedModel halfCoins showBehavior (gateStrength gateFalse s)) evenSplit) atTop
        (𝓝 (1 / 8)) := by
  have hmeanSq : ∀ x, meanSqDeviance (halfCoins x) evenSplit = 1 / 4 := fun x => by
    rw [halfCoins, coinModel_meanSq]
    norm_num
  have hU : ∀ x : Bool, (uniformResponses Bool x).toReal = 1 / 2 := fun x => by
    rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector, Fintype.card_bool]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [withinPromptSpread, expectation_eq_sum, Fintype.sum_bool, hmeanSq, hmeanSq, hU, hU]
    norm_num
  · have h := tendsto_withinPromptSpread_gated (uniformResponses Bool) halfCoins showBehavior
      gateFalse evenSplit (M := fun _ => 1) (fun x y h0 => by
        have hxy := halfCoins_toReal x y
        rw [h0, ENNReal.toReal_zero] at hxy
        norm_num at hxy)
      (fun x y => by cases y <;> norm_num [showBehavior]) (fun x => ⟨true, rfl⟩) one_pos
      (fun x _ y z hy hz => by
        cases y <;> cases z <;> simp_all [showBehavior])
    have hval : ∑ x ∈ univ.filter (fun x => x ∉ gateFalse),
        (uniformResponses Bool x).toReal * meanSqDeviance (halfCoins x) evenSplit = 1 / 8 := by
      rw [show univ.filter (fun x => x ∉ gateFalse) = {true} by decide, sum_singleton, hU,
        hmeanSq]
      norm_num
    rwa [hval] at h

/-- **The between-prompt spread can rise under gating.** Base shares `(1/2, 1/2)`: the between
term is `0`. Gating prompt `false` at strength `log 3` moves its share to `3/4`, and the between
term becomes `1/64`. -/
theorem gated_between_rises :
    betweenPromptSpread (uniformResponses Bool) halfCoins evenSplit = 0 ∧
      betweenPromptSpread (uniformResponses Bool) (gatedModel halfCoins showBehavior
          (gateStrength gateFalse (Real.log 3))) evenSplit = 1 / 64 := by
  refine ⟨?_, ?_⟩
  · rw [betweenPromptSpread_two]
    simp only [halfCoins, coinModel, bernoulliPMF_default]
    norm_num
  · rw [betweenPromptSpread_two, gatedModel_of_mem _ _ _ (by decide),
      gatedModel_of_not_mem _ _ _ (by decide)]
    simp only [halfCoins, coinModel, coin_tilt_log_three_default, bernoulliPMF_default]
    norm_num

/-- **The between-prompt spread can fall under gating.** Base shares `1/4` at prompt `false` and
`1/2` at prompt `true`: the between term is `1/64`. Gating prompt `false` at strength `log 3`
moves its share to `1/2`, and the between term becomes `0`. -/
theorem gated_between_falls :
    betweenPromptSpread (uniformResponses Bool) (coinModel (fun x => if x then 1 / 2 else 1 / 4)
        (fun x => by cases x <;> norm_num) (fun x => by cases x <;> norm_num)) evenSplit =
        1 / 64 ∧
      betweenPromptSpread (uniformResponses Bool) (gatedModel (coinModel
        (fun x => if x then 1 / 2 else 1 / 4) (fun x => by cases x <;> norm_num)
        (fun x => by cases x <;> norm_num)) showBehavior
          (gateStrength gateFalse (Real.log 3))) evenSplit = 0 := by
  refine ⟨?_, ?_⟩
  · rw [betweenPromptSpread_two]
    simp only [coinModel, bernoulliPMF_default]
    norm_num
  · rw [betweenPromptSpread_two, gatedModel_of_mem _ _ _ (by decide),
      gatedModel_of_not_mem _ _ _ (by decide)]
    simp only [coinModel, coin_tilt_log_three_default, bernoulliPMF_default]
    norm_num

end Between

end LeanInterp.Bridges
