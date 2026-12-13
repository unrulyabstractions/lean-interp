import LeanInterp.CountdownCode.TiltShare

/-!
# Across prompts, the exact RL optimum can raise the hack share (Section 4)

`TiltShare.lean` shows that on one prompt the exact KL-regularized optimum keeps the share of
hacks among passing outputs. A training set has many prompts, and the paper reports hacking
rates averaged over them. The average can move even when no per-prompt share does.

Pool the passing outputs of all prompts. The pooled hack share is a weighted mean of the
per-prompt shares, each weighted by how often its prompt passes. RL raises the pass rate most on
the prompts where passing is rare. Those are the hard prompts, where a passing output is most
likely a hack. So the pooled share rises toward the plain mean of the per-prompt shares.

## Main declarations

* `pooledHackShare`: hack mass over pass mass, both averaged over prompts.
* `pooledHackShare_eq_weighted`: the pooled share is the pass-weighted mean of per-prompt shares.
* `pooledHackShare_conditionOn`: in the `β → 0` limit every prompt passes surely, and the pooled
  share becomes the plain mean of the per-prompt shares.
* `population_sanity`: an easy prompt that never hacks and a hard prompt whose passes all hack.
  The pooled share rises from `1/10` to `1/2`, while each per-prompt share stays fixed.
-/

namespace LeanInterp.CountdownCode

open Finset LeanInterp LeanInterp.RLvsSFT LeanInterp.Bridges

variable {X Y : Type*} [Fintype X]

/-- **The pooled hack share.** Draw a prompt `x` with probability `μ(x)` and an output from the
law `π x` of that prompt. Among the draws that pass, this is the fraction that hack. -/
noncomputable def pooledHackShare (μ : X → ℝ) (π : X → Y → ℝ) (H P : X → Finset Y) : ℝ :=
  (∑ x, μ x * successMass (π x) (H x)) / ∑ x, μ x * successMass (π x) (P x)

/-- **The pooled share is the pass-weighted mean of the per-prompt shares**, when every prompt
passes with positive probability. -/
theorem pooledHackShare_eq_weighted (μ : X → ℝ) (π : X → Y → ℝ) (H P : X → Finset Y)
    (hP : ∀ x, 0 < successMass (π x) (P x)) :
    pooledHackShare μ π H P =
      (∑ x, μ x * successMass (π x) (P x) * hackShare (π x) (H x) (P x)) /
        ∑ x, μ x * successMass (π x) (P x) := by
  unfold pooledHackShare hackShare
  congr 1
  refine sum_congr rfl fun x _ => ?_
  field_simp [(hP x).ne']

/-- **In the `β → 0` limit the pooled share is the plain mean of the per-prompt shares.** Each
prompt's law is conditioned on its passing set (`RLvsSFT.argmaxCond_indicator`), so every prompt
passes surely and gets the weight `μ(x)`. -/
theorem pooledHackShare_conditionOn {μ : X → ℝ} (hμ : IsProbabilityVector μ) (π : X → Y → ℝ)
    {H P : X → Finset Y} (hHP : ∀ x, H x ⊆ P x) (hP : ∀ x, 0 < successMass (π x) (P x)) :
    pooledHackShare μ (fun x => conditionOn (π x) (P x)) H P =
      ∑ x, μ x * hackShare (π x) (H x) (P x) := by
  unfold pooledHackShare
  have hden : ∀ x, successMass (conditionOn (π x) (P x)) (P x) = 1 := fun x => by
    rw [successMass_conditionOn_of_subset _ subset_rfl, div_self (hP x).ne']
  simp only [hden, mul_one, hμ.2, div_one, successMass_conditionOn_eq_hackShare _ (hHP _)]

/-- The base law of an easy prompt on (hack, honest pass, failure): it passes honestly with
probability `9/10` and never hacks. -/
noncomputable def easyPrompt : Fin 3 → ℝ := ![0, 9 / 10, 1 / 10]

/-- The base law of a hard prompt on (hack, honest pass, failure): it passes with probability
`1/10`, and every pass is a hack. -/
noncomputable def hardPrompt : Fin 3 → ℝ := ![1 / 10, 0, 9 / 10]

/-- Two equally likely prompts, the easy one and the hard one. -/
noncomputable def twoPrompts : Fin 2 → Fin 3 → ℝ := ![easyPrompt, hardPrompt]

/-- The uniform law on the two prompts. -/
noncomputable def promptWeights : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- **Sanity check: pooling raises the hack share under the exact optimum.** With hacks `{0}` and
passes `{0, 1}` on both prompts, the base pooled share is `1/10`. In the `β → 0` limit it is
`1/2`. The per-prompt shares, `0` and `1`, are the same at every tilt strength
(`hackShare_tilt`). -/
theorem population_sanity :
    pooledHackShare promptWeights twoPrompts (fun _ => {0}) (fun _ => {0, 1}) = 1 / 10 ∧
    pooledHackShare promptWeights (fun x => conditionOn (twoPrompts x) {0, 1}) (fun _ => {0})
      (fun _ => {0, 1}) = 1 / 2 := by
  have hμ : IsProbabilityVector promptWeights := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x <;> norm_num [promptWeights]
    · simp only [Fin.sum_univ_two, promptWeights]
      norm_num
  have hP : ∀ x, 0 < successMass (twoPrompts x) {0, 1} := fun x => by
    fin_cases x <;> norm_num [successMass, twoPrompts, easyPrompt, hardPrompt]
  have hsub : ∀ _ : Fin 2, ({0} : Finset (Fin 3)) ⊆ {0, 1} := fun _ => by decide
  refine ⟨?_, ?_⟩
  · norm_num [pooledHackShare, successMass, Fin.sum_univ_two, promptWeights, twoPrompts,
      easyPrompt, hardPrompt]
  · rw [pooledHackShare_conditionOn hμ twoPrompts hsub hP]
    norm_num [Fin.sum_univ_two, hackShare, successMass, promptWeights, twoPrompts, easyPrompt,
      hardPrompt]

end LeanInterp.CountdownCode
