import LeanInterp.Bridges.LLMPolicy
import LeanInterp.RLForLLM.Gibbs

/-!
# Bridge: KL-regularized RLHF on a language model has the Gibbs optimum

RLHF fine-tunes a language model `p` to earn a high reward on its output while staying close to a
reference model `p_ref`. Here the reward `R` is a function of the finished text, the model
output is Bradley and Vigneaux's distribution `π_p(- | x)` on the terminating states `T(x)`
(Proposition 2.9), and closeness is the KL divergence of the output distributions:

  `J(p) = E_{y ∼ π_p(- | x)}[R(y)] - β · KL(π_p(- | x) ‖ π_{p_ref}(- | x))`.

The first term is the value of the prompt `x` in the text MDP under the policy `p`
(`episodeValue_eq_outputExpectation`). The set `T(x)` is a finite set of responses, so the
Gibbs variational principle (`RLForLLM.Gibbs`) applies to it. It gives the best possible value
`β ln Z` with `Z = ∑_{y ∈ T(x)} π_{p_ref}(y | x) exp(R(y) / β)`, and says that only the Gibbs
distribution `π*(y) ∝ π_{p_ref}(y | x) exp(R(y) / β)` reaches it.

The reference model must give every symbol positive probability, because KL divergence takes the
logarithm of the reference.

Main declarations:

* `outputDist`: the output distribution `π_p(- | x)` as a vector on `T(x)`.
* `rlhfObjective`: the objective above.
* `rlhfObjective_eq`: it is the objective of `RLForLLM.Gibbs` for the output distributions.
* `rlhfObjective_le`: no model scores above `β ln Z`.
* `rlhfObjective_eq_max_iff`: a model reaches `β ln Z` exactly when its output distribution is the
  Gibbs distribution.
* `rlhf_sanity`: the completely random reference model with a nonconstant reward.
-/

open Finset Matrix LeanInterp LeanInterp.FiniteMDP LeanInterp.RLForLLM

namespace TextMagnitude

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

/-- **The output distribution** `π_p(- | x)` as a vector on the finite set `T(x)` of terminating
states (Proposition 2.9). -/
noncomputable def outputDist (p : LanguageModel A) (x : Text A N) :
    x.terminatingStates → ℝ := fun y => p.prob y x

omit [DecidableEq A] in
/-- The output distribution is a probability vector: this is Proposition 2.9. -/
theorem isProbabilityVector_outputDist (p : LanguageModel A) (x : Text A N) :
    IsProbabilityVector (outputDist p x) :=
  ⟨fun y => p.prob_nonneg (y : Text A N) x, by
    unfold outputDist
    rw [sum_coe_sort x.terminatingStates fun y => p.prob y x]
    exact p.sum_prob_terminatingStates x⟩

omit [DecidableEq A] in
/-- A model that gives every symbol positive probability gives every extension of `x` positive
probability. -/
theorem prob_pos (p : LanguageModel A) (hp : ∀ a c, 0 < p.next a c) {x y : Text A N}
    (hxy : x ≤ y) : 0 < p.prob y x := by
  have pathProb_pos : ∀ a b : List A, 0 < p.pathProb a b := fun a b => by
    induction b generalizing a with
    | nil => simp
    | cons c rest ih => exact mul_pos (hp _ _) (ih _)
  have stop_pos : 0 < p.stopFactor y := by
    unfold LanguageModel.stopFactor
    split_ifs
    · exact hp _ _
    · exact one_pos
  rcases Text.le_iff.1 hxy with rfl | ⟨hx, -⟩
  · simp
  · rw [p.prob_of_unfinished hxy hx]
    exact mul_pos (pathProb_pos _ _) stop_pos

/-- **The KL-regularized RLHF objective of a model `p`** at a prompt `x`: the value of `x` in the
text MDP with terminal reward `R`, minus `β` times the KL divergence of the output distribution from
that of the reference model. -/
noncomputable def rlhfObjective (pref : LanguageModel A) (β : ℝ) (R : Text A N → ℝ)
    (x : Text A N) (p : LanguageModel A) : ℝ :=
  (textMDP N R).episodeValue p.policy x - β * klDiv (outputDist p x) (outputDist pref x)

/-- **The RLHF objective is the Gibbs objective of the output distributions.** For a non-terminal
prompt `x`, `J(p)` is `E_{π_p}[R] - β KL(π_p ‖ π_ref)` with both distributions on the finite
set `T(x)`. -/
theorem rlhfObjective_eq (pref : LanguageModel A) (β : ℝ) (R : Text A N → ℝ) {x : Text A N}
    (hx : ¬ x.IsTerminal) (p : LanguageModel A) :
    rlhfObjective pref β R x p
      = klRegularizedObjective (outputDist pref x) (fun y => R y) β (outputDist p x) := by
  unfold rlhfObjective klRegularizedObjective
  rw [episodeValue_eq_outputExpectation p R x hx, LanguageModel.outputExpectation,
    ← sum_coe_sort x.terminatingStates fun y => p.prob y x * R y]
  rfl

variable (pref : LanguageModel A) (hpref : ∀ a c, 0 < pref.next a c) (β : ℝ) (R : Text A N → ℝ)
  {x : Text A N}

/-- **The partition function of the output distribution**, `Z = ∑_{y ∈ T(x)} π_ref(y | x)
exp(R(y) / β)`. -/
noncomputable def outputPartition (x : Text A N) : ℝ :=
  partitionFunction (outputDist pref x) (fun y => R y) β

include hpref in
/-- **No language model beats `β ln Z`.** For every non-terminal prompt, every `β > 0` and every
model `p`, the RLHF objective is at most `β ln Z`. -/
theorem rlhfObjective_le (hβ : 0 < β) (hx : ¬ x.IsTerminal) (p : LanguageModel A) :
    rlhfObjective pref β R x p ≤ β * Real.log (outputPartition pref β R x) := by
  rw [rlhfObjective_eq pref β R hx p]
  exact klRegularizedObjective_le (isProbabilityVector_outputDist pref x)
    (fun y => prob_pos pref hpref (Text.mem_terminatingStates.1 y.property).1) hβ
    (isProbabilityVector_outputDist p x)

include hpref in
/-- **Only the Gibbs distribution reaches the maximum.** A model `p` reaches `β ln Z` exactly when
its output distribution is `π_ref(y | x) exp(R(y) / β) / Z` for every terminating state `y`. -/
theorem rlhfObjective_eq_max_iff (hβ : 0 < β) (hx : ¬ x.IsTerminal) (p : LanguageModel A) :
    rlhfObjective pref β R x p = β * Real.log (outputPartition pref β R x) ↔
      outputDist p x = gibbsPolicy (outputDist pref x) (fun y => R y) β := by
  rw [rlhfObjective_eq pref β R hx p]
  exact klRegularizedObjective_eq_max_iff (isProbabilityVector_outputDist pref x)
    (fun y => prob_pos pref hpref (Text.mem_terminatingStates.1 y.property).1) hβ
    (isProbabilityVector_outputDist p x)

/-! ### Sanity instance -/

/-- **Sanity check.** The reference is the completely random model on two tokens with cutoff `3`,
the prompt is `⊥`, the reward is `1` for the text `⊥ true †` and `0` for every other text, and
`β = 1`. All hypotheses hold. The reference model is not optimal: its objective is strictly below
`β ln Z`. The reason is that the Gibbs distribution differs from the reference distribution, since
the reward is not constant on `T(⊥)`. -/
theorem rlhf_sanity :
    rlhfObjective (LanguageModel.uniform Bool) 1
        (fun z : Text Bool 3 => if z = ⟨[true], true, by decide⟩ then 1 else 0)
        (Text.root (by decide)) (LanguageModel.uniform Bool)
      < 1 * Real.log (outputPartition (LanguageModel.uniform Bool) 1
        (fun z : Text Bool 3 => if z = ⟨[true], true, by decide⟩ then 1 else 0)
        (Text.root (by decide))) := by
  set pref := LanguageModel.uniform Bool
  set R : Text Bool 3 → ℝ := fun z => if z = ⟨[true], true, by decide⟩ then 1 else 0 with hR
  have hpref : ∀ a c, 0 < pref.next a c := fun a c => by
    simp only [pref, LanguageModel.uniform_next]
    positivity
  have hroot : ¬ (Text.root (by decide) : Text Bool 3).IsTerminal := by
    rw [Text.not_isTerminal_iff]
    exact ⟨rfl, by decide⟩
  refine lt_of_le_of_ne (rlhfObjective_le pref hpref 1 R one_pos hroot pref) fun heq => ?_
  have gibbs := (rlhfObjective_eq_max_iff pref hpref 1 R one_pos hroot pref).1 heq
  let y₁ : (Text.root (by decide) : Text Bool 3).terminatingStates :=
    ⟨⟨[true], true, by decide⟩, Text.mem_terminatingStates.2 ⟨Text.root_le _ _, Or.inl rfl⟩⟩
  let y₂ : (Text.root (by decide) : Text Bool 3).terminatingStates :=
    ⟨⟨[false], true, by decide⟩, Text.mem_terminatingStates.2 ⟨Text.root_le _ _, Or.inl rfl⟩⟩
  have pos : ∀ y, 0 < outputDist pref (Text.root (by decide) : Text Bool 3) y := fun y =>
    prob_pos pref hpref (Text.mem_terminatingStates.1 y.property).1
  have hZ : 0 < outputPartition pref 1 R (Text.root (by decide)) :=
    partitionFunction_pos
      (fun y : (Text.root (by decide) : Text Bool 3).terminatingStates => R y) 1
      (isProbabilityVector_outputDist pref _) pos
  have same : ∀ y : (Text.root (by decide) : Text Bool 3).terminatingStates,
      Real.exp (R y / 1) = outputPartition pref 1 R (Text.root (by decide)) :=
    fun y => by
      have h := congrFun gibbs y
      simp only [gibbsPolicy] at h
      unfold outputPartition
      have hZ' := hZ.ne'
      unfold outputPartition at hZ'
      field_simp [(pos y).ne', hZ'] at h ⊢
      linarith
  have e₁ := same y₁
  have e₂ := same y₂
  have : R y₁ = 1 := by simp [hR, y₁]
  have h₂ : R y₂ = 0 := by simp [hR, y₂]
  rw [this] at e₁
  rw [h₂] at e₂
  simp only [div_one, Real.exp_zero] at e₁ e₂
  have : Real.exp 1 = 1 := e₁.trans e₂.symm
  exact absurd this (by simp)

end TextMagnitude
