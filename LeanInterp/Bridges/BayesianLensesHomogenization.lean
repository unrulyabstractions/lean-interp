import LeanInterp.BayesianLenses.Deterministic
import LeanInterp.Homogenization.Behavior

/-!
# Bridge: which prompts and responses produce a behavior? (Smithe and Rios-Sialer)

Rios-Sialer's *Homogenization* (Section 4, Eqs. 4 and 5) defines the behavior distribution of a
language model as a pushforward. A community draws a prompt `x` from `U`. The model draws a
response `y` from `llm x`. A behavior characterization scores the response, `B(y)`. The global
behavior distribution `β_U` is the distribution of the score.

In the shared Markov category `DStoch`, this is the composite channel `llm ≫ B` applied to the
prior `U`. Smithe's Bayesian inversion of that composite answers the reverse question: given an
observed behavior `b`, which prompts and responses produced it? We prove two things.

* **The posterior over responses given a behavior is conditioning on a fibre**
  (`responsePosterior_apply`). It is the model's response distribution, averaged over the
  community, restricted to the responses that score `b` and rescaled. The rescaling constant is
  `β_U(b)`, the global behavior distribution of Eq. 5.
* **The posterior over prompts given a behavior is a two-stage inference**
  (`promptPosterior_behavior`). First infer the response from the behavior, then infer the prompt
  from the response. This is Smithe's Theorem 5.2 for the composite `llm ≫ B`.

`behavior_example` is a non-degenerate case: a model on pairs of tokens whose score reads only the
first token, so the behavior `b` does not determine the response.
-/

noncomputable section

namespace Bridges.BayesianLensesHomogenization

open CategoryTheory LeanInterp BayesianLenses Homogenization
open scoped ENNReal

variable {X Y : Type} {n : ℕ}

/-- The model `llm`, a kernel from prompts to responses, as a channel of `DStoch`. -/
def modelChannel (llm : X → PMF Y) : DStoch.of X ⟶ DStoch.of Y := DStoch.ofKernel llm

/-- The scoring function as a channel of `DStoch`. -/
def scoreChannel (B : BehaviorCharacterization Y n) : DStoch.of Y ⟶ DStoch.of (Fin n → ℝ) :=
  DStoch.ofFun B.score

/-- **The global behavior distribution is the composite channel at the prior** (Eq. 5). Drawing
a prompt from `U`, a response from the model, and scoring it, is pushing `U` through
`modelChannel llm ≫ scoreChannel B`. -/
theorem globalBehaviorDistribution_eq_bind (U : PMF X) (llm : X → PMF Y)
    (B : BehaviorCharacterization Y n) :
    globalBehaviorDistribution U llm B = U.bind (modelChannel llm ≫ scoreChannel B) := rfl

/-- The distribution of responses, averaged over the community, mapped through the score, is the
global behavior distribution (Eq. 5). -/
theorem map_score_bind (U : PMF X) (llm : X → PMF Y) (B : BehaviorCharacterization Y n) :
    (U.bind llm).map B.score = globalBehaviorDistribution U llm B := by
  rw [globalBehaviorDistribution_eq_bind, bind_comp, ← pushforward_ofFun]
  rfl

open Classical in
/-- **The posterior over responses given a behavior** (Smithe Section 4.1.1.4 for the scoring
function). If the behavior `b` can happen, the posterior probability of a response `y` is the
community's response probability, restricted to responses that score `b` and divided by
`β_U(b)`. -/
theorem responsePosterior_apply (U : PMF X) (llm : X → PMF Y) (B : BehaviorCharacterization Y n)
    {b : Fin n → ℝ} (hb : globalBehaviorDistribution U llm B b ≠ 0) (y : Y) :
    bayesInverse (scoreChannel B) (U.bind llm) b y =
      if B.score y = b then (globalBehaviorDistribution U llm B b)⁻¹ * (U.bind llm) y else 0 := by
  rw [← map_score_bind] at hb ⊢
  convert bayesInverse_ofFun_apply B.score (U.bind llm) hb y using 2
  rfl

/-- **Inverting a behavior in two stages** (Smithe Theorem 5.2 for `llm ≫ B`). The posterior over
prompts given a behavior is almost-equal to the posterior over prompts given a response, applied
to the posterior over responses given the behavior. The equality holds for every behavior that can
happen. -/
theorem promptPosterior_behavior (U : PMF X) (llm : X → PMF Y) (B : BehaviorCharacterization Y n) :
    AlmostEq (globalBehaviorDistribution U llm B)
      (bayesInverse (modelChannel llm ≫ scoreChannel B) U)
      (bayesInverse (scoreChannel B) (U.bind (modelChannel llm)) ≫
        bayesInverse (modelChannel llm) U) := by
  rw [globalBehaviorDistribution_eq_bind]
  exact bayesInverse_comp _ _ U

/-! ### A non-degenerate instance -/

/-- A score with one axis that reads only the first token of a pair: `1` if the first token is
`true`, `0` otherwise. Different responses share a score. -/
def firstToken : BehaviorCharacterization (Bool × Bool) 1 where
  score y _ := if y.1 then 1 else 0
  score_mem y _ := by split_ifs <;> simp

/-- A model on pairs of tokens that returns each of the four pairs with probability `1/4`. -/
def uniformPairs : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ => 4⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp))

open Classical in
/-- **A non-degenerate behavior posterior.** One prompt, the uniform model on pairs of tokens, and
a score that reads the first token. Given the behavior "first token `true`", the responses
`(true, false)` and `(true, true)` both have positive posterior probability, and the responses
starting with `false` have none. So the behavior does not determine the response, and the
posterior is conditioning on a fibre with two elements. -/
theorem behavior_example :
    let U : PMF Unit := PMF.pure ()
    let b : Fin 1 → ℝ := firstToken.score (true, false)
    globalBehaviorDistribution U (fun _ => uniformPairs) firstToken b ≠ 0 ∧
    bayesInverse (scoreChannel firstToken) (U.bind fun _ => uniformPairs) b (true, false) ≠ 0 ∧
    bayesInverse (scoreChannel firstToken) (U.bind fun _ => uniformPairs) b (true, true) ≠ 0 ∧
    bayesInverse (scoreChannel firstToken) (U.bind fun _ => uniformPairs) b (false, true) = 0 := by
  intro U b
  have hbind : U.bind (fun _ => uniformPairs) = uniformPairs := PMF.pure_bind _ _
  have hb : globalBehaviorDistribution U (fun _ => uniformPairs) firstToken b ≠ 0 := by
    rw [← map_score_bind, hbind]
    refine (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2
      ⟨(true, false), (PMF.mem_support_iff _ _).2 ?_, rfl⟩)
    simp [uniformPairs]
  have hinv : (globalBehaviorDistribution U (fun _ => uniformPairs) firstToken b)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (PMF.apply_ne_top _ _)
  have hfirst : ∀ y : Bool × Bool, y.1 = true → firstToken.score y = b := by
    intro y hy; funext i; simp [firstToken, b, hy]
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [responsePosterior_apply U _ firstToken hb, ite_eq_left (hfirst _ rfl), hbind]
    exact mul_ne_zero hinv (by simp [uniformPairs])
  · rw [responsePosterior_apply U _ firstToken hb, ite_eq_left (hfirst _ rfl), hbind]
    exact mul_ne_zero hinv (by simp [uniformPairs])
  · rw [responsePosterior_apply U _ firstToken hb, ite_eq_right]
    intro h
    have := congrFun h 0
    simp [firstToken, b] at this

end Bridges.BayesianLensesHomogenization
