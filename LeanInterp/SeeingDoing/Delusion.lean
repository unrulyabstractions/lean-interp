import LeanInterp.SeeingDoing.Basic

/-!
# Auto-suggestive delusion: conditioning on one's own action as if an expert chose it

Ortega et al. (2021, Section 2) give the minimal case. A sequence model is trained on an
expert who knows a latent `θ` and acts on it. When the model acts itself, it does not know `θ`.
It samples an action from its marginal `Q(x) = ∑_θ p(θ) p(x | θ)`, and then conditions on that
action as if the expert had chosen it. Its belief over `θ` moves, but its own action carried no
information about `θ`. This is the **auto-suggestive delusion**.

The fix is to treat the action as an intervention `do(x)`. The intervened likelihood
`P(do(x) | θ) = Q(x)` does not depend on `θ`, so the belief stays at the prior
(`doBelief_eq_prior`). After an observation `y` of the action's effect, the intervened posterior
uses only the outcome likelihood: `P(θ | do(x), y) ∝ p(θ) p(y | x, θ)` against the delusional
`P(θ | x, y) ∝ p(θ) p(x | θ) p(y | x, θ)` (Ortega et al. 2021, Eq. 2; `doBelief_after_eq`).
"One cannot learn from one's own actions, but only from their effects."

**Which belief is right.** In the process that actually runs when the model acts, the latent is
drawn from the prior and the action from `Q`, independently (`selfGenerated`). Seeing in that
process is doing in the expert's model (`selfGenerated_seeing`), and its posterior is the prior
(`selfGenerated_posterior`). So treating own actions as interventions is not a choice of
convention: it is the correct conditional of the process the model is in.

In the prize model (`prize`) the expert opens the box with the prize. The model that conditions on
its own random box believes the prize is certain (`prize_delusion`); the true probability is
`1/2`.

## Main declarations

* `seeBelief`, `doBelief`, `doBelief_eq_prior`, `seeAfter`, `doAfter`, `doBelief_after_eq`.
* `selfGenerated`, `selfGenerated_posterior`, `selfGenerated_seeing`.
* `marginalAction`, `prize_marginalAction`, `prize_delusion`.
-/

namespace LeanInterp.SeeingDoing

open Finset

variable {Θ X Y : Type*} [Fintype Θ]

namespace Confounded

variable (M : Confounded Θ X Y)

/-- The model's **marginal action law** `Q(x) = ∑_θ p(θ) p(x | θ)`: how often the expert's
action is `x`, averaged over latents. A model that imitates without knowing `θ` samples from it. -/
def marginalAction (x : X) : ℝ := M.evidence x

/-- **The delusional belief** after the model's own action `x`, read as if the expert had chosen
it: `P(θ | x) ∝ p(θ) p(x | θ)`. -/
noncomputable def seeBelief (x : X) : Θ → ℝ := M.posterior x

/-- **The intervened belief** after the model's own action `x`: Bayes' rule with the intervened
likelihood `P(do(x) | θ) = Q(x)`, which is the same for every latent. -/
noncomputable def doBelief (x : X) : Θ → ℝ := bayes M.prior fun _ => M.marginalAction x

/-- **Doing leaves the belief at the prior** (Ortega et al. 2021, Section 2):
`P(θ | do(x)) = p(θ)` for every action of positive probability. -/
theorem doBelief_eq_prior (hprior : ∑ θ, M.prior θ = 1) {x : X} (hx : M.marginalAction x ≠ 0) :
    M.doBelief x = M.prior :=
  bayes_const hprior hx

/-- **The delusional posterior after an action and its effect**:
`P(θ | x, y) ∝ p(θ) p(x | θ) p(y | x, θ)` (Ortega et al. 2021, Eq. 2, left). -/
noncomputable def seeAfter (x : X) (y : Y) : Θ → ℝ :=
  bayes M.prior fun θ => M.act θ x * M.out θ x y

/-- **The intervened posterior after an action and its effect**: Bayes' rule with the likelihood
`P(do(x) | θ) p(y | x, θ) = Q(x) p(y | x, θ)`. -/
noncomputable def doAfter (x : X) (y : Y) : Θ → ℝ :=
  bayes M.prior fun θ => M.marginalAction x * M.out θ x y

/-- **Only the effect is evidence** (Ortega et al. 2021, Eq. 2, right): the intervened posterior
is `P(θ | do(x), y) ∝ p(θ) p(y | x, θ)`. The intervention drops the likelihood of the model's own
action. -/
theorem doBelief_after_eq {x : X} (hx : M.marginalAction x ≠ 0) (y : Y) :
    M.doAfter x y = bayes M.prior fun θ => M.out θ x y :=
  bayes_const_mul _ _ hx

/-! ### The process the model is actually in -/

/-- **The self-generated process.** When the model acts, the latent comes from the prior and the
action from the model's own law `Q`, which does not know the latent. The outcome still depends on
both. -/
def selfGenerated (Q : X → ℝ) : Confounded Θ X Y where
  prior := M.prior
  act _ x := Q x
  out := M.out

/-- In the self-generated process the action carries no information about the latent: the
posterior is the prior. -/
theorem selfGenerated_posterior (hprior : ∑ θ, M.prior θ = 1) {Q : X → ℝ} {x : X} (hx : Q x ≠ 0)
    (θ : Θ) : (M.selfGenerated Q).posterior x θ = M.prior θ :=
  (M.selfGenerated Q).posterior_eq_prior_of_act_const hprior hx (fun _ => rfl) θ

/-- **Seeing in the true process is doing in the expert's model.** For every action law `Q` of
the model, conditioning on the action in the self-generated process gives the intervened predictive
`∑_θ p(θ) p(y | x, θ)` of the expert's model. -/
theorem selfGenerated_seeing (hprior : ∑ θ, M.prior θ = 1) {Q : X → ℝ} {x : X} (hx : Q x ≠ 0)
    (y : Y) : (M.selfGenerated Q).seeing x y = M.doing x y := by
  rw [(M.selfGenerated Q).seeing_eq_doing_of_act_const hprior hx (fun _ => rfl)]
  rfl

end Confounded

/-! ### The prize model -/

open Confounded

/-- In the prize model the model's marginal action is a fair coin: `Q(x) = 1/2`. -/
theorem prize_marginalAction (x : Bool) : prize.marginalAction x = 1 / 2 := by
  cases x <;> norm_num [marginalAction, evidence, prize]

/-- **The delusion in the prize model.** The model opens box `true` at random, with
`Q(true) = 1/2`.

* Read as the expert's action, its own choice makes it certain that the prize is in box `true`
  and that it wins: `P(θ = true | x) = 1` and `p(prize | x) = 1`.
* Read as an intervention, its belief stays at the prior `1/2`, and so does its prediction.
* In the process that actually runs, the prize probability is `1/2`. The intervened prediction is
  right and the delusional one is wrong. -/
theorem prize_delusion :
    prize.seeBelief true true = 1 ∧ prize.seeing true true = 1 ∧
      prize.doBelief true true = 1 / 2 ∧ prize.doing true true = 1 / 2 ∧
        (prize.selfGenerated prize.marginalAction).seeing true true = 1 / 2 := by
  have hprior : ∑ θ, prize.prior θ = 1 := prize_isKernel.1.2
  have hQ : prize.marginalAction true ≠ 0 := by rw [prize_marginalAction]; norm_num
  refine ⟨by norm_num [seeBelief, posterior, bayes, prize], prize_seeing, ?_, prize_doing, ?_⟩
  · rw [doBelief_eq_prior _ hprior hQ]; rfl
  · rw [selfGenerated_seeing _ hprior hQ, prize_doing]

end LeanInterp.SeeingDoing
