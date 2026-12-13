import LeanInterp.SeeingDoing.Basic
import LeanInterp.Bridges.HomogenizationTilt

/-!
# Seeing the surround is a tilt by the log-likelihood

Text from the environment is evidence. A model that conditions on it updates its belief over modes
by Bayes' rule. This assumes one latent for the surround and for the model's own tokens: the model
reads the environment's text as if one of its own modes wrote it. This file identifies that
update with the library's exponential tilt (`Bridges.tilt`, the Gibbs policy of `RLForLLM`): the
posterior is the prior tilted at strength `1` by the reward `log p(x | θ)` (`bayes_eq_tilt`). So
conditioning on the surround is a special case of the tilt that the Homogenization and
TiltUnified bridges study.

Two consequences follow.

* **Evidence wakes faint modes.** In the research check's setting, two surround tokens typical of
  the faint mode raise its weight from `1/10` to `16/25` (`surround_wakes_faint_mode`).
* **Evidence cannot raise a dead mode.** A mode with prior weight zero keeps weight zero after any
  evidence (`bayes_eq_zero_of_eq_zero`, and through the tilt `posterior_eq_zero_of_prior_eq_zero`,
  which is `tilt_eq_zero_of_eq_zero`).

The identity is ours as stated; that Bayes' rule is an exponential reweighting by the
log-likelihood is standard.

## Main declarations

* `bayes_eq_tilt`, `Confounded.posterior_eq_tilt`, `Confounded.posterior_eq_zero_of_prior_eq_zero`.
* `surroundLik`, `surround_wakes_faint_mode`.
-/

namespace LeanInterp.SeeingDoing

open Finset Real

variable {Θ X Y : Type*} [Fintype Θ]

/-- **Bayes' rule is a tilt at strength `1` by the log-likelihood.** For a positive likelihood,
`w(θ) lik(θ) / ∑ w lik = tilt w (log ∘ lik) 1`. -/
theorem bayes_eq_tilt (w : Θ → ℝ) {lik : Θ → ℝ} (hlik : ∀ θ, 0 < lik θ) :
    bayes w lik = Bridges.tilt w (fun θ => log (lik θ)) 1 := by
  funext θ
  have hexp : ∀ θ, exp (1 * log (lik θ)) = lik θ := fun θ => by rw [one_mul, exp_log (hlik θ)]
  rw [Bridges.tilt_eq]
  simp only [Bridges.tiltNorm, hexp, bayes]

namespace Confounded

variable (M : Confounded Θ X Y)

/-- **Seeing text is tilting the prior over latents.** If every latent writes `x` with positive
probability, the posterior `p(θ | x)` is the prior tilted at strength `1` by `log p(x | θ)`. -/
theorem posterior_eq_tilt {x : X} (hact : ∀ θ, 0 < M.act θ x) :
    M.posterior x = Bridges.tilt M.prior (fun θ => log (M.act θ x)) 1 :=
  bayes_eq_tilt _ hact

/-- **No evidence raises a dead latent.** A latent of prior weight zero keeps posterior weight
zero, read through the tilt's support lemma `tilt_eq_zero_of_eq_zero`. -/
theorem posterior_eq_zero_of_prior_eq_zero {x : X} (hact : ∀ θ, 0 < M.act θ x) {θ : Θ}
    (h : M.prior θ = 0) : M.posterior x θ = 0 := by
  rw [M.posterior_eq_tilt hact]
  exact Bridges.tilt_eq_zero_of_eq_zero h

end Confounded

/-! ### The surround wakes a faint mode -/

/-- The likelihood of two surround tokens typical of the faint mode in the research check's
setting: the principal mode writes each with probability `1/5`, the faint mode with probability
`4/5`. -/
noncomputable def surroundLik : Fin 2 → ℝ := ![(1 / 5) ^ 2, (4 / 5) ^ 2]

/-- **Two surround tokens wake the faint mode.** Starting from prior weights `9/10` and `1/10`,
two tokens typical of the faint mode raise its weight to `16/25`. The update is a tilt by the
log-likelihood, so it can only reweight modes the prior already allows. -/
theorem surround_wakes_faint_mode :
    bayes ![9 / 10, 1 / 10] surroundLik 1 = 16 / 25 ∧
      bayes ![9 / 10, 1 / 10] surroundLik =
        Bridges.tilt ![9 / 10, 1 / 10] (fun θ => log (surroundLik θ)) 1 := by
  refine ⟨by norm_num [bayes, surroundLik, Fin.sum_univ_two], bayes_eq_tilt _ fun θ => ?_⟩
  fin_cases θ <;> norm_num [surroundLik]

end LeanInterp.SeeingDoing
