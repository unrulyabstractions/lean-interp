import LeanInterp.SeeingDoing.LockIn
import LeanInterp.BehaviorDynamics.RetrainingFixation

/-!
# The same lottery as retraining, and how temperature biases it

**Same law.** Retraining a model on its own samples (the Wright-Fisher chain of
`BehaviorDynamics.Retraining`) fixes on name `i` with probability tending to its starting share
`p(i)` (`tendsto_retrain_fixedAt`). Self-conditioning on its own tokens locks the belief onto mode
`i` with probability tending to its prior weight `p(i)` (`tendsto_lockedAt`). Both rest on a
martingale: the share under retraining (`retrain_share_iterate`) and the belief under seeing
(`modeChain_expect_share`). We put the two side by side (`lockIn_same_law_as_retrain`).

The Lean statement is a conjunction of two limits with the same value. The difference in scope is
interpretation and is not formalized: retraining draws once and overwrites the weights, while
in-context lock-in keeps the weights and is drawn again in every new context.

**Temperature below 1 breaks the martingale.** A model that samples from a sharpened predictive,
here the square of the mixture renormalized (temperature `1/2`), but still updates its belief by
Bayes' rule, no longer keeps the faint mode at its prior weight. In the research check's setting
one token already lowers the faint mode's expected weight from `1/10` to `89/1538`
(`sharpened_faint_weight`, `sharpened_breaks_martingale`). At temperature `1` it stays at `1/10`
(`faint_weight_one_step`).

## Main declarations

* `lockIn_same_law_as_retrain`.
* `sharpenedChain`, `faint_weight_one_step`, `sharpened_faint_weight`,
  `sharpened_breaks_martingale`.
-/

namespace LeanInterp.SeeingDoing

open Finset Filter Topology

/-- **Self-conditioning and retraining run the same lottery.** For a prior `p` on `n` modes:

* under self-conditioning on distinguishable modes (`BC ≤ ρ < 1`), the belief keeps `p(i)` in
  expectation and locks onto mode `i` with probability tending to `p(i)`;
* under retraining with `m ≥ 2` samples per round, the share of name `i` keeps `p(i)` in
  expectation and fixes on `i` with probability tending to `p(i)`. -/
theorem lockIn_same_law_as_retrain {n m : ℕ} (hm : 2 ≤ m) {Tok : Type*} [Fintype Tok]
    {q : Fin n → Tok → ℝ} (hq : ∀ θ, IsProbabilityVector (q θ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hbc : ∀ a b, a ≠ b → bhattacharyya q a b ≤ ρ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    (∀ t, (modeChain q).expect t (fun w => w i) p = p i) ∧
      Tendsto (fun t => (modeChain q).expect t (lockedAt ε i) p) atTop (𝓝 (p i)) ∧
      (∀ k, BehaviorDynamics.retrainExpect m k (fun r => r i) p = p i) ∧
      Tendsto (fun k => BehaviorDynamics.retrainExpect m k (BehaviorDynamics.fixedAt i) p) atTop
        (𝓝 (p i)) :=
  ⟨fun t => modeChain_expect_share hq hp t i, tendsto_lockedAt hq hρ0 hρ1 hbc hp hε0 hε1 i,
    fun k => BehaviorDynamics.retrain_share_iterate (by omega) k hp.2 i,
    BehaviorDynamics.tendsto_retrain_fixedAt hm hp i⟩

/-! ### Temperature below 1 -/

variable {Θ Tok : Type*} [Fintype Θ] [Fintype Tok]

/-- **Sampling at temperature `1/2` while updating by Bayes.** The model draws its next token from
the square of the mixture predictive, renormalized, and then updates its belief by Bayes' rule on
the token it drew. -/
noncomputable def sharpenedChain (q : Θ → Tok → ℝ) : SelfChain (Θ → ℝ) Tok where
  pred w y := mixturePred q w y ^ 2 / ∑ y', mixturePred q w y' ^ 2
  update w y := bayes w fun θ => q θ y

/-- At temperature `1`, one token keeps the faint mode's expected weight at `1/10`. -/
theorem faint_weight_one_step :
    (modeChain twoModes).step (fun w => w 1) faintPrior = 1 / 10 := by
  rw [modeChain_step_share twoModes_isLaw faintPrior_isLaw.1]
  rfl

/-- **At temperature `1/2` the faint mode loses weight.** One token drawn from the squared
predictive lowers the faint mode's expected weight from `1/10` to `89/1538`. The predictive gives
token `1` probability `37/50` and token `0` probability `13/50`. Squaring moves the draw toward
token `1`, after which the faint mode's posterior is only `1/37`. -/
theorem sharpened_faint_weight :
    (sharpenedChain twoModes).step (fun w => w 1) faintPrior = 89 / 1538 := by
  norm_num [SelfChain.step, sharpenedChain, mixturePred, bayes, twoModes, faintPrior,
    Fin.sum_univ_two]

/-- **Temperature below `1` breaks the martingale**: the faint mode's expected weight after one
token falls strictly below its prior weight. -/
theorem sharpened_breaks_martingale :
    (sharpenedChain twoModes).step (fun w => w 1) faintPrior < faintPrior 1 := by
  rw [sharpened_faint_weight]
  norm_num [faintPrior]

end LeanInterp.SeeingDoing
