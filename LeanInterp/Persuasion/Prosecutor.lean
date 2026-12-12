import LeanInterp.Persuasion.Threshold
import LeanInterp.Persuasion.Disclosure

/-!
# The prosecutor example (Kamenica and Gentzkow 2011, introduction and Section I.B)

A prosecutor (Sender) wants a judge (Receiver) to convict. The defendant is guilty or innocent,
and both share the prior `Pr(guilty) = 0.3`. The judge gets `1` for the just action (convict the
guilty, acquit the innocent) and `0` otherwise. So she convicts exactly when her posterior of
guilt is at least `1/2`. The prosecutor gets `1` for a conviction, whatever the state.

The prosecutor's optimal investigation is the binary signal of equation (1):

`π(i | innocent) = 4/7`, `π(g | innocent) = 3/7`, `π(i | guilty) = 0`, `π(g | guilty) = 1`.

The judge sees `g` with probability `0.6`, and then her posterior of guilt is exactly `1/2`. So
she convicts with probability `0.6`, although only 30 percent of defendants are guilty. Without
information she always acquits; with full information she convicts 30 percent of the time.

We encode states and actions as `Bool`: the state `true` is guilty, the action `true` is convict,
and the realization `true` is `g`.

## Main declarations

* `prosecutorGame`, `prosecutorPrior`, `investigation`: the example's data.
* `prosecutorGame_senderValue`: `v̂(μ) = 1[μ(guilty) ≥ 1/2]`, the step function of Figure 2A.
* `investigation_signalProb_g`, `investigation_posterior_g`, `investigation_posterior_i`:
  `Pr(g) = 0.6` and the posteriors `1/2` and `0` (Figure 2B).
* `investigation_value`: the judge convicts with probability `0.6`.
* `prosecutor_concaveClosure`: `V(μ) = min(1, 2μ(guilty))` (Figure 2C), so `V(0.3) = 0.6`.
* `prosecutor_value_le`, `investigation_optimal`: no signal does better than `0.6`.
* `prosecutor_benefits`, `prosecutor_noInformation_value`, `prosecutor_fullDisclosure_value`.
-/

namespace LeanInterp.Persuasion

open Finset

/-- **The prosecutor game.** States and actions are `Bool`: state `true` is guilty, action `true`
is convict. The judge gets `1` when her action matches the state. The prosecutor gets `1` for a
conviction. -/
def prosecutorGame : Game Bool Bool where
  u a ω := if a = ω then 1 else 0
  v a _ := if a then 1 else 0

/-- **The shared prior** `Pr(guilty) = 0.3`. -/
noncomputable def prosecutorPrior : Bool → ℝ := fun ω => if ω then 3 / 10 else 7 / 10

/-- **The optimal investigation**, equation (1). Realization `true` is `g`, `false` is `i`. A
guilty defendant always yields `g`; an innocent one yields `g` with probability `3/7`. -/
noncomputable def investigation : Signal Bool Bool where
  prob ω s := if ω then (if s then 1 else 0) else (if s then 3 / 7 else 4 / 7)
  nonneg ω s := by cases ω <;> cases s <;> norm_num
  sum_eq_one ω := by cases ω <;> norm_num [Fintype.sum_bool]

/-- The prior is interior: both states have positive probability. -/
theorem prosecutorPrior_isInterior : IsInterior prosecutorPrior := by
  refine ⟨⟨fun ω => ?_, ?_⟩, fun ω => ?_⟩
  · cases ω <;> norm_num [prosecutorPrior]
  · norm_num [prosecutorPrior, Fintype.sum_bool]
  · cases ω <;> norm_num [prosecutorPrior]

/-- The probability of guilt is the probability of the event `{guilty}`. -/
theorem eventProb_guilty (μ : Bool → ℝ) : eventProb μ {true} = μ true := by
  simp only [eventProb, sum_singleton]

/-- **The judge convicts exactly when `μ(guilty) ≥ 1/2`.** Convicting gives her `μ(guilty)` and
acquitting `1 - μ(guilty)`. At `1/2` she is indifferent and convicts, as the prosecutor prefers.
So the prosecutor's payoff is the step function of Figure 2A. -/
theorem prosecutorGame_senderValue {μ : Bool → ℝ} (hμ : IsBelief μ) :
    prosecutorGame.senderValue μ = thresholdValue {true} (1 / 2) μ := by
  have hsum : μ true + μ false = 1 := by simpa only [Fintype.sum_bool] using hμ.2
  have hu : ∀ a, expectedPayoff μ prosecutorGame.u a = if a then μ true else μ false := by
    intro a; cases a <;> simp [expectedPayoff, prosecutorGame]
  have hv : ∀ a, expectedPayoff μ prosecutorGame.v a = if a then 1 else 0 := by
    intro a; cases a <;> simp [expectedPayoff, prosecutorGame, hsum]
  have heq : prosecutorGame.IsEquilibriumAction μ (decide (1 / 2 ≤ μ true)) := by
    by_cases h : 1 / 2 ≤ μ true
    · simp only [h, decide_true]
      refine ⟨fun a => ?_, fun a _ => ?_⟩ <;> cases a
      · simp only [hu]; norm_num; linarith
      · exact le_rfl
      · simp only [hv]; norm_num
      · exact le_rfl
    · simp only [h, decide_false]
      refine ⟨fun a => ?_, fun a ha => ?_⟩ <;> cases a
      · exact le_rfl
      · simp only [hu]; norm_num; linarith
      · exact le_rfl
      · have := ha false
        simp only [hu] at this
        norm_num at this
        linarith
  rw [prosecutorGame.senderValue_eq_of_isEquilibriumAction heq, hv, thresholdValue,
    eventProb_guilty]
  simp

/-- **The judge sees `g` with probability `0.6`.** -/
theorem investigation_signalProb_g : signalProb prosecutorPrior investigation true = 3 / 5 := by
  norm_num [signalProb, investigation, prosecutorPrior, Fintype.sum_bool]

/-- The judge sees `i` with probability `0.4`. -/
theorem investigation_signalProb_i : signalProb prosecutorPrior investigation false = 2 / 5 := by
  norm_num [signalProb, investigation, prosecutorPrior, Fintype.sum_bool]

/-- **After `g`, the judge's posterior of guilt is exactly `1/2`**: she is indifferent. -/
theorem investigation_posterior_g : posterior prosecutorPrior investigation true true = 1 / 2 := by
  rw [posterior, investigation_signalProb_g]
  norm_num [investigation, prosecutorPrior]

/-- **After `i`, the judge is certain of innocence**: her posterior of guilt is `0`. -/
theorem investigation_posterior_i : posterior prosecutorPrior investigation false true = 0 := by
  rw [posterior, investigation_signalProb_i]
  norm_num [investigation, prosecutorPrior]

/-- **The judge convicts with probability `0.6`** under the investigation of equation (1). -/
theorem investigation_value : prosecutorGame.signalValue prosecutorPrior investigation = 3 / 5 := by
  have hμ := prosecutorPrior_isInterior.1
  have hg := posterior_isBelief (π := investigation) (s := true) hμ
    (by rw [investigation_signalProb_g]; norm_num)
  have hi := posterior_isBelief (π := investigation) (s := false) hμ
    (by rw [investigation_signalProb_i]; norm_num)
  rw [prosecutorGame.signalValue_eq_expect hμ.1, expect_induced, Fintype.sum_bool,
    prosecutorGame_senderValue hg, prosecutorGame_senderValue hi,
    investigation_signalProb_g, investigation_signalProb_i, thresholdValue, thresholdValue,
    eventProb_guilty, eventProb_guilty, investigation_posterior_g, investigation_posterior_i]
  norm_num

/-- **The concave closure in the example** is `V(μ) = min(1, 2μ(guilty))`: `2μ` up to `1/2`,
then `1` (Figure 2C). -/
theorem prosecutor_concaveClosure {μ : Bool → ℝ} (hμ : IsBelief μ) :
    concaveClosure prosecutorGame.senderValue μ = min 1 (2 * μ true) := by
  rw [concaveClosure_congr (fun ν hν => prosecutorGame_senderValue hν),
    concaveClosure_thresholdValue hμ {true} (by norm_num) (by norm_num), eventProb_guilty]
  congr 1
  ring

/-- **The value of an optimal signal is `V(0.3) = 0.6`** (Corollary 2 in the example). -/
theorem prosecutor_concaveClosure_prior :
    concaveClosure prosecutorGame.senderValue prosecutorPrior = 3 / 5 := by
  rw [prosecutor_concaveClosure prosecutorPrior_isInterior.1]
  norm_num [prosecutorPrior]

/-- **No signal convicts more than 60 percent of defendants.** -/
theorem prosecutor_value_le {S : Type} [Fintype S] (π : Signal Bool S) :
    prosecutorGame.signalValue prosecutorPrior π ≤ 3 / 5 := by
  rw [← prosecutor_concaveClosure_prior]
  exact prosecutorGame.signalValue_le_concaveClosure prosecutorPrior_isInterior.1 π

/-- **The investigation of equation (1) is optimal.** -/
theorem investigation_optimal {S : Type} [Fintype S] (π : Signal Bool S) :
    prosecutorGame.signalValue prosecutorPrior π
      ≤ prosecutorGame.signalValue prosecutorPrior investigation := by
  rw [investigation_value]
  exact prosecutor_value_le π

/-- **Without information the judge always acquits**: `v̂(0.3) = 0`. -/
theorem prosecutor_noInformation_value : prosecutorGame.senderValue prosecutorPrior = 0 := by
  rw [prosecutorGame_senderValue prosecutorPrior_isInterior.1, thresholdValue, eventProb_guilty]
  norm_num [prosecutorPrior]

/-- **With full information the judge convicts 30 percent of the time.** -/
theorem prosecutor_fullDisclosure_value :
    prosecutorGame.signalValue prosecutorPrior fullDisclosure = 3 / 10 := by
  have hμ := prosecutorPrior_isInterior.1
  rw [prosecutorGame.signalValue_eq_expect hμ.1, expect_induced_fullDisclosure hμ.1,
    Fintype.sum_bool, prosecutorGame_senderValue (pointBelief_isBelief true),
    prosecutorGame_senderValue (pointBelief_isBelief false)]
  norm_num [thresholdValue, eventProb_guilty, pointBelief, prosecutorPrior]

/-- **The prosecutor benefits from persuasion** (Corollary 2: `V(0.3) = 0.6 > 0 = v̂(0.3)`). -/
theorem prosecutor_benefits : prosecutorGame.BenefitsFromPersuasion prosecutorPrior :=
  ⟨Bool, inferInstance, investigation, by
    rw [investigation_value, prosecutor_noInformation_value]; norm_num⟩

end LeanInterp.Persuasion
