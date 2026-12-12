import LeanInterp.Persuasion.Prosecutor

/-!
# Sanity cases for the hypotheses (Kamenica and Gentzkow 2011)

Each theorem with a hypothesis in this folder is checked here, or next to its statement, on a
non-degenerate instance: the hypotheses hold and the conclusion says something.

* **Interior prior, threshold `0 < θ ≤ 1`, prior below the threshold.** The prosecutor example
  meets all of them (`prosecutor_hypotheses`). It is used by Proposition 1, Corollaries 1 and 2,
  the ceiling, and the tightness result `ceilingSignal_reaches_eq` of the bridge to behavior
  dynamics.
* **Concave `v̂`** (Remark 1, first part). In a zero-sum game, `v = -u`, Sender's payoff
  `v̂(μ) = -max_a E_μ u(a, ω)` is concave (`concaveOn_senderValue_of_zeroSum`). The matching game,
  where Receiver wants to guess the state, is an instance whose `v̂` is not constant
  (`matchingZeroSum_senderValue`).
* **Convex `v̂`** (Section III). With aligned payoffs, `v = u`, `v̂(μ) = max_a E_μ u(a, ω)` is
  convex (`convexOn_senderValue_of_aligned`). In the matching game full disclosure then gives
  Sender `1` (`matchingAligned_fullDisclosure_value`).
-/

namespace LeanInterp.Persuasion

open Finset

namespace Game

variable {Ω A : Type} [Fintype Ω] [Finite A] [Nonempty A] (G : Game Ω A)

/-- In any game, Receiver's best expected payoff `max_a E_μ u(a, ω)` is attained at `â(μ)`. -/
theorem expectedPayoff_le_chosenAction (μ : Ω → ℝ) (x : A) :
    expectedPayoff μ G.u x ≤ expectedPayoff μ G.u (G.chosenAction μ) :=
  (G.chosenAction_spec μ).1 x

/-- **A zero-sum game has a concave `v̂`.** If `v = -u`, then `v̂(μ) = -E_μ u(â(μ), ω)` is minus a
maximum of linear functions of `μ`. -/
theorem concaveOn_senderValue_of_zeroSum (hzs : ∀ a ω, G.v a ω = -G.u a ω) :
    ConcaveOn ℝ (beliefs Ω) G.senderValue := by
  have hneg : ∀ μ x, expectedPayoff μ G.v x = -expectedPayoff μ G.u x := fun μ x => by
    simp only [expectedPayoff, hzs, mul_neg, sum_neg_distrib]
  refine ⟨convex_beliefs, fun μ _ ν _ a b ha hb _ => ?_⟩
  simp only [senderValue, smul_eq_mul, hneg, expectedPayoff_mix]
  set m := G.chosenAction (a • μ + b • ν)
  have h1 := mul_le_mul_of_nonneg_left (G.expectedPayoff_le_chosenAction μ m) ha
  have h2 := mul_le_mul_of_nonneg_left (G.expectedPayoff_le_chosenAction ν m) hb
  linarith

/-- **Aligned payoffs give a convex `v̂`.** If `v = u`, then `v̂(μ) = E_μ u(â(μ), ω)` is a maximum
of linear functions of `μ`. -/
theorem convexOn_senderValue_of_aligned (hal : ∀ a ω, G.v a ω = G.u a ω) :
    ConvexOn ℝ (beliefs Ω) G.senderValue := by
  have hsame : ∀ μ x, expectedPayoff μ G.v x = expectedPayoff μ G.u x := fun μ x => by
    simp only [expectedPayoff, hal]
  refine ⟨convex_beliefs, fun μ _ ν _ a b ha hb _ => ?_⟩
  simp only [senderValue, smul_eq_mul, hsame, expectedPayoff_mix]
  set m := G.chosenAction (a • μ + b • ν)
  have h1 := mul_le_mul_of_nonneg_left (G.expectedPayoff_le_chosenAction μ m) ha
  have h2 := mul_le_mul_of_nonneg_left (G.expectedPayoff_le_chosenAction ν m) hb
  linarith

end Game

/-- **The prosecutor example meets every standing hypothesis**: an interior prior, a threshold in
`(0, 1]`, and a prior probability of guilt strictly below the threshold. -/
theorem prosecutor_hypotheses :
    IsInterior prosecutorPrior ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      eventProb prosecutorPrior {true} < 1 / 2 := by
  refine ⟨prosecutorPrior_isInterior, by norm_num, by norm_num, ?_⟩
  rw [eventProb_guilty]
  norm_num [prosecutorPrior]

/-- **The matching game, zero-sum.** Receiver guesses the state and gets `1` when right. Sender
gets `-1` when she is right. -/
def matchingZeroSum : Game Bool Bool where
  u a ω := if a = ω then 1 else 0
  v a ω := -(if a = ω then 1 else 0)

/-- **The matching game, aligned.** Sender's payoff equals Receiver's. -/
def matchingAligned : Game Bool Bool where
  u a ω := if a = ω then 1 else 0
  v a ω := if a = ω then 1 else 0

/-- The zero-sum matching game has a concave `v̂`, so no disclosure is optimal there. -/
theorem matchingZeroSum_concaveOn : ConcaveOn ℝ (beliefs Bool) matchingZeroSum.senderValue :=
  matchingZeroSum.concaveOn_senderValue_of_zeroSum fun _ _ => rfl

/-- The concave case is not trivial: in the zero-sum matching game Sender gets `-1` at a certain
belief and `-1/2` at the uniform belief. -/
theorem matchingZeroSum_senderValue :
    matchingZeroSum.senderValue (pointBelief true) = -1 ∧
      matchingZeroSum.senderValue (fun _ => 1 / 2) = -1 / 2 := by
  have hval : ∀ μ, matchingZeroSum.senderValue μ
      = -expectedPayoff μ matchingZeroSum.u (matchingZeroSum.chosenAction μ) := fun μ => by
    simp only [Game.senderValue, expectedPayoff, matchingZeroSum, mul_neg, sum_neg_distrib]
  have hopt := fun μ => (matchingZeroSum.chosenAction_spec μ).1
  constructor
  · have h := hopt (pointBelief true) true
    rw [hval]
    revert h
    generalize matchingZeroSum.chosenAction (pointBelief true) = x
    cases x <;> norm_num [expectedPayoff, matchingZeroSum, pointBelief, Fintype.sum_bool]
  · rw [hval]
    generalize matchingZeroSum.chosenAction (fun _ => 1 / 2) = x
    cases x <;> norm_num [expectedPayoff, matchingZeroSum, Fintype.sum_bool]

/-- The aligned matching game has a convex `v̂`, so full disclosure is optimal there. -/
theorem matchingAligned_convexOn : ConvexOn ℝ (beliefs Bool) matchingAligned.senderValue :=
  matchingAligned.convexOn_senderValue_of_aligned fun _ _ => rfl

/-- In the aligned matching game, full disclosure gives Sender `1` at the prosecutor's prior: the
receiver always guesses right. -/
theorem matchingAligned_fullDisclosure_value :
    matchingAligned.signalValue prosecutorPrior fullDisclosure = 1 := by
  have hμ := prosecutorPrior_isInterior.1
  have hpoint : ∀ ω, matchingAligned.senderValue (pointBelief ω) = 1 := fun ω => by
    have h := (matchingAligned.chosenAction_spec (pointBelief ω)).1 ω
    have hv : matchingAligned.senderValue (pointBelief ω)
        = expectedPayoff (pointBelief ω) matchingAligned.u
            (matchingAligned.chosenAction (pointBelief ω)) :=
      rfl
    rw [hv]
    revert h
    generalize matchingAligned.chosenAction (pointBelief ω) = x
    cases ω <;> cases x <;> norm_num [expectedPayoff, matchingAligned, pointBelief,
      Fintype.sum_bool]
  rw [matchingAligned.signalValue_eq_expect hμ.1, expect_induced_fullDisclosure hμ.1]
  simp only [hpoint, mul_one]
  exact hμ.2

end LeanInterp.Persuasion
