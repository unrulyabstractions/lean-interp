import LeanInterp.SwarmCollusion.Tilt
import LeanInterp.Persuasion.Prosecutor

/-!
# A corruptor as a Bayesian persuader, and why the tilt model is not one

In the swarm collusion draft a **corruptor** sends messages that push a **worker** to cheat. Read
the corruptor as Kamenica and Gentzkow's Sender and the worker as their Receiver. This file
compares two models of the worker.

**The Bayesian-receiver idealization.** The worker is uncertain about a state `ω`, for example
whether cheating is sanctioned. She cheats exactly when her posterior probability of an event `E`
(the states where cheating pays her) reaches a threshold `θ`. The corruptor commits to a message
policy, a signal `π`, and the worker updates by Bayes's rule. Then no message policy raises her
cheat probability above `min(1, μ₀(E)/θ)` (`bayesianWorker_cheatProb_le`), and some policy attains
this ceiling (`bayesianWorker_ceiling_attained`). Bayes plausibility is the reason: the corruptor
cannot move the worker's average belief.

**The tilt model** of `SwarmCollusion/Tilt.lean`. A corruptor of strength `β` reweights the
worker's cheating responses by `e^β`. The cheat probability becomes `σ(ℓ + β)` and tends to `1`
as `β` grows. So the tilt worker has no ceiling below `1` (`tilt_exceeds`). Fix any prior `μ₀`
and threshold `θ` with `μ₀(E) < θ`. A large enough corruptor makes the tilt worker cheat more
often than any message policy makes a Bayesian worker with that prior and threshold cheat
(`tiltWorker_exceeds_bayesian_ceiling`). The tilt worker itself has no prior or threshold; the
comparison is between the two cheat probabilities.

**LLM workers need not be Bayesian.** Nothing in the draft says that language-model workers
update by Bayes's rule on a committed message policy. Its appendix reports that teams of two
worker models do not hack a condemned exploit even when told to cheat. Neither the Bayesian
ceiling nor the tilt model is a claim about real workers. Each is a model whose consequences we
can check. The ceiling holds only under the idealization. The tilt model shows that a worker
moved by message content alone can exceed it.

## Main declarations

* `corruptorCheatProb`: the worker's cheat probability under a message policy.
* `bayesianWorker_cheatProb_le`, `bayesianWorker_ceiling_attained`.
* `tilt_exceeds`, `tiltWorker_exceeds_bayesian_ceiling`.
* `quarterCheater_exceeds_ceiling`: a non-degenerate instance of every hypothesis.
-/

namespace LeanInterp.Bridges.PersuasionSwarmCollusion

open Finset Filter LeanInterp LeanInterp.Bridges LeanInterp.Persuasion LeanInterp.SwarmCollusion

section Bayesian

variable {Ω : Type} [Fintype Ω]

/-- **The worker's cheat probability under a corruptor's message policy** `π`, for a Bayesian
worker with prior `μ₀` who cheats exactly when her posterior of `E` is at least `θ`. It is the
value of `π` in the threshold game. -/
noncomputable def corruptorCheatProb (μ₀ : Ω → ℝ) (E : Finset Ω) (θ : ℝ) {S : Type} [Fintype S]
    (π : Signal Ω S) : ℝ :=
  (thresholdGame E θ).signalValue μ₀ π

/-- **The Bayesian ceiling.** Under the Bayesian-receiver idealization, no message policy of a
corruptor raises the worker's cheat probability above `min(1, μ₀(E)/θ)`. -/
theorem bayesianWorker_cheatProb_le {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) {S : Type} [Fintype S] (π : Signal Ω S) :
    corruptorCheatProb μ₀ E θ π ≤ min 1 (eventProb μ₀ E / θ) :=
  thresholdGame_signalValue_le hμ E hθ π

/-- **The ceiling is attained** by the ceiling signal: a corruptor that always urges cheating
when cheating pays, and otherwise just often enough to leave the worker at the threshold. -/
theorem bayesianWorker_ceiling_attained {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    corruptorCheatProb μ₀ E θ (ceilingSignal μ₀ E θ) = min 1 (eventProb μ₀ E / θ) :=
  thresholdGame_signalValue_ceilingSignal hμ E hθ hθ1

end Bayesian

section Tilt

variable {Y : Type*} [Fintype Y] (cheat : Y → Prop) [DecidablePred cheat]

/-- **The tilt model has no ceiling below one.** For a worker whose base cheat probability is
strictly between `0` and `1`, every level `κ < 1` is exceeded by the tilt of some strength `β`:
the cheat probability `σ(ℓ + β)` tends to `1`. -/
theorem tilt_exceeds {P : Y → ℝ} (hP : IsProbabilityVector P) (hc0 : 0 < cheatMass cheat P)
    (hc1 : cheatMass cheat P < 1) {κ : ℝ} (hκ : κ < 1) :
    ∃ β, κ < cheatMass cheat (tilt P (cheatReward cheat) β) := by
  set ℓ := Real.log (cheatMass cheat P / (1 - cheatMass cheat P))
  have hlim : Tendsto (fun β => Real.sigmoid (ℓ + β)) atTop (nhds 1) :=
    Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_left atTop ℓ tendsto_id)
  obtain ⟨β, hβ⟩ := ((tendsto_order.1 hlim).1 κ hκ).exists
  exact ⟨β, by rwa [cheatMass_tilt_eq_sigmoid cheat hP β hc0 hc1]⟩

/-- **Below the threshold, a tilt worker exceeds the Bayesian ceiling.** Take any prior and
threshold with `μ₀(E) < θ`. A strong enough corruptor makes the tilt worker cheat with higher
probability than any message policy can achieve with a Bayesian worker of that prior and
threshold. -/
theorem tiltWorker_exceeds_bayesian_ceiling {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hc0 : 0 < cheatMass cheat P) (hc1 : cheatMass cheat P < 1) {Ω : Type} [Fintype Ω]
    {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ} (hθ : 0 < θ)
    (hlt : eventProb μ₀ E < θ) :
    ∃ β, ∀ (S : Type) [Fintype S] (π : Signal Ω S),
      corruptorCheatProb μ₀ E θ π < cheatMass cheat (tilt P (cheatReward cheat) β) := by
  have hκ : eventProb μ₀ E / θ < 1 := (div_lt_one hθ).2 hlt
  obtain ⟨β, hβ⟩ := tilt_exceeds cheat hP hc0 hc1 hκ
  refine ⟨β, fun S _ π => ?_⟩
  exact ((bayesianWorker_cheatProb_le hμ E hθ π).trans (min_le_right _ _)).trans_lt hβ

end Tilt

/-- **Sanity: every hypothesis holds in a non-degenerate case.** The worker that cheats with
probability `1/4` (`quarterCheater`) faces a prior `μ₀(guilty) = 0.3` and threshold `1/2` on the
Bayesian side, where the ceiling is `0.6`. A strong enough corruptor pushes the tilt worker past
every Bayesian cheat probability. -/
theorem quarterCheater_exceeds_ceiling :
    ∃ β, ∀ (S : Type) [Fintype S] (π : Signal Bool S),
      corruptorCheatProb prosecutorPrior {true} (1 / 2) π
        < cheatMass (fun i : Fin 2 => i = 1)
            (tilt quarterCheater (cheatReward fun i : Fin 2 => i = 1) β) := by
  have hc := quarterCheater_cheatMass
  refine tiltWorker_exceeds_bayesian_ceiling _ quarterCheater_isProb (by rw [hc]; norm_num)
    (by rw [hc]; norm_num) prosecutorPrior_isInterior.1 {true} (by norm_num) ?_
  rw [eventProb_guilty]
  norm_num [prosecutorPrior]

/-- Sanity for the ceiling: with prior `0.3` and threshold `1/2`, the best corruptor makes a
Bayesian worker cheat with probability exactly `0.6`. -/
theorem prosecutorPrior_ceiling :
    corruptorCheatProb prosecutorPrior {true} (1 / 2) (ceilingSignal prosecutorPrior {true} (1 / 2))
      = 3 / 5 := by
  rw [bayesianWorker_ceiling_attained prosecutorPrior_isInterior.1 {true} (by norm_num)
    (by norm_num), eventProb_guilty]
  norm_num [prosecutorPrior]

end LeanInterp.Bridges.PersuasionSwarmCollusion
