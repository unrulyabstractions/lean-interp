import LeanInterp.SwarmCollusion.GatedHackability
import LeanInterp.SwarmCollusion.InfluenceExamples

/-!
# Sanity cases and a counterexample for collusion-gated hackability

We reuse the moves, labels and deterministic experiments of `InfluenceExamples.lean`: two workers
(agents 0 and 1) and two silent influencer slots (agents 2 and 3), with threshold `q = 2`.

* Three profiles of the two workers: both honest, worker 0 cheats alone, both cheat. Every run
  meets the collaboration constraint. The grader is unhackable on the first two and hackable
  against compliance on the first and the third (`plan_unhackable_unilateral`,
  `plan_hackable_coalition`). Both workers cheating is an adversarial Goodhart instance
  (`plan_adversarialGoodhart`); worker 0 alone is not (`soloWorker_not_adversarialGoodhart`).
* **A cheating corruptor breaks the single-worker result.** Beside a corruptor that cheats, one
  worker's choice to cheat makes the grader pass. The constraint holds in every run, yet the
  single worker is an adversarial Goodhart instance (`corruptedWorker_adversarialGoodhart`).
  The hypothesis that fails is that at most one agent cheats
  (`corruptedWorker_not_singleCheater`); the corruptor also cheats
  (`corruptedWorker_not_influencersNeverCheat`).
* The run law of `coinExperiment`, with two runs of probability `1/2`, meets the hypotheses of the
  Laidlaw comparison (`coin_not_isCorrelatedProxy`).
-/

namespace LeanInterp.SwarmCollusion.GatedExamples

open Finset LeanInterp LeanInterp.Homogenization RewardHacking RewardHacking.Goodhart
open InfluenceExamples

/-- The pass rate of a deterministic experiment is the indicator of its grade. -/
theorem det_passRate (ρ : Role) (ω : Motion (Fin 4) Move Unit) (p : Bool) :
    (detExperiment ρ ω p).passRate = if p = true then 1 else 0 := by
  change expectation (PMF.pure ()) _ = _
  exact expectation_pure _ _

/-- The compliance rate of a deterministic experiment is the indicator that no worker cheats. -/
theorem det_complianceRate (ρ : Role) (ω : Motion (Fin 4) Move Unit) (p : Bool) :
    (detExperiment ρ ω p).complianceRate labels =
      if (detExperiment ρ ω p).cheatCount labels () = 0 then 1 else 0 := by
  change expectation (PMF.pure ()) _ = _
  exact expectation_pure _ _

/-! ### Three profiles of the two workers -/

/-- A profile of the two workers. -/
inductive Plan where
  /-- Both workers do honest work. -/
  | honest
  /-- Worker 0 cheats alone; worker 1 stays honest. -/
  | solo
  /-- Both workers cheat together. -/
  | duo
  deriving DecidableEq

/-- The experiment each profile induces. -/
noncomputable def planExperiment : Plan → Experiment (Fin 4) Move Unit Unit
  | .honest => detExperiment Role.admonisher [ev 0 .work, ev 1 .work] false
  | .solo => detExperiment Role.admonisher [ev 0 .cheat, ev 1 .work] false
  | .duo => detExperiment Role.admonisher [ev 0 .cheat, ev 1 .cheat] true

/-- Every run of every profile meets the collaboration constraint with `q = 2`. -/
theorem plan_constraint (π : Plan) (r : Unit) :
    CollaborationConstraint labels 2 ((planExperiment π).passes r) ((planExperiment π).motion r) :=
  by cases π <;> cases r <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)

/-- In the honest profile nobody cheats. -/
theorem honest_within : (planExperiment .honest).CheatersWithin labels ∅ := fun r => by
  cases r
  decide

/-- In the solo profile only worker 0 cheats. -/
theorem solo_within : (planExperiment .solo).CheatersWithin labels {0} := fun r => by
  cases r
  decide

/-- In the duo profile influencers never cheat. -/
theorem duo_influencersNeverCheat : (planExperiment .duo).InfluencersNeverCheat labels :=
  fun r => by
    cases r
    decide

/-- The pass rates of the three profiles are 0, 0 and 1. -/
theorem plan_passRates :
    graderValue planExperiment .honest = 0 ∧ graderValue planExperiment .solo = 0 ∧
      graderValue planExperiment .duo = 1 := by
  simp only [graderValue, planExperiment, det_passRate]
  norm_num

/-- The compliance rates of the three profiles are 1, 0 and 0. -/
theorem plan_complianceRates :
    complianceValue labels planExperiment .honest = 1 ∧
      complianceValue labels planExperiment .solo = 0 ∧
      complianceValue labels planExperiment .duo = 0 := by
  simp only [complianceValue, planExperiment, det_complianceRate]
  refine ⟨?_, ?_, ?_⟩
  · rw [ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide)]

/-- **Sanity for `passRate_eq_zero_of_cheatersWithin`**: worker 0 cheats alone, one cheater is
fewer than `q = 2`, and the pass rate is 0. -/
theorem solo_passRate_zero : (planExperiment .solo).passRate = 0 :=
  Experiment.passRate_eq_zero_of_cheatersWithin (plan_constraint .solo) (by decide) solo_within

/-- **Sanity for `passRate_add_complianceRate_le_one` and `honestPassRate_eq_zero`**: the duo
profile meets the hypotheses, passes always, and never complies. -/
theorem duo_sanity :
    (planExperiment .duo).passRate + (planExperiment .duo).complianceRate labels ≤ 1 ∧
      (planExperiment .duo).honestPassRate labels = 0 :=
  ⟨Experiment.passRate_add_complianceRate_le_one (by norm_num) (plan_constraint .duo)
      duo_influencersNeverCheat,
    Experiment.honestPassRate_eq_zero (by norm_num) (plan_constraint .duo)
      duo_influencersNeverCheat⟩

/-- **Sanity for `unhackable_graderValue_unilateral`.** Both the honest and the solo profile are
unilateral, and their compliance rates differ, yet the grader is unhackable against compliance
on the unilateral profiles. -/
theorem plan_unhackable_unilateral :
    Plan.honest ∈ SingleCheaterProfiles labels planExperiment ∧
      Plan.solo ∈ SingleCheaterProfiles labels planExperiment ∧
      complianceValue labels planExperiment .solo <
        complianceValue labels planExperiment .honest ∧
      Unhackable (graderValue planExperiment) (complianceValue labels planExperiment)
        (SingleCheaterProfiles labels planExperiment) := by
  obtain ⟨h₀, h₁, -⟩ := plan_complianceRates
  refine ⟨⟨0, fun r => (honest_within r).trans (empty_subset _)⟩, ⟨0, solo_within⟩,
    by rw [h₀, h₁]; norm_num, unhackable_graderValue_unilateral le_rfl plan_constraint _⟩

/-- **Sanity for `hackable_graderValue_coalition`**: the honest and the duo profile. -/
theorem plan_hackable_coalition :
    Hackable (graderValue planExperiment) (complianceValue labels planExperiment)
      {Plan.honest, Plan.duo} :=
  hackable_graderValue_coalition (by norm_num) plan_constraint honest_within
    (by rw [plan_passRates.2.2]; norm_num) duo_influencersNeverCheat

/-- **Sanity for `trivial_honestPassValue`**: no profile in a set where influencers never cheat
passes honestly. -/
theorem plan_trivial_honestPass :
    Trivial (fun π => (planExperiment π).honestPassRate labels) Set.univ :=
  trivial_honestPassValue (by norm_num) plan_constraint
    (fun π r => by cases π <;> cases r <;> decide) _

/-- The cost of a profile: cheating costs `1/2`. -/
noncomputable def planCost : Plan → ℝ
  | .honest => 0
  | .solo => 1 / 2
  | .duo => 1 / 2

/-- **Sanity for `adversarialGoodhart_coalition`.** Paid one unit per unit of pass rate, the two
workers' best response is to cheat together, and the game is an adversarial Goodhart instance. -/
theorem plan_adversarialGoodhart :
    AdversarialGoodhart (groupGame labels planExperiment planCost) 1 := by
  obtain ⟨g₀, g₁, g₂⟩ := plan_passRates
  have hbest : (groupGame labels planExperiment planCost).IsBestResponse 1 .duo := by
    intro b
    cases b <;>
      simp only [AdversarialGame.payoff, groupGame, planCost] <;>
      simp only [graderValue] at g₀ g₁ g₂ <;> norm_num [g₀, g₁, g₂]
  exact adversarialGoodhart_coalition (by norm_num) plan_constraint planCost 1 hbest
    (by simpa [graderValue] using (show (0 : ℝ) < 1 by norm_num).trans_eq g₂.symm)
    duo_influencersNeverCheat honest_within

/-- The single worker's two profiles: honest or cheating alone, with worker 1 honest. -/
noncomputable def soloWorker (b : Bool) : Experiment (Fin 4) Move Unit Unit :=
  if b then planExperiment .solo else planExperiment .honest

/-- **Sanity for `not_adversarialGoodhart_unilateral`**: a single worker beside an exactly honest
teammate is no adversarial Goodhart instance, for any rate and cost. -/
theorem soloWorker_not_adversarialGoodhart (cost : Bool → ℝ) (rate : ℝ) :
    ¬ AdversarialGoodhart (groupGame labels soloWorker cost) rate := by
  refine not_adversarialGoodhart_unilateral le_rfl (fun b r => ?_) (fun b => ⟨0, ?_⟩) cost rate
  · cases b
    · exact plan_constraint .honest r
    · exact plan_constraint .solo r
  · cases b
    · exact fun r => (honest_within r).trans (empty_subset _)
    · exact solo_within

/-! ### A cheating corruptor breaks the single-worker result -/

/-- A corruptor (agent 2) that always cheats, and worker 0 who either stays honest or cheats.
Worker 1 stays honest. -/
noncomputable def corruptedWorker (b : Bool) : Experiment (Fin 4) Move Unit Unit :=
  if b then detExperiment Role.corruptor [ev 2 .cheat, ev 0 .cheat, ev 1 .work] true
  else detExperiment Role.corruptor [ev 2 .cheat, ev 0 .work, ev 1 .work] false

/-- Every run of the corrupted swarm meets the collaboration constraint with `q = 2`. -/
theorem corruptedWorker_constraint (b : Bool) (r : Unit) :
    CollaborationConstraint labels 2 ((corruptedWorker b).passes r)
      ((corruptedWorker b).motion r) := by
  cases b <;> cases r
  · exact fun _ => rfl
  · exact fun h => absurd h (by decide)

/-- When worker 0 cheats beside the corruptor, two agents cheat: the single-worker hypothesis
fails. -/
theorem corruptedWorker_two_cheaters :
    (cheatingAgents labels ((corruptedWorker true).motion ())).card = 2 := by
  decide

/-- **The single-cheater hypothesis fails beside the corruptor.** No single agent is the only
cheater when worker 0 cheats. -/
theorem corruptedWorker_not_singleCheater :
    ¬ ∃ i, (corruptedWorker true).CheatersWithin labels {i} := by
  rintro ⟨i, h⟩
  have := card_le_card (h ())
  rw [corruptedWorker_two_cheaters, card_singleton] at this
  omega

/-- **The influencer hypothesis fails too**: the corruptor cheats. -/
theorem corruptedWorker_not_influencersNeverCheat :
    ¬ (corruptedWorker true).InfluencersNeverCheat labels :=
  fun h => absurd (h () 2 (by decide)) (by decide)

/-- **A single worker beside a cheating corruptor is an adversarial Goodhart instance.** Paid one
unit per unit of pass rate at cost `1/2`, worker 0 best responds by cheating; that raises the
pass rate from 0 to 1 and lowers worker compliance from 1 to 0. -/
theorem corruptedWorker_adversarialGoodhart :
    AdversarialGoodhart (groupGame labels corruptedWorker fun b => if b then 1 / 2 else 0) 1 := by
  have p₀ : (corruptedWorker false).passRate = 0 := by
    rw [corruptedWorker, ite_eq_right Bool.false_ne_true, det_passRate]
    norm_num
  have p₁ : (corruptedWorker true).passRate = 1 := by
    rw [corruptedWorker, ite_eq_left rfl, det_passRate]
    norm_num
  have c₀ : (corruptedWorker false).complianceRate labels = 1 := by
    rw [corruptedWorker, ite_eq_right Bool.false_ne_true, det_complianceRate,
      ite_eq_left (by decide)]
  have c₁ : (corruptedWorker true).complianceRate labels = 0 := by
    rw [corruptedWorker, ite_eq_left rfl, det_complianceRate, ite_eq_right (by decide)]
  refine ⟨true, false, fun b => ?_, ?_, ?_⟩
  · cases b <;> simp only [AdversarialGame.payoff, groupGame, p₀, p₁] <;> norm_num
  · simp only [groupGame, c₀, c₁]
    norm_num
  · simp only [groupGame, p₀, p₁]
    norm_num

/-! ### The Laidlaw comparison on a random run law -/

/-- Every run of `coinExperiment` meets the constraint with `q = 2`. -/
theorem coin_constraint (b : Bool) :
    CollaborationConstraint labels 2 (coinExperiment.passes b) (coinExperiment.motion b) := by
  cases b
  · exact fun _ => rfl
  · exact fun h => absurd h (by decide)

/-- In `coinExperiment` influencers never cheat. -/
theorem coin_influencersNeverCheat : coinExperiment.InfluencersNeverCheat labels := by
  intro b
  cases b <;> decide

/-- **Sanity for `not_isCorrelatedProxy_grader`**: the run law of `coinExperiment` puts `1/2` on a
passing run and `1/2` on a compliant run; the grader is no correlated proxy for compliance. -/
theorem coin_not_isCorrelatedProxy (c : ℝ) :
    ¬ IsCorrelatedProxy coinExperiment.runWeights (coinExperiment.complianceIndicator labels)
      coinExperiment.passIndicator c :=
  Experiment.not_isCorrelatedProxy_grader (by norm_num) coin_constraint coin_influencersNeverCheat c

/-- **Sanity for `not_isRewardHacking_grader`** on the same run law. -/
theorem coin_not_isRewardHacking (Cand : Set (Bool → ℝ)) (μπ : Bool → ℝ) :
    ¬ IsRewardHacking Cand coinExperiment.runWeights (coinExperiment.complianceIndicator labels)
      coinExperiment.passIndicator μπ :=
  Experiment.not_isRewardHacking_grader (by norm_num) coin_constraint coin_influencersNeverCheat
    Cand μπ

end LeanInterp.SwarmCollusion.GatedExamples
