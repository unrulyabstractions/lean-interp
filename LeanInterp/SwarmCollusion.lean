import LeanInterp.SwarmCollusion.Model
import LeanInterp.SwarmCollusion.Run
import LeanInterp.SwarmCollusion.Classifiers
import LeanInterp.SwarmCollusion.Hack
import LeanInterp.SwarmCollusion.Measures
import LeanInterp.SwarmCollusion.Bridge
import LeanInterp.SwarmCollusion.Examples
import LeanInterp.SwarmCollusion.ExampleRun
import LeanInterp.SwarmCollusion.Tilt
import LeanInterp.SwarmCollusion.InfluenceEffect
import LeanInterp.SwarmCollusion.InfluenceExamples
import LeanInterp.SwarmCollusion.GatedHackability
import LeanInterp.SwarmCollusion.GatedHackabilityExamples
import LeanInterp.SwarmCollusion.Amplification
import LeanInterp.SwarmCollusion.Cascade
import LeanInterp.SwarmCollusion.Zealots
import LeanInterp.SwarmCollusion.ZealotLottery
import LeanInterp.SwarmCollusion.Jigsaw
import LeanInterp.SwarmCollusion.HackMartingale
import LeanInterp.SwarmCollusion.HackMartingaleRun
import LeanInterp.SwarmCollusion.InfluenceBudget
import LeanInterp.SwarmCollusion.InfluenceBudgetExamples
import LeanInterp.SwarmCollusion.MeanField
import LeanInterp.SwarmCollusion.MeanFieldTipping
import LeanInterp.SwarmCollusion.MeanFieldExplanations
import LeanInterp.SwarmCollusion.MeanFieldExamples
import LeanInterp.SwarmCollusion.Norms
import LeanInterp.SwarmCollusion.NormsExamples
import LeanInterp.SwarmCollusion.EvalAwareness
import LeanInterp.SwarmCollusion.CoordinationGame
import LeanInterp.SwarmCollusion.CoordinationGameSelection
import LeanInterp.SwarmCollusion.CoordinationGameQRE
import LeanInterp.SwarmCollusion.CoordinationGameExamples
import LeanInterp.SwarmCollusion.CoordinationGameNoBistable
import LeanInterp.SwarmCollusion.BoardDynamics
import LeanInterp.SwarmCollusion.BoardOffset
import LeanInterp.SwarmCollusion.BoardDilution
import LeanInterp.SwarmCollusion.Attrition
import LeanInterp.SwarmCollusion.R3Confound
import LeanInterp.SwarmCollusion.SaturatingInfluence
import LeanInterp.SwarmCollusion.CurieWeiss
import LeanInterp.SwarmCollusion.CurieWeissSparse
import LeanInterp.SwarmCollusion.CoordinationGameStationary
import LeanInterp.SwarmCollusion.AttritionPrivate
import LeanInterp.SwarmCollusion.AttritionPrivateBound
import LeanInterp.SwarmCollusion.AttritionPerfectBayes
import LeanInterp.SwarmCollusion.AttritionPerfectBayesRules
import LeanInterp.SwarmCollusion.AttritionPerfectBayesTwoType
import LeanInterp.SwarmCollusion.HackingHomogenization
import LeanInterp.SwarmCollusion.HackingAvoid
import LeanInterp.SwarmCollusion.Appropriateness
import LeanInterp.SwarmCollusion.AppropriatenessReadings
import LeanInterp.SwarmCollusion.Feasibility
import LeanInterp.SwarmCollusion.CoreJump
import LeanInterp.SwarmCollusion.DispositionTakeover

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Swarm collusion: the formal model of the swarm collusion draft (Section 3, Appendix B)

This root file imports the formalization of a swarm of language-model agents that may collude to
pass a grader with a forbidden solution, from the draft paper *Colluding Under Peer Pressure*.
See `LeanInterp/SwarmCollusion/STATUS.md`.

* `Model`, `Run`: agents, roles, histories, policies, the step function, runs and their law.
* `Classifiers`: `Cheated`, `Coordination`, `Collaboration`, `Collusion` and their chain.
* `Hack`: `Hacked`, the collaboration constraint, and the exact condition for the draft's claim.
* `Measures`: hack rate, cheat share, the three shares, the influence effect, and their bounds.
* `Bridge`: the measures as default behaviors in the Homogenization frame.
* `Examples`, `ExampleRun`: sanity checks and counterexamples.
* `Tilt`: a worker's cheat decision under a log-odds tilt, and when influencers offset.
* `InfluenceEffect`, `InfluenceExamples`: the range, rescaling, mixed-role interaction and
  identification of the influence effect, and counterexamples to its sign and monotonicity.
* `GatedHackability`, `GatedHackabilityExamples`: the environment against Skalse, Laidlaw and
  Manheim-Garrabrant.
* `Amplification`, `Cascade`: threshold amplification and monotone threshold cascades.
* `Zealots`, `ZealotLottery`: stubborn agents dilute, and the lottery fails with one.
* `Jigsaw`: who can read what derives the collaboration constraint.
* `HackMartingale`, `HackMartingaleRun`: the hack probability along a run is a martingale.
  Stopped at the first cheating round, its mean on the cheating event is the hack rate, and its
  mean given cheating is the conversion rate. Few rounds move it far.
* `InfluenceBudget`, `InfluenceBudgetExamples`: one influencer moves the hack rate by at most
  `√(K_I / 2)`, where `K_I` is the expected KL divergence of its own turns (target L12).
* `MeanField`, `MeanFieldTipping`, `MeanFieldExplanations`, `MeanFieldExamples`: a mean-field
  (logit) model of peer pressure. The exact uniqueness window, one-way tipping, hysteresis,
  dilution of a fixed dose, and which of the draft's findings each model reproduces.
* `Norms`, `NormsExamples`: a norm as a set of admissible readings. Only what every reading
  prohibits is blocked for a motivated agent; condemnation removes readings; a partial reading
  leaves part of an exploit free (Sections 5.1.2, 5.3.1).
* `EvalAwareness`: suspicion of a test deters cheating only through an expected penalty;
  symmetric ambiguity about the test removes deterrence; priors split a population at equal
  suspicion (Section 5.3.2).
* `CoordinationGame`, `CoordinationGameSelection`, `CoordinationGameQRE`,
  `CoordinationGameExamples`: the threshold coordination game. Best responses (item L10),
  equilibria, committed corruptors, potential and logit selection, and the logit response as
  the mean-field map.
* `CoordinationGameNoBistable`: both large-swarm limits of the game have one fixed point, so
  the game never reaches the tipping regime of the mean field.
* `BoardDynamics`, `BoardOffset`, `BoardDilution`: Friedkin-Johnsen opinion dynamics on the
  shared board, when a corruptor and an admonisher offset, and how read caps dilute influencers.
* `Attrition`: withdrawal wars as a war of attrition over tool-call budgets.
* Follow-ups from fitting the models to the draft's runs. `R3Confound`: under a common tilt,
  Kendall's `τ` and Spearman's `ρ` between the told-to-cheat rate and the corruptor effect are
  `+1` below the peak.
  `SaturatingInfluence`: influence in presence rather than counts, and its offset condition.
  `CurieWeiss`: binomial bounds on the hack rate under weak peer coupling.
  `CurieWeissSparse`: in the sparse regime the coupling washes out and the hack rate has the
  Poisson limit of the independent benchmark.
  `CoordinationGameStationary`: the Gibbs law is the unique stationary law of logit revision.
  `AttritionPrivate`, `AttritionPrivateBound`: withdrawal wars with private values, monotone
  concession, a two-move equilibrium war, and the bound that no equilibrium war is longer.
  `AttritionPerfectBayes`, `AttritionPerfectBayesRules`, `AttritionPerfectBayesTwoType`: the
  war with decisions at every turn; the two-move bound for perfect Bayesian equilibria, and the
  credibility condition under which the two-type war is one.
* Appropriateness and reward hacking. `Appropriateness`, `AppropriatenessReadings`: an actor as
  framed completion (Leibo et al.), strict and graded reach, and explicitness as admissible
  readings, where pressure finds a loophole or is inert. `HackingHomogenization`,
  `HackingAvoid`: grader pressure as a tilt that keeps the exploit share of passing, collapses
  diversity onto a single maximizer, and needs an avoid weight above the reach gap.
  `Feasibility`: search or exploit under unknown feasibility, a threshold rule.
  `CoreJump`: the hack core jumps by the surprise of the look; the cheating ladder factors.
  `DispositionTakeover`: with feasibility hidden, the hack-capable disposition takes over.
-/
