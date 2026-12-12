# Status: Kamenica and Gentzkow, *Bayesian Persuasion* (AER 2011), Sections I to III

This folder formalizes the model and the main results of Sections I to III of Kamenica and
Gentzkow (2011) for finite state and signal spaces. Section, proposition and equation numbers are
the paper's. The root module `LeanInterp/Persuasion.lean` is imported from `LeanInterp.lean`, so the
default `lake build` covers it. All names live in `LeanInterp.Persuasion`.

Every file builds with no `sorry`, no new axiom and no `native_decide`.

## Summary

Sender chooses a signal: for each state, a distribution over a finite set of realizations.
Receiver sees the realization, updates by Bayes's rule and takes an action. A signal induces a
distribution of posteriors. Its mean is the prior (Bayes plausibility), and for an interior prior
every Bayes-plausible distribution with finite support is induced by some signal. So Sender's
problem is to choose a Bayes-plausible distribution of posteriors (Proposition 1), and the value
of an optimal signal is the concave closure `V` of Sender's payoff `v̂` at the prior (Corollary 2).

For a receiver who acts when her posterior of an event `E` reaches `θ`, `V(μ₀) = min(1, μ₀(E)/θ)`,
attained by an explicit binary signal. The prosecutor example is the case `μ₀(E) = 0.3`,
`θ = 1/2`: the judge convicts with probability exactly `0.6`.

## How to read this formalization

1. `Signal.lean`: beliefs, signals, Bayes's rule, distributions of posteriors, Bayes plausibility.
2. `Splitting.lean`: the converse, every Bayes-plausible `τ` is induced by a signal.
3. `Game.lean`: payoffs, Sender-preferred equilibrium actions, `v̂`, the value of a signal,
   straightforward signals, Proposition 1 and Corollary 1.
4. `ConcaveClosure.lean`: the concave closure and Corollary 2.
5. `Disclosure.lean`: full and no disclosure; the concave and convex cases.
6. `Threshold.lean`: threshold receivers, the ceiling `min(1, μ₀(E)/θ)` and a signal attaining it.
7. `Prosecutor.lean`: the motivating example.
8. `Competition.lean`: two senders with opposed payoffs (a condition only, see below).
9. `Examples.lean`: sanity cases for the hypotheses.

## Items

| Item | Paper | Status | Lean names |
|---|---|---|---|
| Beliefs, interior prior, signal, Bayes's rule | I.A | Formalized | `IsBelief`, `IsInterior`, `beliefs`, `convex_beliefs`, `Signal`, `signalProb`, `posterior`, `signalProb_mul_posterior`, `posterior_isBelief` |
| Distribution of posteriors `τ`, its mean and expectations | I.A | Formalized | `PosteriorDist`, `mean`, `expect`, `mean_eq_sum`, `mean_apply`, `expect_eq_sum`, `ofFamily`, `IsDistOfPosteriors`, `isDistOfPosteriors_ofFamily` |
| `τ` induced by a signal, `τ(μ) = ∑_{s : μ_s = μ} Pr(s)` | I.A | Formalized | `induced`, `induced_apply`, `expect_induced`, `mean_induced` |
| Bayes plausibility | I.A | Formalized | `BayesPlausible` |
| A signal induces a Bayes-plausible `τ` | I.A, I.B | Proved | `bayesPlausible_induced` |
| Every Bayes-plausible `τ` is induced by a signal (`π(s \| ω) = μ_s(ω) τ(μ_s)/μ₀(ω)`) | I.B, footnote 4 | Proved for an interior prior, as the paper assumes | `splittingSignal`, `induced_splittingSignal`, `exists_signal_induces`, `bayesPlausible_iff_exists_signal` |
| Receiver, Sender, Sender-preferred equilibrium action `â(μ)`, `v̂(μ)` | I.A, I.B | Formalized for finite `A` | `Game`, `expectedPayoff`, `Game.IsReceiverOptimal`, `Game.IsEquilibriumAction`, `Game.exists_isEquilibriumAction`, `Game.chosenAction`, `Game.senderValue`, `Game.senderValue_eq_of_isEquilibriumAction` |
| Value of a signal; it equals `E_τ v̂` | I.A, I.B | Proved | `Game.signalValue`, `Game.signalValue_eq_expect` |
| Straightforward signals; straightening keeps the value | I.B | Proved | `Game.IsStraightforward`, `Game.straighten`, `Game.isStraightforward_straighten`, `Game.signalValue_straighten`, `Game.isEquilibriumAction_sum`, `Game.isReceiverOptimal_of_sum` |
| **Proposition 1**: (i) a signal with value `v*` ⇔ (ii) a straightforward one ⇔ (iii) a Bayes-plausible `τ` with `E_τ v̂ = v*` | I.B | Proved for an interior prior and finite `A` | `Game.proposition_one`, `Game.exists_bayesPlausible_of_signal`, `Game.exists_signal_of_bayesPlausible` |
| **Corollary 1**: benefit iff some Bayes-plausible `τ` has `E_τ v̂ > v̂(μ₀)`; values of signals = `{E_τ v̂}` | I.B | Proved, interior prior | `Game.BenefitsFromPersuasion`, `Game.corollary_one`, `Game.signalValues_eq_bayesPlausible_expects`, `Game.signalValue_uninformative` |
| Concave closure `V(μ) = sup {z \| (μ, z) ∈ co(v̂)}` | I.B | Formalized (the paper's definition, convex hull of the graph) | `concaveClosure`, `mem_convexHull_graphOn_iff`, `concaveClosure_eq_sSup`, `concaveClosure_congr` |
| `V` is concave and the smallest concave majorant of `v̂` | I.B | Proved, for `f` bounded above on beliefs | `concaveOn_concaveClosure`, `le_concaveClosure`, `concaveClosure_le` |
| **Corollary 2**: the value of an optimal signal is `V(μ₀)`; benefit iff `V(μ₀) > v̂(μ₀)` | I.B | Proved, interior prior. "Value of an optimal signal" is read as the least upper bound of signal values | `Game.isLUB_signalValues`, `Game.signalValue_le_concaveClosure`, `Game.benefits_iff_lt_concaveClosure` |
| An optimal signal exists | after Corollary 1 | **Open** in general (the paper uses upper semicontinuity of `v̂`); proved for threshold receivers | `Game.OptimalSignalExists`, `thresholdGame_optimalSignalExists` |
| Remark 1, first part: concave `v̂` gives no benefit; no disclosure optimal | II, III | Proved, for every prior belief | `Game.signalValue_le_of_concaveOn`, `Game.not_benefits_of_concaveOn` |
| Remark 1, second part: convex, not concave `v̂` gives a benefit at every prior | II | Not formalized | |
| Convex `v̂`: full disclosure optimal | III | Proved | `pointBelief`, `fullDisclosure`, `expect_induced_fullDisclosure`, `Game.signalValue_le_fullDisclosure` |
| Propositions 2 to 5, Proposition 3's expected-state reduction | II, III | Not formalized | |
| Threshold receiver: ceiling `min(1, μ₀(E)/θ)` under every Bayes-plausible `τ` | ours | Proved for `θ > 0` | `eventProb`, `thresholdValue`, `expect_eventProb`, `expect_thresholdValue_le`, `expect_thresholdValue_le_min` |
| The ceiling is attained by a binary signal | ours, shape of Eq. (1) | Proved for `0 < θ ≤ 1` | `ceilingRate`, `ceilingSignal`, `expect_induced_ceilingSignal` |
| `V(μ) = min(1, μ(E)/θ)` for the threshold payoff | ours, Fig. 2C | Proved for `0 < θ ≤ 1` | `concaveClosure_thresholdValue` |
| Threshold game: `v̂` is the threshold payoff; ceiling for every signal; optimal signal | ours | Proved | `thresholdGame`, `thresholdGame_isEquilibriumAction`, `thresholdGame_senderValue`, `thresholdGame_signalValue`, `thresholdGame_signalValue_le`, `thresholdGame_signalValue_ceilingSignal`, `thresholdGame_optimalSignalExists` |
| **Prosecutor example**: `v̂` is the step at `1/2` | Intro, I.B, Fig. 2A | Proved | `prosecutorGame`, `prosecutorPrior`, `prosecutorPrior_isInterior`, `prosecutorGame_senderValue` |
| Signal (1): `Pr(g) = 0.6`, posteriors `1/2` and `0`, conviction probability `0.6` | Eq. (1), Fig. 2B | Proved exactly | `investigation`, `investigation_signalProb_g`, `investigation_signalProb_i`, `investigation_posterior_g`, `investigation_posterior_i`, `investigation_value` |
| `V(μ) = min(1, 2μ)`, `V(0.3) = 0.6`; no signal beats `0.6`; signal (1) optimal | Fig. 2C, Cor. 2 | Proved | `prosecutor_concaveClosure`, `prosecutor_concaveClosure_prior`, `prosecutor_value_le`, `investigation_optimal` |
| No information: acquit (`0`); full information: `0.3`; the prosecutor benefits | Intro | Proved | `prosecutor_noInformation_value`, `prosecutor_fullDisclosure_value`, `prosecutor_benefits` |
| No gain from more information; zero-sum senders; point masses | ours, after Gentzkow and Kamenica (2017) | Proved | `NoGainFromMoreInformation`, `noGain_iff_concaveClosure_le`, `expect_neg`, `noGain_both_iff`, `noGain_pointBelief` |
| Prosecutor against defense: neither side gains exactly at certain beliefs | ours | Proved | `prosecutorDefense_noGain_iff` |
| Zero-sum games have a concave `v̂`; aligned games a convex one | ours | Proved | `expectedPayoff_mix`, `Game.concaveOn_senderValue_of_zeroSum`, `Game.convexOn_senderValue_of_aligned` |
| Sanity cases: the prosecutor meets every standing hypothesis; a non-constant concave `v̂`; a convex `v̂` where full disclosure gives `1` | all | Examples | `prosecutor_hypotheses`, `matchingZeroSum`, `matchingZeroSum_concaveOn`, `matchingZeroSum_senderValue`, `matchingAligned`, `matchingAligned_convexOn`, `matchingAligned_fullDisclosure_value` |

## Deviations from the paper

* **Finite actions.** The paper lets `A` be compact. We take `A` finite and drop the paper's
  assumptions that `A` has two actions and each is optimal at some belief; no result here needs
  them.
* **Straightforward signals.** The paper asks that Receiver's equilibrium action equal the
  realization. Footnote 2 lets `â(μ)` be any Sender-preferred optimal action. We ask that each
  realized recommendation be such an action at its posterior. Every equilibrium action gives the
  same `v̂(μ)`, so the value does not depend on this choice.
* **Interior prior.** The converse of Bayes plausibility, Proposition 1 and Corollaries 1 and 2
  assume `μ₀ ∈ int Δ(Ω)`, as the paper does. Bayes plausibility of induced posteriors, the
  bound `signalValue ≤ V(μ₀)`, the threshold results and the concave case hold for every prior
  belief.
* **Optimal signal.** Corollary 2 is stated as "`V(μ₀)` is the least upper bound of signal
  values". Attainment is open in general and proved for threshold receivers.

## Competing senders

Gentzkow and Kamenica (2017) characterize equilibria with several senders and rich signal spaces.
We did not read that paper for this formalization and do not formalize its game or theorem. We
formalize only the finite condition that no sender gains from more information at a belief, and
show that for zero-sum senders it holds exactly when no Bayes-plausible split changes `E_τ v̂`.
In the prosecutor-defense example it holds exactly at the two certain beliefs.

## Shared code and bridges

* `Bridges/PersuasionBehaviorDynamics.lean`: Receiver's posterior of an event is a martingale on a
  two-time prefix filtration of `BehaviorDynamics`; Bayes plausibility is its martingale step; the
  threshold ceiling follows from `maximal_inequality`, equals the bound of `ever_reaches_le` when
  `μ₀(E) ≤ θ`, and the ceiling signal attains it.
* `Bridges/PersuasionSwarmCollusion.lean`: a corruptor as a Bayesian persuader of a worker; the
  Bayesian ceiling, and the tilt model of `SwarmCollusion/Tilt.lean` exceeding it.
* `Bridges/PersuasionSwarmSources.lean`: cheap talk against verifiable disclosure for a worker
  who asks an admonisher for the source of its rule. A state-independent message leaves the
  posterior at the prior; a verifiable source moves it to one.
