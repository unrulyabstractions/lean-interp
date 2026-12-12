import LeanInterp.Persuasion.Signal
import LeanInterp.Persuasion.Splitting
import LeanInterp.Persuasion.Game
import LeanInterp.Persuasion.ConcaveClosure
import LeanInterp.Persuasion.Disclosure
import LeanInterp.Persuasion.Threshold
import LeanInterp.Persuasion.Prosecutor
import LeanInterp.Persuasion.Competition
import LeanInterp.Persuasion.Examples

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Bayesian persuasion

A formalization of Sections I to III of Kamenica and Gentzkow, *Bayesian Persuasion*, American
Economic Review 101 (2011), for finite state and signal spaces. See `Persuasion/STATUS.md` for a
prose summary and the map from the paper to the Lean names.

* `Signal`: signals, posteriors, distributions of posteriors, Bayes plausibility.
* `Splitting`: every Bayes-plausible distribution of posteriors is induced by a signal.
* `Game`: Receiver, Sender, equilibrium actions, `v̂`, the value of a signal, Proposition 1 and
  Corollary 1.
* `ConcaveClosure`: the concave closure `V` and Corollary 2.
* `Disclosure`: full and no disclosure, Remark 1 (concave case), the convex case of Section III.
* `Threshold`: a receiver who acts when her posterior of an event reaches `θ`; the ceiling
  `min(1, μ₀(E)/θ)` and a signal that attains it.
* `Prosecutor`: the motivating example, value `0.6`.
* `Competition`: the condition that no sender gains from more information, for zero-sum senders.
* `Examples`: sanity cases for the hypotheses; zero-sum games have a concave `v̂`, aligned games a
  convex one.
-/
