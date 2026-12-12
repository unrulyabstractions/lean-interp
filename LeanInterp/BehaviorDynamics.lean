import LeanInterp.BehaviorDynamics.Filtration
import LeanInterp.BehaviorDynamics.Martingale
import LeanInterp.BehaviorDynamics.Maximal
import LeanInterp.BehaviorDynamics.Examples
import LeanInterp.BehaviorDynamics.Pinsker
import LeanInterp.BehaviorDynamics.Inertia
import LeanInterp.BehaviorDynamics.Xeno
import LeanInterp.BehaviorDynamics.XenoTies
import LeanInterp.BehaviorDynamics.Abstraction
import LeanInterp.BehaviorDynamics.Retraining
import LeanInterp.BehaviorDynamics.RetrainingFixation
import LeanInterp.BehaviorDynamics.ForkLocalization
import LeanInterp.BehaviorDynamics.ForkDetector
import LeanInterp.BehaviorDynamics.ForkToyTree
import LeanInterp.BehaviorDynamics.Refit
import LeanInterp.BehaviorDynamics.RefitMixing
import LeanInterp.BehaviorDynamics.RefitAbsorption
import LeanInterp.BehaviorDynamics.RefitDrift
import LeanInterp.BehaviorDynamics.XenoCollapse
import LeanInterp.BehaviorDynamics.XenoCollapseSharp
import LeanInterp.BehaviorDynamics.RefitSupport
import LeanInterp.BehaviorDynamics.XenoTwoNames
import LeanInterp.BehaviorDynamics.XenoTwoNamesStrict
import LeanInterp.BehaviorDynamics.Supermartingale
import LeanInterp.BehaviorDynamics.SupermartingaleDiversity
import LeanInterp.BehaviorDynamics.SupermartingaleExample
import LeanInterp.BehaviorDynamics.StoppingTime
import LeanInterp.BehaviorDynamics.OptionalStopping
import LeanInterp.BehaviorDynamics.OptionalStoppingExample
import LeanInterp.BehaviorDynamics.ForkingSupport

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Behavior dynamics

The first formal layer of one program: a **behavior** `b : Y → [0,1]` scores how much a finished
text shows a trait, and generation is a dynamical system on prefixes. See `STATUS.md` in this
folder for the list of results and their status.

* `Filtration`: prefixes, `Known`, and conditional expectation `condExp` on a finite text tree.
* `Martingale`: the default behavior along generation is a martingale (Theorem 1). Forking mass
  is fixed by the base rate.
* `Maximal`, `Examples`: the spontaneous-misalignment bound (Theorem 2).
* `Pinsker`, `Inertia`: a KL budget bounds behavior shift, with the RLHF optimum (Theorem 3).
* `Xeno`: iterated xenoreproduction has the Lyapunov function `1 - q(argmax)` (Theorem 4).
* `XenoTies`: Theorem 4 when several responses tie for the maximum reward. The face of
  distributions on the argmax set is made of fixed points, and the distance to it is `2 V(q)`.
* `Abstraction`: an interpretability bound on how far interventions alter a behavior (Theorem 5).
* `Retraining`, `RetrainingFixation`: retraining on the model's own samples shrinks the
  Gini-Simpson index by exactly `1 - 1/m` per round, and fixes the model on one name.
* `ForkLocalization`, `ForkDetector`, `ForkToyTree`: the Gini-Simpson diversity of one generation
  is lost on a few forking steps, and a one-step lookahead locates them.
* `Refit`, `RefitMixing`, `RefitAbsorption`, `XenoCollapse`, `XenoCollapseSharp`: retraining
  followed by a refit map. Mixing with the uniform distribution keeps the Gini-Simpson index at a
  positive level. A tilt, xeno-reproduction included, cannot stop collapse.
* `RefitDrift`, `RefitSupport`, `XenoTwoNames`, `XenoTwoNamesStrict`: how long a tilt can delay
  collapse. Every support-preserving refit map collapses within `2^{m-1} + (n-2)(3/2)^m` rounds
  on average. On two names the bound `2^{m-1}` is attained by a tilt that recenters every refit,
  and by the xeno tilt (one-hot scores) exactly when `2 ≤ m ≤ 4`.
* `Supermartingale`, `SupermartingaleDiversity`, `SupermartingaleExample`: a concave diversity of
  the default behavior (Shannon entropy, Gini-Simpson, binary deviance) is a supermartingale
  along the text. Its expected fall is a squared step or a KL divergence.
* `StoppingTime`, `OptionalStopping`, `OptionalStoppingExample`: bounded stopping times, what is
  known at them, and the optional stopping theorem `E[M_τ] = E[M_0]`, with its conditional,
  supermartingale and maximal-inequality forms.
* `ForkingSupport`: Theorem 1 when some texts have probability zero.

Instances of the common object, and the bridge to the categorical Lyapunov library, are in
`Bridges/BehaviorDynamics.lean` and `Bridges/BehaviorDynamicsLyapunov.lean`.
-/
