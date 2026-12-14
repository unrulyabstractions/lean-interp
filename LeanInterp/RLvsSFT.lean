import LeanInterp.RLvsSFT.Support
import LeanInterp.RLvsSFT.Budget
import LeanInterp.RLvsSFT.Limit
import LeanInterp.RLvsSFT.PassAtK
import LeanInterp.RLvsSFT.PassAtKExample
import LeanInterp.RLvsSFT.SFT
import LeanInterp.RLvsSFT.GeometricMixture
import LeanInterp.RLvsSFT.Information
import LeanInterp.RLvsSFT.Representation
import LeanInterp.RLvsSFT.Gradient
import LeanInterp.RLvsSFT.TiltPath
import LeanInterp.RLvsSFT.RejectionSampling
import LeanInterp.RLvsSFT.NaturalGradient
import LeanInterp.RLvsSFT.NaturalGradientTransport

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# What RL can and cannot change relative to a pretrained base, compared with SFT

This folder compares two ways of fine-tuning a pretrained base model `π₀` on a finite set of
outputs: reinforcement learning (RL) with a KL penalty, and supervised fine-tuning (SFT) on data
from a law `Q`. See `RLvsSFT/STATUS.md` for the list of results.

* `Support`, `Budget`, `Limit`: the RL optimum is the Gibbs tilt of the base. It never leaves the
  base support, it stays within a KL budget, and its unregularized limit conditions the base on
  the best outputs it already produces.
* `PassAtK`, `PassAtKExample`: RL cannot raise pass@k above the base coverage; with a shared
  policy it can raise pass@1 and lower pass@6.
* `SFT`, `GeometricMixture`: SFT reaches the data law, wherever it lies; its KL-regularized
  reverse form has a geometric-mixture optimum, its forward form does not.
* `Information`: a reward with `K` values carries at most `ln K` nats; a demonstration up to
  `T ln |V|`.
* `Representation`, `Gradient`: which output changes need a new representation, and when the RL
  and SFT gradients on the representation vanish.
* `TiltPath`: the RL optimum returns to the base as the KL weight grows, keeps the base support
  (and hence the covariance rank of every behavior characterization) at every finite strength, and
  can raise entropy.
* `RejectionSampling`: rejection sampling is the KL projection of the base onto the success set.
* `NaturalGradient`, `NaturalGradientTransport`: in a softmax bandit, natural policy gradient
  moves exactly along the tilt path, so it inherits the tilt results; plain policy gradient
  leaves the path with three actions and stays on it with two.
-/
