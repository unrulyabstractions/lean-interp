import LeanInterp.SeeingDoing.Basic
import LeanInterp.SeeingDoing.Backdoor
import LeanInterp.SeeingDoing.Delusion
import LeanInterp.SeeingDoing.Tilt
import LeanInterp.SeeingDoing.SelfChain
import LeanInterp.SeeingDoing.ModeChain
import LeanInterp.SeeingDoing.LockIn
import LeanInterp.SeeingDoing.Lottery
import LeanInterp.SeeingDoing.PolyaUrn

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Seeing and doing in self-conditioning models

This root file imports the account of seeing and doing for a model that reads its own output.
See `LeanInterp/SeeingDoing/STATUS.md`.

A model conditions on its own text. Conditioning is seeing, Pearl's rung 1. Doing, rung 2, would
cut the arrow from the hidden latent into the text. The files prove when the two agree, what goes
wrong when a model sees its own actions, and what each does to the modes of the model.

* `Basic`: seeing and doing for one step, when they agree, and the prize counterexample.
* `Backdoor`: doing is the library's hard intervention in a causal model with noise.
* `Delusion`: conditioning on one's own action as if an expert chose it.
* `Tilt`: seeing the surround is a tilt by the log-likelihood.
* `SelfChain`: the shared machinery of self-conditioning loops.
* `ModeChain`: over finitely many modes, seeing commits and doing redraws.
* `LockIn`: each mode wins with probability equal to its prior weight.
* `Lottery`: the same lottery as retraining, and temperature below 1 biases it.
* `PolyaUrn`: a linear urn keeps the prior in expectation and does not lock in.
-/
