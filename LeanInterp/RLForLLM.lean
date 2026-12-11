import LeanInterp.RLForLLM.Gibbs
import LeanInterp.RLForLLM.DPO
import LeanInterp.RLForLLM.ScoreFunction
import LeanInterp.RLForLLM.Softmax
import LeanInterp.RLForLLM.GroupSampling
import LeanInterp.RLForLLM.GRPO
import LeanInterp.RLForLLM.GRPOStd
import LeanInterp.RLForLLM.PerformanceDifference
import LeanInterp.RLForLLM.TrustRegion

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Reinforcement learning for language models

Standard results behind RLHF, DPO and GRPO, proved for finite response sets and tied to the
shared `Common` library. See `STATUS.md` in this folder for the list of results and their status.

* `Gibbs`: the KL-regularized reward objective has the unique optimum
  `π*(y) ∝ π_ref(y) exp(r(y) / β)`, with maximum value `β ln Z`.
* `DPO`: reparameterization of the reward by `π*`, cancellation of `Z` under Bradley-Terry
  preferences, and minimization of the DPO loss by `π*`.
* `ScoreFunction`: the score-function identity `∇E[r] = E[r ∇ln π]` and unbiasedness of constant
  baselines, for any differentiable one-parameter family of finite policies.
* `Softmax`: the same for softmax policies, with the coordinate formula `π(k) (r(k) - J)`.
* `GroupSampling`: expectations over a group of independent samples.
* `GRPO`: leave-one-out and constant baselines are unbiased; the group-mean baseline of GRPO
  shrinks the gradient by exactly `(G - 1) / G`.
* `GRPOStd`: dividing by the group's standard deviation gives an estimator whose expectation
  is not proportional to the gradient (a concrete counterexample).
* `PerformanceDifference`: `J(π') - J(π) = ∑ ρ^{π'} A^π`, on `Common.MDP`.
* `TrustRegion`: the TRPO/PPO surrogate `L_π(π')` and the bound
  `|J(π') - L_π(π')| ≤ γ ε α² / (1 - γ)²` on its error.
-/
