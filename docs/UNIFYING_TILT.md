# One tilt across the library

Many folders of this library reweight a law by the exponential of a score. We call this the
**tilt** of a base law `P` by a reward `r` at strength `t`:

  `P_t(y) = P(y) exp(t r(y)) / Z`.

The same law is the optimum of KL-regularized RLHF, `RLForLLM.gibbsPolicy P r β`, at the KL
weight `β = 1/t`. Lean defines the tilt this way, so the identification holds by definition.
Every folder that tilts inherits the theorems of RLHF, and every theorem about tilts applies to
RLHF. Most of the inherited results are known, and we credit them below. This note lists the
instances, says what `r` and the strength are in each, and says which results move across. The Lean
files are `LeanInterp/Bridges/TiltUnified*.lean` and `LeanInterp/Bridges/RLvsSFTTilt*.lean`.

## Conventions

- **Strength and KL weight.** We write `t` for the strength and `β = 1/t` for the KL weight. In
  Lean the tilt is defined as `gibbsPolicy P r t⁻¹`, so the two agree for every real `t`.
- **Zero.** Lean reads `1/0` as `0`. Both conventions give the base law at strength `0`. The limit
  of infinite strength is a different object. It conditions the base on the best outputs, while
  the Gibbs policy at KL weight `0` stays at the base (`gibbsPolicy_zero_ne_limit`,
  `corruptor_limit_ne_weight_zero`).
- **Negative strength.** A tilt of strength `-s` by `r` is the tilt of strength `s` by `-r`. An
  admonisher is therefore an RLHF optimum for honesty at the positive KL weight `1/s`
  (`admonisher_eq_gibbsPolicy`). The Gibbs policy at a negative KL weight need not be an RLHF optimum
  (`gibbsPolicy_negWeight_not_max`).
- **Self-consistent tilts.** In a population the reward can depend on the population's own state
  `q`. A law is a **self-consistent tilt** when it is the Gibbs policy of the reward its own state
  sets (`IsSelfConsistentTilt`). With the reward rule unrestricted, every law of full support is a
  self-consistent tilt of every base of full support (`exists_isSelfConsistentTilt_of_pos`). So the
  content of a self-consistent tilt lies in its specific reward rule.

## The instances

| Instance | Base `P` | Reward `r` | Strength (KL weight) | Lean names | What transfers |
|---|---|---|---|---|---|
| RLHF optimum | reference model | reward | `1/β` (`β`) | `RLForLLM.gibbsPolicy` | the source: variational principle, KL budget, Pinsker shift |
| Xeno-reproduction (Homogenization, Eq. A.8) | base model | stray reward `∂` | `β_r` (`1/β_r`) | `Bridges.tilt`, `tilt_eq_gibbsPolicy` | unique optimum, KL budget, coverage never changes |
| Intervention pool (Homogenization, Eq. A.6) | uniform pool | intervention score | `τ` (`1/τ`) | `poolPolicy`, `tilt_uniform_eq_poolPolicy` | unique optimum over the pool |
| Rounds of xeno-reproduction (Behavior dynamics) | start of the run | reward | `n t` after `n` rounds | `tiltMap`, `iterate_tiltMap_eq_gibbsPolicy` | KL grows at most linearly in rounds |
| Natural policy gradient (RL vs SFT) | initial softmax policy | reward | `t η` after `t` steps | `softmax_npgIterate_eq_gibbsPolicy` | each step is KL-proximal, KL budget |
| Corruptor (Swarm collusion; our modeling choice) | worker's response law | `1[cheat]` | `β` (`1/β`) | `corruptor_response_eq_gibbsPolicy`, `corruptor_eq_gibbsPolicy` | unique optimum of `β Pr[cheat] - KL` for `β > 0`; for `β ≥ 0`, KL at most `β` and every behavior in `[0, 1]` moves at most `β/4` |
| Admonisher (Swarm collusion) | worker's response law | `1[¬cheat]` | `β_a` (`1/β_a`) | `admonisher_eq_gibbsPolicy` | unique optimum for honesty |
| Logit response (threshold game) | uniform on `{honest, cheat}` | expected gain of cheating | precision `η` (`1/η`) | `logitResponse_eq_gibbsPolicy` | entropy-regularized best response; `t` NPG steps of size `s` play precision `t s` |
| Symmetric logit equilibrium | uniform on `{honest, cheat}` | its own expected gain | `η` (`1/η`) | `logitEquilibrium_iff_selfConsistent` | a best response to itself |
| Mean field of peer pressure | solitary law `σ(h)` | `J p` on cheating | `1` (`1`) | `mem_meanFieldFixedPoints_iff_selfConsistent` | a best response to its own swarm, within `\|J\|/4` of `σ(h)` |
| Gibbs law of the potential game | uniform on profiles | potential `Φ` | `η` (`1/η`) | `potentialGibbsLaw_eq_tilt` | maximizes `E[Φ] + H/η`, its conditional is the logit response |
| Next-token law of the RLHF optimum (KL chain) | reference kernel | next soft value `V_{t+1}` | `1/β` (`β`) | `gibbsKernel_eq_gibbsPolicy` | each token solves a one-step RLHF problem |
| Proxy-filtered distillation (Countdown-Code) | teacher law | `1[test passes]` | `∞` (`0`) | `CountdownCode.successMass_conditionOn_of_subset`, `RLvsSFT.argmaxCond_indicator` | the filtered law is the teacher conditioned on passing; hack mass `π(H)/π(P)` |
| Binary-proxy RL (Countdown-Code) | SFT model | `1[test passes]`, any reward constant on passes | `t` (`1/t`) | `CountdownCode.hackShare_tilt`, `CountdownCode.hackShare_npgIterate` | the hack share among passes never moves; the hack mass among all outputs rises |

## What we learn

A corrupted worker plays the unique law that maximizes
`β Pr[cheat] - KL(q ‖ P)`. It trades cheating against distance from its own behavior at the
rate `1/β`. We therefore read the strength of a corruptor as an exchange rate.

A corruptor has a bounded effect on every behavior. Its KL cost is at most `β`, so by Pinsker's
inequality (Pinsker 1964) every behavior of the worker moves by at most `√(β/2)`. The tilt keeps
the law of a response given its cheat label. So every behavior moves by at most the change in cheating, and that change is at most
`β/4`. A Bayesian worker has a ceiling on how often any message makes it cheat. A tilted worker
beats that ceiling only once `β > 4 (ceiling - base rate)`. We therefore posit that the tilt
model and the Bayesian model of a worker can be told apart by how the effect of a message grows
with its strength.

The mean-field state and the symmetric logit equilibrium are Gibbs policies of a reward that the
population's own state sets. Each is the unique KL-regularized or entropy-regularized best response
to itself. The Gibbs law of the potential game maximizes the free energy `E[Φ] + H/η`. These facts
are known: the logit quantal response equilibrium is due to McKelvey and Palfrey (1995), its
entropy-regularized form to Mattsson and Weibull (2002), and the Gibbs law of a potential game to
Blume (1993). Self-consistency alone carries no content, since every law of full support is a
self-consistent tilt for some reward rule. The content is in the specific rules: the peer reward
`J p` of the mean field and the expected gain of the threshold game.

In exact natural policy gradient on a tabular softmax bandit, the number of steps sets the precision
of a logit player. On the two-action bandit of the threshold game, `t` steps of size `η` play the
logit response of precision `t η`. This is the bandit case of the softmax update of Agarwal,
Kakade, Lee and Mahajan (2021).

The next-token law of the RLHF optimum solves a one-step RLHF problem with the soft value as
reward. This is the soft Bellman recursion of Ziebart (2010) and Haarnoja et al. (2017).

A reward that is constant on a set rescales that set by one factor. So the tilt keeps every
ratio inside a tie. Under a binary proxy, hacks and honest passes are tied, and the share of hacks
among passes is the same at every strength. Plain policy gradient does not keep it: it widens the
lead of the likelier tied output at every step. We therefore posit that collapse onto one hack is
a property of the optimizer's path, not of the KL-regularized objective.

## What does not transfer

The KL budget needs a reward bounded on the base support. The free-energy form needs the uniform
base. The variational principle needs a positive KL weight. The mean-field bound says nothing
when the coupling is at least `4`, which includes the bistable regime. The token-level results
need positive reference kernels.
