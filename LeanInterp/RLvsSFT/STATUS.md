# Status: what RL can and cannot change relative to a pretrained base, compared with SFT

This folder compares reinforcement learning (RL) with a KL penalty and supervised fine-tuning (SFT)
on a finite set `Y` of outputs. The base model is a probability vector `π₀`. RL with reward `r` and
KL weight `β > 0` maximizes `E_q[r] − β KL(q ‖ π₀)`; its optimum is the Gibbs policy
`π₀ exp(r / β) / Z`, the tilt of `π₀` at strength `1/β`. SFT on data from a law `Q` minimizes the
cross-entropy `CE(Q, π)`. The root module `LeanInterp/RLvsSFT.lean` is imported from
`LeanInterp.lean`. The chapter is `paper/chapters/rl-vs-sft.tex`.

Every file builds with no `sorry`, no new axiom and no `native_decide`.

**Convention.** The repository's real-valued `klDiv p q` reads `ln (p / 0)` as `0`. Where the true
value `+∞` matters we use `rlObjective` (valued in `WithBot ℝ`) and `klDivTop` (valued in
`WithTop ℝ`), or we assume absolute continuity `AbsCont p q` (`q y = 0 → p y = 0`).

## 1. Output-level limits of KL-regularized RL

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| The RL optimum is the Gibbs tilt, it is the unique maximizer over all laws, and it puts no mass outside the base support; no full-support hypothesis | `rlObjective`, `rlObjective_isUniqueMaximizer`, `rl_optimum_eq_zero`, `gibbsPolicy_eq_zero_iff`, `gibbsPolicy_absCont`, `gibbsPolicy_eq_tilt`, `klRegularizedObjective_le_of_absCont` | `Support.lean` | Known (Gibbs variational principle; Jaynes 1957; Donsker & Varadhan 1975); partial-support packaging ours | proved (`π₀` a probability vector, `β > 0`) |
| RL reaches exactly the laws with the base support: `q` is the Gibbs policy for some reward iff `q` and `π₀` vanish at the same outputs (reward `β ln (q/π₀)`) | `rl_reachable_iff` | `Support.lean` | Known (exponential-family support characterization) | proved |
| (a) Unregularized limit `β → 0⁺` (tilt strength `→ ∞`): the base conditioned on the reward maximizers within its support | `tendsto_gibbsPolicy_support_argmax`, `tendsto_tilt_support_argmax`, `argmaxCond_isProbabilityVector_of_support`, `argmaxCond_eq_zero_iff`, `argmaxCond_absCont` | `Limit.lean` | Known (Laplace / zero-temperature limit) | proved (`M` the largest reward on the support, attained there) |
| (b) KL budget `KL(π* ‖ π₀) ≤ (hi − lo)/β` and behavior shift `≤ √((hi − lo)/(2β))`, reward bounded on the support only | `rl_klDiv_le`, `rl_behaviorShift_le`, `rl_successMass_le` | `Budget.lean` | Known method (Pinsker 1964); partial-support form ours | proved (generalizes `BehaviorDynamics.rlhf_klDiv_le`, `rlhf_behaviorShift_le`, which assume full support) |
| (c) pass@k as a product-law probability, closed form `1 − (1 − π(C))^k`, limit = coverage | `passAtK`, `passAtK_eq`, `coverage`, `tendsto_passAtK` | `PassAtK.lean` | Elementary | proved |
| (c) For every `k`, a law `q ≪ π₀` and every RL optimum have pass@k at most the base coverage; RL keeps the base coverage exactly | `passAtK_le_coverage_of_absCont`, `rl_passAtK_le_coverage`, `coverage_gibbsPolicy` | `PassAtK.lean` | Elementary | proved |
| (c) Finite-k bounds: pass@1 rises by at most `√((hi − lo)/(2β))`; pass@k ≤ k · pass@1 | `rl_successMass_le`, `passAtK_one`, `passAtK_le_mul` | `Budget.lean`, `PassAtK.lean` | Elementary (union bound + Pinsker 1964) | proved |
| (c) With the correctness reward on one prompt, the tilt does not lower pass@k at any `k` | `rl_correctReward_passAtK_mono` | `PassAtK.lean` | Elementary | proved (`t ≥ 0`) |
| (c) **Counterexample**: one policy shared by two prompts (weights 9/10, 1/10), uniform base on 3 outputs; for all small `β > 0`, RL raises pass@1 (from 1/3 toward 9/10) and lowers pass@6 (from 665/729 toward 9/10) | `sharedObjective_eq` (with `rlObjective_isUniqueMaximizer`, the Gibbs policy is the shared optimum), `meanPassAtK_uniform`, `tendsto_meanPassAtK_shared`, `rl_raises_pass1_lowers_pass6`, `exists_rl_raises_pass1_lowers_pass6` | `PassAtKExample.lean` | Ours | counterexample (needs coupling across prompts; per prompt with the correctness reward it is impossible) |

## 2. SFT contrast

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| `CE(Q, π) = H(Q) + KL(Q ‖ π)`; the data law is the unique cross-entropy minimizer; Gibbs' inequality without full support | `crossEntropy`, `crossEntropy_eq`, `sft_isUniqueMinimizer`, `klDiv_nonneg_of_absCont`, `klDiv_eq_zero_iff_of_absCont` | `SFT.lean` | Known (Gibbs' inequality) | proved (`Q ≪ π`; other `π` have infinite cross-entropy) |
| The true `KL(Q ‖ π₀)` is `+∞` exactly when `Q` has mass off the base support; such `Q` is no RL optimum | `klDivTop`, `klDivTop_eq_top_iff`, `klDivTop_gibbsPolicy`, `rl_ne_of_not_absCont` | `SFT.lean` | Elementary | proved |
| `KL(Q ‖ π₀)` is unbounded even for full-support laws; for every reward range and `β`, a full-support base `π₀`, chosen from `lo`, `hi` and `β`, such that the full-support `Q = (1/2, 1/2)` is reached by SFT and by no RL optimum with reward in `[lo, hi]` | `exists_klDiv_gt`, `sft_beyond_rl_budget` | `SFT.lean` | Ours (elementary) | proved |
| Reverse KL-regularized SFT `(1 − κ) KL(π ‖ Q) + κ KL(π ‖ π₀)`: unique minimizer is the geometric mixture `Q^{1−κ} π₀^κ / Z`, the Gibbs policy of `(1 − κ) ln (Q/π₀)` | `geometricMixture`, `regSFTObjective`, `regSFTObjective_eq`, `geometricMixture_eq_gibbsPolicy`, `geometricMixture_isUniqueMinimizer` | `GeometricMixture.lean` | Known (reverse-KL barycenter / geometric mixture) | proved (`Q`, `π₀` of full support, any real `κ`) |
| **Counterexample**: forward form `CE(Q, π) + κ KL(π ‖ π₀)` has no geometric-mixture optimum (`Q = (1, 0)`, `π₀ = (1/2, 1/2)`, `κ = 1`: every geometric mixture scores `ln 2`, `(3/4, 1/4)` scores `ln 2 − (1/4) ln 3`) | `forwardRegSFT`, `geometricMixture_pointData`, `forwardRegSFT_not_geometric` | `GeometricMixture.lean` | Ours | counterexample (corrected statement: the reverse form above) |
| Rejection sampling (base conditioned on `S`) is the unique KL projection onto laws carried by `S`, with minimum `−ln π₀(S)`; it equals the RL limit with reward `1_S` | `conditionOn`, `klDiv_eq_klDiv_conditionOn_sub`, `rejectionSampling_isUniqueMinimizer`, `argmaxCond_indicator` | `RejectionSampling.lean` | Known (Csiszár I-projection; Shenfeld et al. 2025, Lemma A.1) | proved (`π₀(S) > 0`) |

## 3. Information per update

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| A signal with `|S|` values has entropy `≤ ln |S|`; a reward with `≤ K` values `≤ ln K` | `signalLaw`, `signalEntropy_le`, `rewardEntropy_le` | `Information.lean` | Known (Cover & Thomas 2006) | proved |
| A demonstration of length `T` over `V` has entropy `≤ T ln |V|`, attained by the uniform law | `demoEntropy_le`, `demoEntropy_uniform` | `Information.lean` | Known (Cover & Thomas 2006) | proved |
| An adaptive protocol whose `n` rewards determine the target among `N`: `N ≤ K^n`, `n ≥ ln N / ln K`; one demonstration names any of `|V|^T` targets; pass/fail rewards need `n ln 2 ≥ T ln |V|` | `transcript`, `card_le_of_identifies`, `episodes_ge_of_identifies`, `exists_demo_code`, `binaryReward_episodes_ge` | `Information.lean` | Known (decision-tree pigeonhole bound) | proved (deterministic, noise-free feedback; exact identification) |

## 4. Representations versus logits

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| (a) One context, readout only: if `φ ≠ 0`, every full-support law is `softmax ⟨w_y, φ⟩` for some readout | `logitsOf`, `readout_reaches` | `Representation.lean` | Elementary linear algebra | proved. The requested hypothesis "`d ≥ |Y| − 1` and affinely spanning `w_y`" is not needed for readout changes; it is the hypothesis for representation-only changes (next row) |
| (a') One context, representation only: affinely independent readout vectors reach every full-support law | `AffinelyIndependent'`, `affinelyIndependent'_iff`, `representation_reaches`, `mulVec_surjective_of_linearIndependent_rows` | `Representation.lean` | Elementary linear algebra | proved |
| (b) Many contexts: linearly independent representations let one readout reach every family of laws | `readout_reaches_family` | `Representation.lean` | Elementary linear algebra | proved |
| (b) **Counterexample**: `φ(0) = 1`, `φ(1) = −1` in `ℝ¹`, logits without bias; no readout gives `(2/3, 1/3)` at both contexts; a new representation does | `readout_fails_two_contexts` | `Representation.lean` | Ours | counterexample |
| (c) The mean REINFORCE estimate along a representation direction is `Cov_π(A, g_v)` for every baseline and is the true derivative; it vanishes when `A` is constant on the support; a constant reward moves no representation | `reinforceGradient`, `reinforceGradient_eq_cov`, `reinforceGradient_eq_zero_of_const`, `hasDerivAt_reprReturn`, `reprReturn_deriv_eq_zero` | `Gradient.lean` | Known (Williams 1992, REINFORCE & baseline invariance) | proved |
| (c) The SFT derivative is `E_π[g_v] − E_Q[g_v]`; it vanishes in every direction iff the readout means agree; with affinely independent readouts iff `π = Q` | `hasDerivAt_reprCrossEntropy`, `sftGradient_eq_zero_iff`, `sftGradient_eq_zero_iff_eq` | `Gradient.lean` | Known (exponential-family moment matching); correction ours | proved. Correction: "vanishes only at `π = Q`" needs affinely independent readouts |
| (c) **Counterexample**: collinear readout `(0, 1, 2)`, uniform model, data `(1/4, 1/2, 1/4)`: SFT gradient zero, `π ≠ Q` | `sft_stalls` | `Gradient.lean` | Ours | counterexample |

## 5. Homogenization and the tilt path

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| RL with a fixed reward: mass leaves every base output below the support maximum; no new support appears at any `β`; the limit has entropy `≤ ln` (number of maximizers in the support) | `tendsto_gibbsPolicy_eq_zero_of_lt`, `gibbsPolicy_eq_zero_iff`, `argmaxCond_absCont`, `shannonEntropy_argmaxCond_le` | `Limit.lean`, `Support.lean` | Known (zero-temperature limit) | proved |
| A finite tilt keeps the support, and support preservation implies rank preservation: covariance rank is a function of the support, so the tilt keeps the rank of every behavior characterization; SFT to a point mass drops the rank from 2 to 0 | `tilt_eq_zero_iff`, `support_tiltPMF`, `covarianceRank_tiltPMF`, `sft_changes_covarianceRank` | `TiltPath.lean` | Ours (elementary) | proved. Rank is a support invariant and jumps. The contrast is regularized against unregularized objectives: unregularized RL also drops rank, and SFT on full-support data keeps it |
| The RL optimum returns to the base as `β → ∞` | `tendsto_gibbsPolicy_atTop` | `TiltPath.lean` | Elementary | proved |
| **Counterexample** to Theorem 2.8(a) of arXiv 2507.14843v1 ("any RLVR update satisfies `H[π_θ] ≤ H[q]`", proved there for the tilt `q exp(βR)` with binary `R`): tilting `(9/10, 1/10)` by `R = (0, 1)` at strength `ln 9` gives `(1/2, 1/2)`, entropy `ln 2 > H(9/10, 1/10)` | `skewedTenth`, `tilt_skewedTenth`, `tilt_raises_entropy` | `TiltPath.lean` | Ours (counterexample to Wu et al. v1) | counterexample (the theorem is absent from version 5 of the paper) |

## 6. Natural policy gradient and the tilt path

We study a bandit with finite action set `Y`, reward `r` and tabular softmax policy
`π_θ ∝ exp θ`. The advantage is `A = r − E_{π_θ} r` and the gradient is `∇J = π_θ ⊙ A`.

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| Adding `t r` to the logits tilts the policy at strength `t`; two logit vectors give the same policy iff they differ by a constant | `softmaxPolicy_add_smul`, `softmaxPolicy_add_const_smul`, `softmaxPolicy_eq_iff` | `NaturalGradient.lean` | Elementary | proved |
| The Fisher matrix `E[s sᵀ]` of the softmax family, with score `s_a(y) = 1[y = a] − π(a)`, is `diag π − π πᵀ`; the solutions of `F w = ∇J` are exactly `w = A + c` | `fisherMatrix`, `fisherMatrix_apply`, `fisherMatrix_mulVec`, `IsNaturalGradient`, `isNaturalGradient_iff`, `isNaturalGradient_banditAdvantage`, `hasDerivAt_banditGradient` | `NaturalGradient.lean` | Known (Amari 1998; Kakade 2001) | proved (`F` is singular, so a natural direction is any solution of `F w = ∇J`) |
| Discrete NPG: if `θ_{t+1} = θ_t + η w_t` with every `w_t` a solution of the Fisher system, then `π_{θ_t}` is the tilt of `π_{θ_0}` at strength `t η`, for every `t` | `softmax_eq_tilt_of_natural_steps`, `npgStep`, `npgIterate`, `softmax_npgIterate` | `NaturalGradient.lean` | Known (Agarwal, Kakade, Lee & Mahajan 2021) | proved (exact identity of policies, any real `η`) |
| NPG flow: if `θ'(s) = w(s)` with `w(s)` a natural direction at `θ(s)` for all real `s`, then `π_{θ(s)}` is the tilt of `π_{θ(0)}` at strength `s` | `softmax_eq_tilt_of_natural_flow` | `NaturalGradient.lean` | Known (Amari 1998; replicator / NPG flow) | proved (differentiability for all real `s` assumed) |
| A plain step `θ + η π ⊙ A` lands on the tilt path iff `η π ⊙ A = β r + c` for some `β`, `c` | `pgStep`, `pgIterate`, `pgStep_mem_tiltPath_iff` | `NaturalGradient.lean` | Ours (elementary) | proved |
| **Counterexample**: base `(1/4, 1/4, 1/2)`, reward `(0, 1, 2)`: for every `η ≠ 0`, one plain policy-gradient step reaches a law that is the base tilted at no `β` | `skewedLogits`, `spreadReward`, `softmax_skewedLogits`, `banditGradient_skewed`, `pgStep_leaves_tiltPath` | `NaturalGradient.lean` | Ours | counterexample (one step; later steps not studied) |
| From a uniform base the first plain step is the tilt at strength `η / n` (`n` actions), so a one-step counterexample needs a nonuniform base | `pgStep_uniform` | `NaturalGradient.lean` | Elementary | proved (first step only) |
| Two actions: with distinct rewards every softmax law is a tilt of the base; every plain policy-gradient iterate is on the tilt path | `two_arms_mem_tiltPath`, `pgIterate_two_arms`, `pgStep_eq_self_of_constReward` | `NaturalGradient.lean` | Elementary | proved |
| Transport: the NPG return is the tilted mean; it is nondecreasing in `t` (`η ≥ 0`) and strictly increasing for `η > 0` and a nonconstant reward | `softmaxReturn_npgIterate`, `npg_return_monotone`, `npg_return_strictMono` | `NaturalGradientTransport.lean` | Known (Agarwal, Kakade, Lee & Mahajan 2021) | proved |
| Transport: for `η > 0`, NPG converges to the initial policy conditioned on the reward maximizers; the limit has entropy at most `ln k` for `k` maximizers | `npg_tendsto_argmax`, `npg_limit_entropy_le` | `NaturalGradientTransport.lean` | Known (Agarwal, Kakade, Lee & Mahajan 2021) | proved |
| Transport: one NPG step from `(9/10, 1/10)` with reward `(0, 1)` and `η = ln 9` raises the entropy to `ln 2` | `skewedTenthLogits`, `softmax_skewedTenthLogits`, `npg_raises_entropy` | `NaturalGradientTransport.lean` | Ours | proved (entropy along NPG is not monotone) |

Support preservation says nothing new here: a softmax policy has full support at every `θ`.

## Sanity cases

`rlObjective_sanity`, `rl_budget_sanity`, `limit_sanity`, `passAtK_sanity`, `passAtKExample_sanity`,
`sft_sanity`, `geometricMixture_sanity`, `information_sanity`, `representation_sanity`,
`readout_family_sanity`, `reinforce_sanity`, `rejectionSampling_sanity`, `naturalGradient_sanity`,
`naturalFlow_sanity`, `npgTransport_sanity`, `twoArms_sanity`. Most cases of sections 1 to 5
use the base `(1/2, 1/2, 0)`, which lacks full support, so the support-free theorems apply where
the older full-support versions do not. The cases of section 6 use the softmax bases
`(1/4, 1/4, 1/2)` and `(9/10, 1/10)`.

## Open

* The results concern exact optima of the objectives on a finite output set. Trained models only
  approximate them.

## Verification

See `VERIFICATION_LOG.md` in the repository root, the RL versus SFT entry dated 2026-12-11 and
the natural policy gradient entry dated 2026-12-12.

## Shared code and bridges

The tilt of this folder is `Bridges.tilt`, defined as `RLForLLM.gibbsPolicy` at `β = 1/t`, so the
two agree by definition.
`Bridges/RLvsSFTTilt.lean` identifies it with the simplex map `tiltMap`, xenoreproduction and the
NPG iterates, and proves three differences (KL weight `0`, zero mass, real-valued KL).
`Bridges/RLvsSFTTiltTransport.lean` transports results for exact natural policy gradient on a tabular
softmax bandit. Most are known (Agarwal, Kakade, Lee and Mahajan 2021; Pinsker 1964), and each is
one rewrite plus an existing lemma. NPG iterates are RLHF optima at KL weight `1/(t η)`, NPG and
xenoreproduction obey the KL budget, and xenoreproduction keeps the coverage. Ours is the
counterexample: NPG on the stray reward can lower the reoriented deviance.
`Bridges/RLvsSFTModelCollapse.lean` shows
that the pass@k bound by the base coverage holds in expectation for model collapse. See the
section "RL versus SFT, RLHF, homogenization, behavior dynamics and model collapse" of
`Bridges/STATUS.md`.
