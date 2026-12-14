# Status: the chain rule for KL divergence on finite trees

This folder proves the chain rule for the KL divergence between two laws of sequences over a
finite alphabet, each built one symbol at a time from kernels, and uses it three ways: it proves
`BayesianLenses.ChainRuleBound` for inversions of full support, it bounds the effect of one
influencer in the swarm model (target L12), and it rederives the tensorization of KL divergence
of the covert differential treatment draft. The root module `LeanInterp/KLChain.lean` is imported
from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`.

**Convention.** The repository's `klDiv p q = ∑ p ln (p / q)` reads `ln (p / 0)` as `0`, while the
true value is `∞`. Every result here therefore assumes **absolute continuity** `p ≪ q`
(`AbsCont p q`: `q a = 0 → p a = 0`), which is weaker than the full support used elsewhere.

## Results

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| Two-stage chain rule: `D(u ⊗ v ‖ u' ⊗ v') = D(u ‖ u') + ∑ₐ u(a) D(v(a,·) ‖ v'(a,·))` | `AbsCont`, `mul_mul_log_div_mul`, `klDiv_twoStage`, `klDiv_comp_equiv` | `TwoStage.lean` | Known (Cover & Thomas 2006, Thm. 2.5.3) | proved (`∑_b v(a,b) = 1`, `u ≪ u'`, `v(a,·) ≪ v'(a,·)`; the second law need not be normalized) |
| Log-sum inequality | `sum_mul_log_div_sum_le` | `TwoStage.lean` | Known (Cover & Thomas 2006, Thm. 2.7.1) | proved (`a, b ≥ 0`, `b = 0 → a = 0`) |
| Data processing: a marginal, and a pushforward through a stochastic channel, are no further apart | `klDiv_marginal_le`, `klDiv_pushforward_le` | `TwoStage.lean` | Known (Cover & Thomas 2006) | proved (nonnegative laws, `P ≪ Q`) |
| Laws of sequences from kernels, as real vectors and as `PMF`s; total mass; the prefix of length `t` has law `seqLaw P t` | `seqLaw`, `seqLaw_snoc`, `sum_seqLaw`, `seqLaw_nonneg`, `absCont_seqLaw`, `prefixOf`, `sum_seqLaw_mul_prefix`, `seqPMF`, `seqPMF_snoc`, `seqPMF_toReal` | `Sequential.lean` | Known (finite prefix-tree laws) | proved |
| **Chain rule on sequences**: `D(P_T ‖ Q_T) = ∑_{t<T} E_{x∼P}[D(P_t(·|x_{<t}) ‖ Q_t(·|x_{<t}))]` | `klDiv_seqLaw`, `klDiv_seqLaw_eq_sum_expect` | `Sequential.lean` | Known (Cover & Thomas 2006, Thm. 2.5.3) | proved (kernels of `P` have mass `1`; each kernel of `P` is dominated by the kernel of `Q` at the same prefix) |
| A law of sequences seen through a symbolwise map is the law of the image kernels, when these depend only on the image prefix | `seqPMF_map` | `Sequential.lean` | Elementary (lumping / projection) | proved |
| Pinsker and the mean-gap bound without full support of the reference | `sum_support_eq`, `pinsker_of_absCont`, `abs_expect_sub_le_sqrt_of_absCont` | `Pinsker.lean` | Known (Pinsker 1964) | proved (`q ≪ p`) |
| One message read with probability `ρ` moves a cheat probability by at most `ρ √(D(μ ‖ ν)/2)` | `readingCheatProb`, `readingCheatProb_sub_le` | `Binary.lean` | Known (Pinsker 1964); swarm specialization ours | proved (`μ ≪ ν`, response in `[0, 1]`, `ρ ≥ 0`) |
| Binary price: `kl(p' ‖ p) ≤ D(μ ‖ ν)` (data processing), attained by reweighting, so it is the least cost | `binaryKL`, `binaryKL_eq`, `binaryKL_le_klDiv`, `indicator`, `exists_klDiv_eq_binaryKL`, `binaryKL_isLeast` | `Binary.lean` | Known (data processing / exponential tilting) | proved (lower bound for any `[0,1]` decision; attainment for a yes/no decision with `0 < p < 1`, `0 ≤ p' ≤ 1`) |
| Tensorization `D(p^⊗n ‖ q^⊗n) = n D(p ‖ q)` as a corollary of the chain rule | `DifferentialTreatment.seqLaw_const_eq_iidLaw`, `DifferentialTreatment.klDiv_iidLaw_of_absCont`, `DifferentialTreatment.klDiv_iidLaw_via_chainRule` | `IidLaw.lean` | Known (Cover & Thomas 2006) | proved (`∑ p = 1`, `p ≪ q`; generalizes `klDiv_iidLaw`, which assumes `q > 0`) |
| Sanity cases | `twoStage_hypotheses_nondegenerate`, `seqLaw_chainRule_nondegenerate`, `absCont_pinsker_nondegenerate`, `readingCheatProb_nondegenerate`, `binaryKL_hypotheses_nondegenerate`, `DifferentialTreatment.klDiv_iidLaw_of_absCont_nondegenerate` | all | Check | sanity check |

## Uses elsewhere

| Statement | Lean names | File | Known or ours | Status |
|---|---|---|---|---|
| `ChainRuleBound`: `L(c ≫ d, π, b₂ ≫ b₁) ≤ L(d, c∘π, b₂) + L(c, π, b₁)` | `BayesianLenses.trueTriple`, `BayesianLenses.approxTriple`, `BayesianLenses.klDiv_triple`, `BayesianLenses.chainRuleBound_of_ne_zero` | `BayesianLenses/ChainRule.lean` | Known (Smithe 2022, chain rule for Bayesian lenses); full-support proof ours | proved for `b₁`, `b₂` of full support |
| `ChainRuleBound` fails without full support (identity channels, fair prior, `b₁` = flip, `b₂` = noisy: `ln 4 > ln (4/3) + 0`) | `BayesianLenses.not_chainRuleBound_flip` | `BayesianLenses/ChainRule.lean` | Ours (counterexample for finite-valued `klDiv`) | counterexample |
| Sanity: the full-support hypotheses hold with a positive loss (`noisy ≫ noisy`, inversions that ignore the observation) | `BayesianLenses.chainRuleBound_ignoreObservation` | `BayesianLenses/ChainRule.lean` | Check | sanity check |
| Influence budget of one influencer: `D(P_c ‖ P_0) = K_I`, so `|H(c) − H(placebo)| ≤ √(K_I/2)`, and `≤ √(Tκ/2)` with a per-turn cost `κ`; a shielded influencer has effect `0` | see `SwarmCollusion/STATUS.md` | `SwarmCollusion/InfluenceBudget.lean` | Known method (Cover & Thomas 2006; Pinsker 1964); swarm theorem ours | proved |

## Verification

See `VERIFICATION_LOG.md` in the repository root, the KL chain rule entry dated 2026-12-11.

## Shared code and bridges

Three bridges in `LeanInterp/Bridges/` use the chain rule. `KLChainDifferentialTreatment.lean`
extends the detection bounds of `DifferentialTreatment` from independent replies to adaptive
audits. `KLChainModelCollapse.lean` computes the divergence between recursive training and fresh
data in the retraining chain of `ModelCollapse`. `KLChainRLForLLM.lean` splits the RLHF penalty
over tokens and writes the Gibbs optimum token by token. See `Bridges/STATUS.md`.
