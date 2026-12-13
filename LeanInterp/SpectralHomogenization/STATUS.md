# Status: spectral homogenization

This folder gives a spectral account of homogenization. It builds on the Homogenization library
(retraining, the default behavior, the mean square deviance and its law of total variance), on
ModelCollapse, on the shared spectral tools in `Common`, and on the tilt bridges. The root module
`LeanInterp/SpectralHomogenization.lean` is imported from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`.

## Summary

Retraining a model on its own outputs is a linear operator. Smoothing a model across prompts is
another. Their spectra separate two symptoms of homogenization that the paper groups together.

**Refitting** draws `M` samples from the model and fits the model to them. Its slow modes are the
low-degree statistics of the profile. The default behavior is the only part that survives
exactly. The order-`d` diversity decays by `∏_{j<d} (1 − j/M)` per round, so higher-order
diversity dies first. Each run becomes peaky, while the average over runs keeps its default.

A **linear filter across prompts** never makes anything peakier. A filter that keeps the prompt
weight keeps the pooled default and the pooled diversity. It moves diversity from between prompts
to within prompts. Its only effect is monoculture: every prompt drifts to one global default.

The **self-consuming chain over prompts** combines the two. The pooled diversity falls by an
exact amount each round, whatever the filter is. The filter decides only whether the peaks are
shared. A mixing filter forms one global norm. Without mixing, local conventions persist.

Peakier normativity needs finite-sample drift or a nonlinear selection, such as a tilt.

This summary states the design. The items table below records what the Lean proves so far.

## How to read

Start with `PromptField.lean`. A **prompt field** is a model across prompts: a weight on prompts
and a response law at each prompt. Its pooled diversity splits as **within** (diversity at single
prompts) plus **between** (disagreement of the per-prompt defaults). The other files read a
dynamics through this split.

* WP-A covers iterated maps on one model: the refit spectrum and selection.
* WP-B covers the self-consuming chain over prompts: drift plus filter.
* WP-C covers linear filters across prompts and kernel learning.

## Items

### WP-A: iterated maps on one model

| Statement | Lean | Status |
|---|---|---|

### WP-B: self-consuming chain over prompts

| Statement | Lean | Status |
|---|---|---|

### WP-C: linear filters and kernel learning

| Statement | Lean | Status |
|---|---|---|
| A prompt field, and its within, between and pooled terms | `PromptField`, `PromptField.within`, `PromptField.between`, `PromptField.pooled`, `PromptField.globalDefault` | definition |
| Pooled equals within plus between | `PromptField.pooled_eq_within_add_between` | proved (from `meanSqDeviance_bind_eq`) |
| Between is nonnegative; within is at most pooled | `PromptField.between_nonneg`, `PromptField.within_le_pooled` | proved |
| A field where within and between are both positive | `PromptField.coinField_split` | proved |
| S2 (a). Filtering a field by a prompt kernel `S`; stationarity `πS = π` | `PromptField.filter`, `PromptField.IsStationaryKernel` | definition |
| S2 (a). A stationary filter keeps the pooled law, the pooled `E[∂²]` and the global default | `PromptField.filter_pooledLaw`, `PromptField.filter_pooled_eq`, `PromptField.filter_globalDefault_eq` | proved |
| S2 (a). Within never falls, between never rises, and the gain in within equals the loss in between | `PromptField.within_le_filter_within`, `PromptField.filter_between_le`, `PromptField.filter_within_sub_eq` | proved |
| S2 (c). A lower bound on every profile entropy survives any filter (positive axis totals) | `PromptField.filter_profileEntropy_ge` | proved |
| S2 (c). The `π`-average concentration `κ = ∑ μᵢ²` never rises under a stationary filter | `PromptField.concentrationAt`, `PromptField.filter_avgConcentration_le` | proved |
| S2 (c). With one-hot axes the `π`-average profile entropy never falls | `PromptField.filter_avgProfileEntropy_ge` | proved |
| Sanity: the averaging kernel erases between; on the coin field within rises to `1/4` | `PromptField.averagingKernel_between`, `PromptField.coinField_averaged` | proved |
| S5 (a). Kernel gradient descent fits mode `k` by `1 − (1 − ηλ_k)^t` | `kernelGD`, `fitFraction`, `kernelGD_mode` | proved |
| S5 (a). The fitted fraction grows with `λ`; it tends to `1` iff `ηλ > 0`; ridgeless descent converges to `f*` minus its projection onto `ker T` | `fitFraction_mono`, `tendsto_fitFraction_iff`, `tendsto_kernelGD` | proved |
| S5 (b). The residual is `diffusionStep T η` applied `t` times; residual and fit factors add to one | `kernelGD_residual`, `residualFactor`, `residualFactor_add_fitFraction`, `inner_diffusionStep_pow` | proved |
| Heat diffusion converges at rate `ρ` when `|1 − ηλ| ≤ ρ` on nonzero eigenvalues | `inner_starProjection_ker`, `norm_diffusionStep_pow_sub_le` | proved |
| Sanity: three modes fitted in order | `fitFraction_three_modes` | proved |
| S13. The Fisher matrix `diag(p) − ppᵀ`; it is symmetric, kills `1`, and its form is the variance | `fisherMatrix`, `fisherMatrix_isHermitian`, `fisherMatrix_mulVec_one`, `fisher_quadratic`, `fisher_quadratic_nonneg` | proved |
| S13 (a). Linearized cross-entropy is kernel gradient descent with kernel `F`, fitted mode by mode; total mass stays zero | `linearCE`, `linearCE_succ`, `linearCE_mode`, `linearCE_sum_eq_zero` | proved |
| S13 (c). Rayleigh bound `uᵀFu ≤ ε‖u‖²` on outputs of probability `≤ ε`; a tail eigenvector is fitted no faster than a mode of eigenvalue `ε` | `fisher_rayleigh_le`, `fisher_tail_fitFraction_le` | proved |
| Sanity: a tail direction at `p = (3/5, 3/10, 1/10)` | `fisher_rayleigh_example` | proved |
| S14. Consensus on a graph (bridge) | see `LeanInterp/Bridges/STATUS.md`, `SpectralHomogenizationConsensus.lean` | proved |

## Hypotheses added

Prompts and responses range over finite types.

## Open

Nothing yet.
