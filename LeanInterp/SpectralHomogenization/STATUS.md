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
| S1. The order-`d` diversity `D_d` and the refit eigenvalue `λ_d = m(m-1)⋯(m-d+1)/m^d = ∏_{j<d}(1 - j/m)` | `orderDiversity`, `refitEigenvalue`, `refitEigenvalue_eq_prod`, `refitEigenvalue_succ` | definition, proved |
| S1(a). One refit round multiplies `D_d` by `λ_d`; `t` rounds by `λ_d^t` | `retrain_orderDiversity`, `retrainExpect_orderDiversity` | proved (coupling over draw positions; needs only `∑ p = 1`) |
| S1. `D_0 = 1`, `D_1 = ∑ p`, `D_d = 0` for `d > n`, `D_2 = GS`, and `d = 2` recovers `retrain_giniSimpson` | `orderDiversity_zero`, `orderDiversity_one`, `orderDiversity_eq_zero_of_lt`, `orderDiversity_two_eq_giniSimpson`, `retrain_giniSimpson_of_orderDiversity` | proved |
| S1(c), corrected. Mixing before each draw: `D_d` of the mixed model is an eigenfunction with eigenvalue `λ_d` | `mixRefit_orderDiversity` | proved |
| S1(c) as stated in the design, `refitStep (mixUniform u) m D_d p = λ_d D_d((1-u)p + u/n)`, is false | `refitStep_mixUniform_orderDiversity_ne` | counterexample (two names, `m = 2`, `u = 1/2`: `7/16` against `1/4`) |
| S1(d). `E D_{d+1}(p_t) / E D_d(p_t) = (1 - d/m)^t D_{d+1}(p₀)/D_d(p₀)` for `d < m`, and it tends to `0` for `1 ≤ d < m` | `orderDiversity_ratio_eq`, `tendsto_orderDiversity_ratio` | proved |
| S1 sanity: uniform model on three names, `m = 3` | `refitSpectrum_hypotheses` | proved |
| S7. Vertex projection `∑ᵢ pᵢ f(δᵢ)`, conserved by refitting | `vertexProjection`, `retrainExpect_vertexProjection` | definition, proved |
| S7. `|E f(p_{k+1}) - ∑ᵢ pᵢ f(δᵢ)| ≤ m C (1 - 1/m)^k GS(p₀)` for `m ≥ 2`, with `|f| ≤ C` on the refit grid | `retrainExpect_sub_vertexProjection_le`, `tendsto_retrainExpect_vertexProjection` | proved |
| S7 corollary. A statistic vanishing at point masses has `|E F(p_{k+1})| ≤ m C (1 - 1/m)^k GS(p₀)` and tends to `0` | `retrainExpect_vanishing_le`, `tendsto_retrainExpect_vanishing` | proved |
| S7 sanity: Gini-Simpson with `m = 2` at the fair pair | `refitProjection_hypotheses` | proved |
| S9. Tilted kernel `A_β = K diag(e^{βr})` and the normalized step `Φ_β(μ) = μA_β/(μA_β 1)`; `Φ^{t+1}(μ) = μA^{t+1}/∑(μA^{t+1})` | `tiltKernel`, `tiltPowerStep`, `powerStep`, `powerStep_iterate` | definition, proved |
| S9(a). Power method: with `vA = ρv`, `∑ v = 1`, `μ = cv + w`, `c ≠ 0` and `‖wA^t‖ ≤ Mθ^t`, `θ < ρ`, the iterates tend to `v` | `tendsto_powerStep`, `tendsto_tiltPowerStep` | proved (simplicity, the eigenvector and the spectral gap are hypotheses: Mathlib has no Perron-Frobenius) |
| S9(a). The decay hypothesis holds for a real diagonalizable remainder with eigenvalues of size at most `θ` | `norm_vecMul_pow_le_of_eigen` | proved (real eigenvalues only) |
| S9(b). Cycle bound `ρ(A) ≥ (∏_c A)^{1/(L+1)}` for nonnegative `A`, with no factor `|S|`; for the tilt `ρ(A_β) ≥ (∏_c K)^{1/(L+1)} e^{β mean_c r}` | `cycleWalk`, `cycleWeight`, `cycleMean`, `prod_walk_le_pow_apply`, `cycleWeight_pow_le_diag`, `ofReal_cycleWeight_rpow_le_spectralRadius`, `cycleWeight_tiltKernel`, `spectralRadius_ge_tiltCycle` | proved (spectral radius of the complexified matrix, through Gelfand's formula) |
| S9 sanity: the three-state kernel gives `ρ(A_β) ≥ (7/10) e^β`; a two-state instance of the power-method hypotheses | `tiltPerron_bestCycle_example`, `powerStep_example` | proved |
| S9(c). Max-plus limit `(1/β) log ρ(A_β) → best cycle mean` | `IsBestCycleMean`, `TiltSpectralRadiusMaxPlus` | open (named Prop) |
| S9(c), lower half. `ρ(A_β)` is finite, `mean_c r + log(∏_c K)/((L+1)β) ≤ (1/β) log ρ(A_β)`, so eventually `(1/β) log ρ(A_β) ≥ mean_c r - ε` for every cycle of positive weight | `spectralRadius_map_ne_top`, `cycleMean_add_le_log_spectralRadius_div`, `tiltSpectralRadius_maxPlus_lower` | proved |
| S10. Log-odds map `f_β(l) = l - β tanh(l/2)`; one deviance tilt on two names is one step of it, and `t` tilts are `f_β^t` | `twoNameTiltMap`, `share_gap_eq_tanh`, `tilt_twoNames_logOdds_eq`, `xenoRefit_iterate_logOdds` | proved (positive shares) |
| S10(a). `f_β(0) = 0` with multiplier `1 - β/2`; balance repels for `β > 4` | `twoNameTiltMap_zero`, `hasDerivAt_twoNameTiltMap_zero`, `one_lt_abs_multiplier` | proved |
| S10(b). For `0 < β < 4`: `|f_β(l)| < |l|` for `l ≠ 0`, and `f_β^t(l₀) → 0` from every start | `abs_twoNameTiltMap_lt`, `tendsto_twoNameTiltMap_zero` | proved |
| S10(b) as stated in the design, "the iterates alternate in sign for `2 < β < 4`", fails far from balance | `twoNameTiltMap_three_ten_pos` | counterexample (`β = 3`, `l = 10`: `f_β(l) > 7`); alternation holds only near balance, not formalized |
| S10(c). For `β > 4` a symmetric period-two orbit `±l*` exists, and `l* > 0` with `f_β(l*) = -l*` is unique | `exists_twoNameTilt_periodTwo`, `twoNameTilt_periodTwo_unique` | proved |
| S10(c). Global attraction of `±l*`, hence uniqueness among all period-two orbits | `TwoNameTiltGlobalAttraction` | open (named Prop; checked numerically for `β ≤ 20`) |
| S10(d). `GS = 2e^l/(1+e^l)^2 = sech²(l/2)/2`; for `β < 0` the increments tend to `|β|`, `l_t` trails `l₀ + |β|t` by a bounded amount, and `GS` of the iterated tilt lies between `c e^{βt}` and `C e^{βt}` | `twoNameGiniSimpson`, `giniSimpson_eq_twoNameGiniSimpson`, `twoNameGiniSimpson_eq_sech`, `tendsto_normativeIncrement`, `normativeTilt_logOdds_rate`, `twoNameGiniSimpson_normative_rate`, `normativeTilt_giniSimpson_rate` | proved (start with `q₀ > q₁ > 0`) |
| S10 sanity: the model `(3/4, 1/4)` with `β = 3`, `β = 5`, `β = -1` | `twoNameTiltMap_hypotheses`, `twoNameTiltNormative_hypotheses` | proved |
| S11. Escort map `σ_r` on vectors, equal to `escortWeight` on distributions, and its derivative | `escortMap`, `escortMap_eq_escortWeight`, `escortDeriv`, `escortDeriv_apply`, `hasFDerivAt_escortMap` | definition, proved |
| S11(i). `Dσ_r(u)h = r(h - mean h)`, so `r` times the identity on sum-zero directions | `escortDeriv_uniform_apply`, `escortDeriv_uniform_of_sum_zero`, `hasFDerivAt_escortMap_uniform` | proved |
| S11(ii). Filter-then-sharpen `G_r(p)(x) = σ_r((Sp)(x))`; at the flat state `DG_r H = r·SH` on mass-keeping `H`, and `φ ⊗ v` has eigenvalue `rμ` when `Sφ = μφ` | `vecFilter`, `sharpenFilter`, `vecFilterCLM`, `flatField`, `hasFDerivAt_sharpenFilter_flat`, `sharpenFilter_deriv_flat_apply`, `sharpenFilter_linearization_eigen` | proved (any row-stochastic `S`; no reversibility needed for the eigenvector statement) |
| S11(iii). The consensus mode has eigenvalue `r`, no mass-keeping direction grows faster in sup norm, and the flat state is linearly unstable iff `r > 1` | `sharpenFilter_consensus_eigen`, `norm_sharpenFilter_deriv_flat_le`, `sharpenFilter_flat_unstable_iff` | proved (nonnegative row-stochastic `S`, `r > 0`, two responses) |
| S11(iv). Point masses are fixed by `σ_r`, and for `r > 1` the derivative there is `0` | `escortMap_single`, `escortMap_pointMass_superattracting` | proved |
| S11 sanity: lazy two-prompt kernel with `r = 3/2` | `escortLinearization_hypotheses` | proved |
| S1(b). Triangular form on monomials; eigenvalue-`1` functions are affine for `m ≥ 2` | `RetrainMonomialTriangular` | open (named Prop) |
| S1(c). Mixing after the draw is triangular on `D_0, …, D_d` with diagonal `(1-u)^d λ_d` | `MixRefitOrderDiversityTriangular` | open (named Prop; `d = 2` is `mixRound_giniSimpson`) |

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
| S5 (c). A kernel with a Mercer expansion; kernel ridge regression on `n` prompts; learnability `Lₖ = ⟪φₖ, A φₖ⟫_μ` | `MercerKernel`, `MercerKernel.gram`, `MercerKernel.predict`, `MercerKernel.eigenlearning` | definition |
| S5 (c). `Lₖ = λₖ ψₖᵀ (K_SS + δI)⁻¹ ψₖ` and `Lₖ ∈ [0, 1]` | `MercerKernel.eigenlearning_eq`, `MercerKernel.eigenlearning_mem_Icc` | proved (eigenvalues `≥ 0`, `δ ≥ 0`, Gram matrix invertible) |
| S5 (c). `∑ Lₖ = tr((K_SS + δI)⁻¹ K_SS) ≤ n`; `= n` at `δ = 0`; `< n` for `δ > 0` | `MercerKernel.sum_eigenlearning_eq_trace`, `MercerKernel.sum_eigenlearning_le`, `MercerKernel.sum_eigenlearning_eq_card`, `MercerKernel.sum_eigenlearning_lt` | proved |
| S5 (c). Ridge bound `Lₖ ≤ λₖ ‖ψₖ‖² / δ`; at most `n/τ` modes have `Lₖ ≥ τ` | `MercerKernel.eigenlearning_le_ridge`, `MercerKernel.card_learned_modes_le` | proved |
| Sanity: two prompts, two modes, one training prompt: `L = (1/2, 1/4)` | `twoPointKernel`, `twoPointKernel_eigenlearning` | proved |
| S6 (b). Stochastic matrices; the mean recursion `m ↦ S((1 − α) m + α q)` and its limit `α (I − (1 − α)S)⁻¹ S q` | `IsStochastic`, `freshDataStep`, `freshDataLimit`, `isUnit_one_sub_smul` | definition; invertibility proved |
| S6 (b). The limit is a fixed point and the mean converges to it from every start (`0 < α ≤ 1`) | `freshDataStep_fixedPoint`, `freshDataStep_sub_limit`, `tendsto_freshData` | proved, for the mean recursion (the step from the sampled chain to its mean is the unbiasedness `retrain_mean`) |
| S6 (b). On a left eigenvector with eigenvalue `s` the limit keeps `G_α(s) = αs/(1 − (1 − α)s)` of the data; `πS = π` gives `πp* = πq` | `resolventGain`, `freshData_modewise`, `freshData_globalDefault` | proved |
| S6 (b). `G_α ∈ [0, 1]`, nondecreasing, `= 1` iff `s = 1` | `resolventGain_mem_Icc`, `resolventGain_mono`, `resolventGain_eq_one_iff` | proved |
| S6 (b). A generating function `F(P)` of a stochastic `P` is stochastic and acts on eigenvectors by `F(λ)` | `isStochastic_aeval`, `vecMul_aeval_of_eigen`, `vecMul_pow_of_eigen` | proved |
| Sanity: the lazy swap with `α = 1/2` keeps a third of the contrast | `lazySwap`, `lazySwap_sanity` | proved |
| S12 (a). The escort `aᵐ/∑aᵐ` is the tilt of the uniform law by `log a`; participation ratio and exp-entropy of `aᵐ` are nonincreasing on `m ≥ 0` | `spectralEscort`, `spectralEscort_eq`, `energyParticipationRatio`, `participationRatio_pow_antitone`, `expEntropy_pow_antitone` | proved (entries of `a` positive) |
| S12 (a). Both tend to the number of top modes | `topCount`, `tendsto_spectralEscort`, `tendsto_participationRatio_pow`, `tendsto_expEntropy_pow` | proved |
| S12 (b). The count `N_δ(t)` is nonincreasing and eventually the number of modes with `sₖ = 1`; generating-function filters have eigenvalues in `[0, 1]` | `retainedCount`, `retainedCount_antitone`, `eventually_retainedCount_eq`, `eval_mem_Icc_of_pgf` | proved for eigenvalues in `[0, 1]`; the link to the number of components and the limit of the normalized field are not formalized |
| S12 (c). The participation ratio of field energies `(1, 100)·(1, 1/4)ᵗ` rises then falls | `dampedEnergies`, `participationRatio_not_monotone_example` | counterexample |
| Sanity: the spectrum `(1/2, 1)` has participation ratio `2` then `9/5` | `participationRatio_pow_sanity` | proved |

## Hypotheses added

Prompts and responses range over finite types.

### WP-A

* Refitting is pure multinomial resampling of `m` draws, refit to the empirical law
  (`retrainStep`). The order-`d` identity needs only total mass `1`.
* The vertex projection bound takes `|f| ≤ C` on the refit grid of `m` draws, which contains
  the vertices, and `m ≥ 2`.
* The power method takes the dominant left eigenvector, its eigenvalue `ρ > 0` and the decay
  `‖wA^t‖ ≤ Mθ^t` with `θ < ρ` as hypotheses, because Mathlib has no Perron-Frobenius theorem.
  The discharge lemma covers real diagonalizable remainders only.
* The spectral radius is Mathlib's `spectralRadius ℂ` of the matrix mapped into `ℂ`.
* The two-name results take positive shares; the normative rate takes `q₀ > q₁`.
* The escort linearization is at the flat state and at point masses only. The instability
  statement uses the sup norm and a nonnegative row-stochastic filter.

## Open

Nothing yet.

### WP-A

* `RetrainMonomialTriangular` (S1(b)): the refit operator is triangular on monomials, so its
  spectrum on degree `≤ d` is `{λ_0, …, λ_d}` and its eigenvalue-`1` functions are affine.
* `MixRefitOrderDiversityTriangular` (S1(c)): with mixing after the draw, `D_d` goes to
  `(1-u)^d λ_d D_d` plus lower orders. The design stated `refitStep (mixUniform u) m D_d p =
  λ_d D_d((1-u)p + u/n)`, which is false (`refitStep_mixUniform_orderDiversity_ne`). The true
  eigenfunction statement is for mixing before the draw (`mixRefit_orderDiversity`).
* `TwoNameTiltGlobalAttraction` (S10(c)): every `l₀ ≠ 0` is attracted to `±l*` for `β > 4`.
  Checked numerically for `β ≤ 20`. The design's claim that iterates alternate in sign for
  `2 < β < 4` holds only near balance (`twoNameTiltMap_three_ten_pos`).
* `TiltSpectralRadiusMaxPlus` (S9(c)): `(1/β) log ρ(A_β)` tends to the best cycle mean. The
  lower half is proved (`tiltSpectralRadius_maxPlus_lower`); the upper bound is open.
* Not formalized: the multiplier of the period-two orbit tending to `1` (S10(c)), the sign
  alternation near balance for `2 < β < 4` (S10(b)), the Perron vector limit `v_β → δ_{x*}` and
  its failure off the best cycle (S9(c)), and the reversible eigenbasis form of S11(ii).
