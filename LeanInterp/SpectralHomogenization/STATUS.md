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

Tags: **Known** means a published result, with its source; **Ours** means our transport of a
known result to this setting, our exact finite form, or a construction or counterexample made
here; **check** marks a sanity instance. Citations are by author and year.

### WP-A: iterated maps on one model

| Statement | Lean | Tag | Status |
|---|---|---|---|
| S1. The order-`d` diversity `D_d` and the refit eigenvalue `λ_d = m(m-1)⋯(m-d+1)/m^d = ∏_{j<d}(1 - j/m)` | `orderDiversity`, `refitEigenvalue`, `refitEigenvalue_eq_prod`, `refitEigenvalue_succ` | Known (Wright-Fisher eigenvalues; Feller 1951; Kimura 1955; Ewens 2004) | definition, proved |
| S1(a). One refit round multiplies `D_d` by `λ_d`; `t` rounds by `λ_d^t` | `retrain_orderDiversity`, `retrainExpect_orderDiversity` | Known (Wright-Fisher eigenvalues; Feller 1951; Kimura 1955; Ewens 2004); coupling proof ours | proved (coupling over draw positions; needs only `∑ p = 1`) |
| S1. `D_0 = 1`, `D_1 = ∑ p`, `D_d = 0` for `d > n`, `D_2 = GS`, and `d = 2` recovers `retrain_giniSimpson` | `orderDiversity_zero`, `orderDiversity_one`, `orderDiversity_eq_zero_of_lt`, `orderDiversity_two_eq_giniSimpson`, `retrain_giniSimpson_of_orderDiversity` | Known (heterozygosity decay; Ewens 2004) | proved |
| S1(c), corrected. Mixing before each draw: `D_d` of the mixed model is an eigenfunction with eigenvalue `λ_d` | `mixRefit_orderDiversity` | Ours (corollary of S1(a) at the mixed model) | proved (this is `retrain_orderDiversity` at the mixed model; it replaces the design's S1(c) rather than proving it) |
| S1(c) as stated in the design, `refitStep (mixUniform u) m D_d p = λ_d D_d((1-u)p + u/n)`, is false | `refitStep_mixUniform_orderDiversity_ne` | Ours (counterexample) | counterexample (two names, `m = 2`, `u = 1/2`: `7/16` against `1/4`) |
| S1(d). `E D_{d+1}(p_t) / E D_d(p_t) = (1 - d/m)^t D_{d+1}(p₀)/D_d(p₀)` for `d < m`, and it tends to `0` for `1 ≤ d < m` | `orderDiversity_ratio_eq`, `tendsto_orderDiversity_ratio` | Ours (corollary of S1(a)) | proved |
| S1 sanity: uniform model on three names, `m = 3` | `refitSpectrum_hypotheses` | check | proved |
| S7. Vertex projection `∑ᵢ pᵢ f(δᵢ)`, conserved by refitting | `vertexProjection`, `retrainExpect_vertexProjection` | Known (neutral shares are martingales; Ewens 2004) | definition, proved |
| S7. `|E f(p_{k+1}) - ∑ᵢ pᵢ f(δᵢ)| ≤ m C (1 - 1/m)^k GS(p₀)` for `m ≥ 2`, with `|f| ≤ C` on the refit grid | `retrainExpect_sub_vertexProjection_le`, `tendsto_retrainExpect_vertexProjection` | Ours (explicit bound); the limit is known (fixation chance equals the share; Kimura 1962; Ewens 2004) | proved |
| S7 corollary. A statistic vanishing at point masses has `|E F(p_{k+1})| ≤ m C (1 - 1/m)^k GS(p₀)` and tends to `0` | `retrainExpect_vanishing_le`, `tendsto_retrainExpect_vanishing` | Ours (corollary) | proved |
| S7 sanity: Gini-Simpson with `m = 2` at the fair pair | `refitProjection_hypotheses` | check | proved |
| S9. Tilted kernel `A_β = K diag(e^{βr})` and the normalized step `Φ_β(μ) = μA_β/(μA_β 1)`; `Φ^{t+1}(μ) = μA^{t+1}/∑(μA^{t+1})` | `tiltKernel`, `tiltPowerStep`, `powerStep`, `powerStep_iterate` | Known (power method) | definition, proved |
| S9(a). Power method: with `vA = ρv`, `∑ v = 1`, `μ = cv + w`, `c ≠ 0` and `‖wA^t‖ ≤ Mθ^t`, `θ < ρ`, the iterates tend to `v` | `tendsto_powerStep`, `tendsto_tiltPowerStep` | Known (power method; von Mises and Pollaczek-Geiringer 1929) | conditional: proved with the dominant eigenvector, its simplicity and the spectral gap assumed as hypotheses (Mathlib has no Perron-Frobenius theorem); nothing here shows that a tilted kernel meets them |
| S9(a). The decay hypothesis holds for a real diagonalizable remainder with eigenvalues of size at most `θ` | `norm_vecMul_pow_le_of_eigen` | Known (elementary) | proved (real eigenvalues only) |
| S9(b). Cycle bound `ρ(A) ≥ (∏_c A)^{1/(L+1)}` for nonnegative `A`, with no factor `|S|`; for the tilt `ρ(A_β) ≥ (∏_c K)^{1/(L+1)} e^{β mean_c r}` | `cycleWalk`, `cycleWeight`, `cycleMean`, `prod_walk_le_pow_apply`, `cycleWeight_pow_le_diag`, `ofReal_cycleWeight_rpow_le_spectralRadius`, `cycleWeight_tiltKernel`, `spectralRadius_ge_tiltCycle` | Known (elementary cycle bound on the spectral radius); proof by Gelfand's formula ours | proved (spectral radius of the complexified matrix, through Gelfand's formula) |
| S9 sanity: the three-state kernel gives `ρ(A_β) ≥ (7/10) e^β`; on a two-state kernel every hypothesis of `tendsto_powerStep` holds and the iterates from `(1, 0)` tend to `(1/2, 1/2)` | `tiltPerron_bestCycle_example`, `powerStep_example`, `powerStep_example_tendsto` | check | proved |
| S9(c). Max-plus limit `(1/β) log ρ(A_β) → best cycle mean` | `IsBestCycleMean`, `TiltSpectralRadiusMaxPlus` | Known (Friedland 1986) | open (named Prop) |
| S9(c), lower half. `ρ(A_β)` is finite, `mean_c r + log(∏_c K)/((L+1)β) ≤ (1/β) log ρ(A_β)`, so eventually `(1/β) log ρ(A_β) ≥ mean_c r - ε` for every cycle of positive weight | `spectralRadius_map_ne_top`, `cycleMean_add_le_log_spectralRadius_div`, `tiltSpectralRadius_maxPlus_lower` | Known (Friedland 1986) | proved |
| S10. Log-odds map `f_β(l) = l - β tanh(l/2)`; one deviance tilt on two names is one step of it, and `t` tilts are `f_β^t` | `twoNameTiltMap`, `share_gap_eq_tanh`, `tilt_twoNames_logOdds_eq`, `xenoRefit_iterate_logOdds` | Ours (transport of the deviance tilt) | proved (positive shares) |
| S10(a). `f_β(0) = 0` with multiplier `1 - β/2`; balance repels for `β > 4` | `twoNameTiltMap_zero`, `hasDerivAt_twoNameTiltMap_zero`, `one_lt_abs_multiplier` | Ours (elementary) | proved |
| S10(b). For `0 < β < 4`: `|f_β(l)| < |l|` for `l ≠ 0`, and `f_β^t(l₀) → 0` from every start | `abs_twoNameTiltMap_lt`, `tendsto_twoNameTiltMap_zero` | Ours | proved |
| S10(b) as stated in the design, "the iterates alternate in sign for `2 < β < 4`", fails far from balance | `twoNameTiltMap_three_ten_pos` | Ours (counterexample) | counterexample (`β = 3`, `l = 10`: `f_β(l) > 7`); alternation holds only near balance, not formalized |
| S10(c). For `β > 4` a symmetric period-two orbit `±l*` exists, and `l* > 0` with `f_β(l*) = -l*` is unique | `exists_twoNameTilt_periodTwo`, `twoNameTilt_periodTwo_unique` | Ours | proved (existence, and uniqueness among symmetric orbits only); that a model flips between two peaked states is conditional on the open `TwoNameTiltGlobalAttraction` |
| S10(c) as stated in the design, "every `l₀ ≠ 0` is attracted to `±l*` for `β > 4`", is false: for `β > 2` some `l₁ > 0` has `f_β(l₁) = 0`, and its orbit stays at balance | `exists_twoNameTiltMap_eq_zero`, `exists_twoNameTilt_orbit_to_balance`, `not_twoNameTilt_attraction_of_ne_zero` | Ours (counterexample) | counterexample (`β = 5`, `l₁ ≈ 4.928`) |
| S10(c), restated. Global attraction of `±l*` from every start whose orbit never reaches balance | `TwoNameTiltGlobalAttraction` | Ours | open (named Prop; checked numerically for `4.05 ≤ β ≤ 20`) |
| S10(d). `GS = 2e^l/(1+e^l)^2 = sech²(l/2)/2`; for `β < 0` the increments tend to `|β|`, `l_t` trails `l₀ + |β|t` by a bounded amount, and `GS` of the iterated tilt lies between `c e^{βt}` and `C e^{βt}` | `twoNameGiniSimpson`, `giniSimpson_eq_twoNameGiniSimpson`, `twoNameGiniSimpson_eq_sech`, `tendsto_normativeIncrement`, `normativeTilt_logOdds_rate`, `twoNameGiniSimpson_normative_rate`, `normativeTilt_giniSimpson_rate` | Ours | proved (start with `q₀ > q₁ > 0`) |
| S10 sanity: the model `(3/4, 1/4)` with `β = 3`, `β = 5`, `β = -1` | `twoNameTiltMap_hypotheses`, `twoNameTiltNormative_hypotheses` | check | proved |
| S11. Escort map `σ_r` on vectors, equal to `escortWeight` on distributions, and its derivative | `escortMap`, `escortMap_eq_escortWeight`, `escortDeriv`, `escortDeriv_apply`, `hasFDerivAt_escortMap` | Known (escort distributions; Beck and Schlögl 1993) | definition, proved |
| S11(i). `Dσ_r(u)h = r(h - mean h)`, so `r` times the identity on sum-zero directions | `escortDeriv_uniform_apply`, `escortDeriv_uniform_of_sum_zero`, `hasFDerivAt_escortMap_uniform` | Ours (elementary) | proved |
| S11(ii). Filter-then-sharpen `G_r(p)(x) = σ_r((Sp)(x))`; at the flat state `DG_r H = r·SH` on mass-keeping `H`, and `φ ⊗ v` has eigenvalue `rμ` when `Sφ = μφ` | `vecFilter`, `sharpenFilter`, `vecFilterCLM`, `flatField`, `hasFDerivAt_sharpenFilter_flat`, `sharpenFilter_deriv_flat_apply`, `sharpenFilter_linearization_eigen` | Ours | proved (any row-stochastic `S`; no reversibility needed for the eigenvector statement) |
| S11(iii). The consensus mode has eigenvalue `r`, no mass-keeping direction grows faster in sup norm, and the flat state is linearly unstable iff `r > 1` | `sharpenFilter_consensus_eigen`, `norm_sharpenFilter_deriv_flat_le`, `sharpenFilter_flat_unstable_iff` | Ours (elementary) | proved (nonnegative row-stochastic `S`, `r > 0`, two responses) |
| S11(iv). Point masses are fixed by `σ_r`, and for `r > 1` the derivative there is `0` | `escortMap_single`, `escortMap_pointMass_superattracting` | Ours (elementary) | proved |
| S11 sanity: lazy two-prompt kernel with `r = 3/2` | `escortLinearization_hypotheses` | check | proved |
| S1(b), eigenvalue `1`. For `m ≥ 2`, one round fixes `f` on the simplex iff `f(p) = ∑ᵢ pᵢ cᵢ`: the eigenvalue-`1` eigenfunctions are exactly the affine functions of the default | `retrainExpect_of_fixed`, `eq_vertexProjection_of_retrain_fixed`, `retrain_fixed_iff_affine`, `retrain_fixed_iff_affine_sanity` | Known (harmonic functions of the neutral Wright-Fisher chain; Feller 1951; Ewens 2004); two-line corollary of S7 | proved (sanity: the share of one name is fixed, Gini-Simpson is not) |
| S1(b). Triangular form on monomials | `RetrainMonomialTriangular` | Known (Wright-Fisher eigenvalues; Feller 1951; Kimura 1955; Ewens 2004) | open (named Prop) |
| S1(c). Mixing after the draw is triangular on `D_0, …, D_d` with diagonal `(1-u)^d λ_d` | `MixRefitOrderDiversityTriangular` | Ours (target) | open (named Prop; `d = 2` is `mixRound_giniSimpson`) |

### WP-B: self-consuming chain over prompts

| Statement | Lean | Tag | Status |
|---|---|---|---|
| The chain over prompts: product sample weights, refit then filter, one round as a linear map, `k` rounds | `IsPromptState`, `promptSampleWeight`, `promptRefit`, `promptStep`, `promptExpect`, `promptExpect_succ` | Ours (model) | definition |
| Independence across prompts as moment identities; first two moments of a linear statistic of one refit | `promptSample_eval`, `promptSample_sum_eval`, `promptSample_eval_two`, `promptSample_sq_sum`, `retrain_linear_mean`, `retrain_linear_sq` | Known (multinomial moments) | proved |
| Monotonicity and congruence of `k`-round expectations on prompt states | `promptRefit_isPromptState`, `promptExpect_mono`, `promptExpect_congr`, `promptExpect_of_harmonic` | Ours (machinery) | proved |
| S3 (a). `E[p_{t+1} \| p_t] = S p_t`; the pooled law and the global default are martingales | `promptStep_mean`, `promptStep_pooledProfile`, `promptExpect_pooledProfile`, `promptExpect_stateGlobalDefault` | Known (neutral drift is a martingale; Ewens 2004); transport ours | proved |
| A prompt state as a `PromptField`: its global default, pooled and within terms | `promptField`, `globalDefault_promptField`, `pooled_promptField`, `within_promptField` | Ours (bridge) | proved |
| `E[∂²]` of a law as a formula; it is `meanSqDeviance`; under the name axes it is `GS / n`; it is concave | `profileMeanSqDeviance`, `meanSqDeviance_eq_profile`, `profileMeanSqDeviance_nameAxes`, `wsum_profileMeanSqDeviance_le` | Ours | proved |
| S3 (b). Pooled drift law for every `B`: `E[V̄_{t+1} \| p_t] = V̄_t − (1/M) ∑ₓ π(x)² V_t(x)`, using only `πS = π` | `promptStep_pooledScoreVariance`, `promptStep_pooledMeanSqDeviance` | Ours (general characterization); the one-hot case is known (Malécot 1948; Nagylaki 1982) | proved |
| S3 (b). One-hot corollary for the Gini-Simpson index | `promptStep_pooledGiniSimpson` | Known (Malécot 1948) | proved |
| S3 (b). The budget `E V̄_T = V̄_0 − (1/M) ∑_{t<T} E[∑ₓ π(x)² V_t(x)]`, and `E V̄_T ≤ V̄_0` | `promptExpect_pooledMeanSqDeviance`, `promptExpect_pooledMeanSqDeviance_le` | Ours (corollary) | proved |
| Sanity: lazy filter, two fair prompts, `M = 2`: `E GS(p̄₁) = 3/8 < 1/2` | `pooledGiniSimpson_lazyPair` | check | proved |
| S3 (c). Disagreement matrix and Malécot operator `L_M(H) = S(H − M⁻¹ Diag H)Sᵀ` | `disagreement`, `malecotOp`, `malecotOp_apply` | Known (Malécot 1948) | definition |
| S3 (c). One round and `k` rounds: `E h_k = L_M^k h₀` exactly; `E GS(p̄_k) = πᵀ (L_M^k h₀) π` | `promptSample_inner`, `promptStep_disagreement`, `promptExpect_disagreement`, `giniSimpson_pooledProfile`, `promptExpect_pooledGiniSimpson`, `promptExpect_giniSimpson_prompt` | Known (Malécot 1948) | proved |
| S4 (a). Lower bracket `E V̄_{t+1} ≥ (1 − π_max/M) E V̄_t` for all `t`; iterated with `π_max ≤ M` | `driftTerm_le`, `pooled_lower_bracket`, `pooled_lower_bound` | Ours (bracket); effective size is known (Wright 1931; Nagylaki 1982) | proved |
| S4 (b). Doeblin `S(x,u) ≥ επ(u)`: `E V̄_{t+1} ≤ (1 − ε∑π²/M) E V̄_t` for `t ≥ 1`; `E V̄_t ≤ (1 − ε∑π²/M)^{t−1} V̄₀`; `E V̄_t → 0` when `ε > 0` | `doeblin_le_promptRefit`, `pooled_upper_bracket_of_doeblin`, `doeblin_rate_mem`, `pooled_upper_bound_of_doeblin`, `tendsto_pooled_zero_of_doeblin` | Ours (bracket, under Doeblin's condition) | proved |
| S4 (b). Complete mixing with uniform `π`: `E V̄_{t+1} = (1 − 1/(dM)) E V̄_t` for `t ≥ 1` | `completeMixing`, `completeMixing_pooled_step` | Known (panmictic effective size; Wright 1931) | proved |
| Sanity: the lazy filter is Doeblin with `ε = 1/2`; opposite prompts have pooled diversity `1/4` and it tends to `0` | `lazyPair_doeblin_hypotheses`, `tendsto_pooled_lazyPair` | check | proved |
| S4 (c). `S = I`: `E GS(p_k(x)) = (1 − 1/M)^k GS(p₀(x))`; `E GS(p̄_k) → ∑_{x≠x'} π(x)π(x') h₀(x,x')` | `malecotOp_one_pow_apply`, `separate_fixation_prompt`, `separate_fixation_pooled`, `separate_fixation_pooled_limit` | Known (isolated demes drift apart; Wright 1931) | proved |
| Sanity: two opposite prompts keep the pooled limit `1/2` | `oppositeState_separate_limit` | check | proved |
| S4 (c). With `π ≥ 0`, the limit is positive when two distinct prompts of positive weight start with `h₀(x,x') > 0`; disagreement is nonnegative | `disagreement_nonneg`, `separate_limit_pos` | Ours (elementary) | proved |
| Sanity: the opposite prompts meet the hypotheses of `separate_limit_pos` | `oppositeState_separate_limit_pos` | check | proved |
| S4 (d). Reducible block-diagonal `S` with primitive blocks: limit through class defaults | `ReducibleClassLimit` | Ours (target) | open |
| S4 (e). The swap filter is row-stochastic, stationary, periodic and not Doeblin; it keeps `E GS(p̄_k) ≥ h₀(0,1)/2`; from opposite prompts `E GS(p̄_k) ≥ 1/2` and does not tend to `0` | `swapFilter`, `swapFilter_rowStochastic`, `swapFilter_stationary`, `swapFilter_mul_self`, `swapFilter_not_doeblin`, `malecotOp_swap_pow_offDiag`, `swap_pooled_ge`, `swap_pooled_persists` | Ours | proved |
| S4 (e). The swap filter is irreducible: each pair `(x, u)` has some `k ≥ 1` with `S^k(x,u) > 0` | `swapFilter_irreducible` | Ours | proved |
| S4 (f) and S8 (c). Exchangeable `S = aI + (1−a)J/d`: (within, between) evolves by the exact `2×2` matrix, on any matrix and for the chain | `exchangeableFilter`, `matrixWithin`, `matrixBetween`, `exchangeable_within_between_matrix`, `withinGiniSimpson`, `exchangeable_chain_within_between` | Known in substance (island model; Wright 1931); exact matrix ours | proved |
| S4 (f). Spectra at `a = 0` (`1 − 1/(dM)` and `0`) and at `a = 1` (`1` and `1 − 1/M`) | `exchangeableMatrix`, `exchangeableMatrix_zero_eigen`, `exchangeableMatrix_one_eigen` | Ours (elementary) | proved |
| S8 (a). Pooled functional `⟨ππᵀ, L_M H⟩ = ⟨ππᵀ, H⟩ − M⁻¹ ∑ π(u)² H(u,u)` | `pooled_sandwich`, `malecot_pooled` | Ours (identity) | proved |
| S8 (b). `L_M = S·Sᵀ − M⁻¹ S Diag(·) Sᵀ`; `S·Sᵀ` is `S ⊗ S` on `vec H`; products of eigenpairs are eigenpairs; `J` fixed, `ππᵀ` a left eigenvector | `malecotOp_eq_sub`, `malecot_infinite_kron`, `malecot_infinite_eigen`, `malecot_infinite_ones`, `pooled_sandwich` | Known (linear algebra of Kronecker products) | proved |
| S8 (d). `φ1ᵀ − 1φᵀ` is an exact eigenvector of `L_M` with eigenvalue `λ` for every `M`; no disagreement matrix takes it | `antisymmMatrix`, `malecot_antisymm_eigen`, `antisymmMatrix_eq_disagreement`, `lazyPair_antisymm_eigen` | Ours | proved |
| S8 (d). Top eigenvalue on symmetric matrices is `1 − ∑π²/M + O(M⁻²)` | `MalecotTopEigenvalue` | Ours (target) | open (numerically supported) |
| The chain's matrix filter is the field filter: `πS = π` is `IsStationaryKernel` of the row kernel; filtering the field of `p` gives the field of `S p` | `smoothState`, `rowKernel`, `isStationaryKernel_rowKernel_iff`, `promptField_filter`, `lazyPair_rowKernel_stationary` | Ours (bridge) | proved |

### WP-C: linear filters and kernel learning

| Statement | Lean | Tag | Status |
|---|---|---|---|
| A prompt field, and its within, between and pooled terms | `PromptField`, `PromptField.within`, `PromptField.between`, `PromptField.pooled`, `PromptField.globalDefault` | Ours (model) | definition |
| Pooled equals within plus between | `PromptField.pooled_eq_within_add_between` | Known (law of total variance; Nei 1973) | proved (from `meanSqDeviance_bind_eq`) |
| Between is nonnegative; within is at most pooled | `PromptField.between_nonneg`, `PromptField.within_le_pooled` | Known (elementary) | proved |
| A field where within and between are both positive | `PromptField.coinField_split` | check | proved |
| S2 (a). Filtering a field by a prompt kernel `S`; stationarity `πS = π` | `PromptField.filter`, `PromptField.IsStationaryKernel` | Ours (model) | definition |
| S2 (a). A stationary filter keeps the pooled law, the pooled `E[∂²]` and the global default | `PromptField.filter_pooledLaw`, `PromptField.filter_pooled_eq`, `PromptField.filter_globalDefault_eq` | Ours (elementary) | proved |
| S2 (a). Within never falls, between never rises, and the gain in within equals the loss in between | `PromptField.within_le_filter_within`, `PromptField.filter_between_le`, `PromptField.filter_within_sub_eq` | Ours (transport of the law of total variance) | proved |
| S2 (c). A lower bound on every profile entropy survives any filter (positive axis totals) | `PromptField.filter_profileEntropy_ge` | Ours | proved |
| S2 (c). The `π`-average concentration `κ = ∑ μᵢ²` never rises under a stationary filter | `PromptField.concentrationAt`, `PromptField.filter_avgConcentration_le` | Ours (Jensen's inequality) | proved |
| S2 (c). With one-hot axes the `π`-average profile entropy never falls | `PromptField.filter_avgProfileEntropy_ge` | Ours (concavity of entropy) | proved |
| Sanity: the averaging kernel erases between; on the coin field within rises to `1/4` | `PromptField.averagingKernel_between`, `PromptField.coinField_averaged` | check | proved |
| S5 (a). Kernel gradient descent fits mode `k` by `1 − (1 − ηλ_k)^t` | `kernelGD`, `fitFraction`, `kernelGD_mode` | Known (spectral bias; Jacot et al. 2018; Rahaman et al. 2019) | proved |
| S5 (a). The fitted fraction grows with `λ`; it tends to `1` iff `ηλ > 0`; ridgeless descent converges to `f*` minus its projection onto `ker T` | `fitFraction_mono`, `tendsto_fitFraction_iff`, `tendsto_kernelGD` | Known (Jacot et al. 2018) | proved |
| S5 (b). The residual is `diffusionStep T η` applied `t` times; residual and fit factors add to one | `kernelGD_residual`, `residualFactor`, `residualFactor_add_fitFraction`, `inner_diffusionStep_pow` | Known (elementary) | proved |
| Heat diffusion converges at rate `ρ` when `|1 − ηλ| ≤ ρ` on nonzero eigenvalues | `inner_starProjection_ker`, `norm_diffusionStep_pow_sub_le` | Known (elementary) | proved |
| Sanity: three modes fitted in order | `fitFraction_three_modes` | check | proved |
| S13. The Fisher matrix `diag(p) − ppᵀ`; it is symmetric, kills `1`, and its form is the variance | `fisherMatrix`, `fisherMatrix_isHermitian`, `fisherMatrix_mulVec_one`, `fisher_quadratic`, `fisher_quadratic_nonneg` | Known (Fisher information of the softmax) | proved |
| S13 (a). Linearized cross-entropy is kernel gradient descent with kernel `F`, fitted mode by mode; total mass stays zero | `linearCE`, `linearCE_succ`, `linearCE_mode`, `linearCE_sum_eq_zero` | Ours (transport of kernel gradient descent) | proved |
| S13 (c). Rayleigh bound `uᵀFu ≤ ε‖u‖²` on outputs of probability `≤ ε`; a tail eigenvector is fitted no faster than a mode of eigenvalue `ε` | `fisher_rayleigh_le`, `fisher_tail_fitFraction_le` | Ours | proved |
| Sanity: a tail direction at `p = (3/5, 3/10, 1/10)` | `fisher_rayleigh_example` | check | proved |
| S14. Consensus on a graph (bridge) | see `LeanInterp/Bridges/STATUS.md`, `SpectralHomogenizationConsensus.lean` | see Bridges | proved |
| S5 (c). A kernel with a Mercer expansion; kernel ridge regression on `n` prompts; learnability `Lₖ = ⟪φₖ, A φₖ⟫_μ` | `MercerKernel`, `MercerKernel.gram`, `MercerKernel.predict`, `MercerKernel.eigenlearning` | Known (Simon et al. 2021) | definition |
| S5 (c). `Lₖ = λₖ ψₖᵀ (K_SS + δI)⁻¹ ψₖ` and `Lₖ ∈ [0, 1]` | `MercerKernel.eigenlearning_eq`, `MercerKernel.eigenlearning_mem_Icc` | Known (Simon et al. 2021) | proved (eigenvalues `≥ 0`, `δ ≥ 0`, Gram matrix invertible) |
| S5 (c). `∑ Lₖ = tr((K_SS + δI)⁻¹ K_SS) ≤ n`; `= n` at `δ = 0`; `< n` for `δ > 0` | `MercerKernel.sum_eigenlearning_eq_trace`, `MercerKernel.sum_eigenlearning_le`, `MercerKernel.sum_eigenlearning_eq_card`, `MercerKernel.sum_eigenlearning_lt` | Known (Simon et al. 2021) | proved |
| S5 (c). Ridge bound `Lₖ ≤ λₖ ‖ψₖ‖² / δ`; at most `n/τ` modes have `Lₖ ≥ τ` | `MercerKernel.eigenlearning_le_ridge`, `MercerKernel.card_learned_modes_le` | Ours (elementary) | proved |
| Sanity: two prompts, two modes, one training prompt: `L = (1/2, 1/4)` | `twoPointKernel`, `twoPointKernel_eigenlearning` | check | proved |
| S6 (b). Stochastic matrices; the mean recursion `m ↦ S((1 − α) m + α q)` and its limit `α (I − (1 − α)S)⁻¹ S q` | `IsStochastic`, `freshDataStep`, `freshDataLimit`, `isUnit_one_sub_smul` | Ours (model) | definition; invertibility proved |
| S6 (b). The limit is a fixed point and the mean converges to it from every start (`0 < α ≤ 1`) | `freshDataStep_fixedPoint`, `freshDataStep_sub_limit`, `tendsto_freshData` | Known (contraction; elementary) | proved, for the mean recursion (the step from the sampled chain to its mean is the unbiasedness `retrain_mean`) |
| S6 (b). On a left eigenvector with eigenvalue `s` the limit keeps `G_α(s) = αs/(1 − (1 − α)s)` of the data; `πS = π` gives `πp* = πq` | `resolventGain`, `freshData_modewise`, `freshData_globalDefault` | Ours | proved |
| S6 (b). `G_α ∈ [0, 1]`, nondecreasing, `= 1` iff `s = 1` | `resolventGain_mem_Icc`, `resolventGain_mono`, `resolventGain_eq_one_iff` | Ours (elementary) | proved |
| S6 (b). A generating function `F(P)` of a stochastic `P` is stochastic and acts on eigenvectors by `F(λ)` | `isStochastic_aeval`, `vecMul_aeval_of_eigen`, `vecMul_pow_of_eigen` | Known (polynomial functional calculus) | proved |
| Sanity: the lazy swap with `α = 1/2` keeps a third of the contrast | `lazySwap`, `lazySwap_sanity` | check | proved |
| S12 (a). The escort `aᵐ/∑aᵐ` is the tilt of the uniform law by `log a`; participation ratio and exp-entropy of `aᵐ` are nonincreasing on `m ≥ 0` | `spectralEscort`, `spectralEscort_eq`, `energyParticipationRatio`, `participationRatio_pow_antitone`, `expEntropy_pow_antitone` | Known (escort distributions; Beck and Schlögl 1993); monotonicity ours | proved (entries of `a` positive) |
| S12 (a). Both tend to the number of top modes | `topCount`, `tendsto_spectralEscort`, `tendsto_participationRatio_pow`, `tendsto_expEntropy_pow` | Ours (elementary) | proved |
| S12 (b). The count `N_δ(t)` is nonincreasing and eventually the number of modes with `sₖ = 1`; generating-function filters have eigenvalues in `[0, 1]` | `retainedCount`, `retainedCount_antitone`, `eventually_retainedCount_eq`, `eval_mem_Icc_of_pgf` | Ours | proved for eigenvalues in `[0, 1]`; the link to the number of components and the limit of the normalized field are not formalized |
| S12 (c). The participation ratio of field energies `(1, 100)·(1, 1/4)ᵗ` rises then falls | `dampedEnergies`, `participationRatio_not_monotone_example` | Ours (counterexample) | counterexample |
| Sanity: the spectrum `(1/2, 1)` has participation ratio `2` then `9/5` | `participationRatio_pow_sanity` | check | proved |
| Reversible kernels, the symmetrization `D^{1/2} S D^{-1/2}`, the scaling `f ↦ √π f` | `IsReversible`, `symmetrize`, `sqrtScale`, `weightedNormSq`, `symmetrize_isHermitian`, `symmetrize_apply_sqrtScale`, `symmetrize_pow_apply_sqrtScale`, `norm_sqrtScale_sq` | Known (Levin, Peres and Wilmer 2009) | proved (`π > 0`) |
| Modal expansion `‖Sᵗ f‖²_π = ∑ₖ λₖ^{2t} ⟪bₖ, √π f⟫²` | `weightedNormSq_pow_eq_modal`, `inner_pow_apply` | Known (Levin, Peres and Wilmer 2009) | proved (reversible, `π > 0`) |
| A quadratic-form bound `c` on `A − √π√πᵀ` gives `‖S f‖²_π ≤ c² ‖f‖²_π` on mean-zero `f` | `centeredSymmetrize`, `centeredSymmetrize_apply`, `abs_eigenvalues_le_of_quadratic`, `norm_apply_le_of_abs_eigenvalues_le`, `weightedNormSq_le_of_centered` | Known (spectral gap bound; Levin, Peres and Wilmer 2009) | proved |
| Sanity: the lazy swap is reversible with `c = 1/2` | `lazySwapKernel`, `lazySwapKernel_sanity` | check | proved |
| S2 (b). Between is `(1/n) ∑ᵢ ‖cᵢ‖²_π`; a stationary filter applies its matrix to the centered defaults; reversible implies stationary | `PromptField.between_eq_sum_weightedNormSq`, `PromptField.centeredDefault_filter`, `PromptField.isStationaryKernel_of_reversible` | Ours (transport) | proved |
| S2 (b). Operator form: a contraction `c` on mean-zero functions gives `Between(Sᵗp) ≤ c^{2t} Between(p)`, no reversibility | `PromptField.between_filter_le_of_contraction`, `PromptField.between_iterate_le_pow` | Ours (transport) | proved |
| S2 (b). Reversible form with `c ≥ λ_*`, and the exact modal formula for between | `PromptField.between_iterate_le_pow_of_reversible`, `PromptField.between_iterate_eq_modal` | Ours (transport of the reversible spectral decomposition) | proved (`π > 0`); sanity at the matrix level (`lazySwapKernel_sanity`) |
| S6 (a). The learned filter `S_t = I − (I − ηP)ᵗ + (1 − η)ᵗ Π₀` and kernel `P̂_t = S_t P` | `stationaryProjector`, `learnedFilter`, `learnedKernel` | Ours (model) | definition |
| S6 (a). `P̂_t 1 = 1`, `μ P̂_t = μ`, `P̂_t` reversible for `μ` | `learnedKernel_mulVec_one`, `learnedKernel_stationary`, `learnedKernel_reversible` | Ours | proved |
| S6 (a). On a mean-zero eigenvector, `P̂_t φ = λ g_t(λ) φ` with `λ g_t(λ) ∈ [0, λ]` | `learnedKernel_mulVec_eigen`, `learnedEigenvalue_mem_Icc` | Ours | proved |
| S6 (a). With the symmetrized spectrum in `[0, 1]` and eigenvalue `1` simple, `P̂_tʲ f → (∑ μ f) 1` | `tendsto_learnedKernel_pow` | Ours | proved, for a fixed kernel (the refit-each-round variant is not formalized) |
| S6 (a), caveat. A stochastic, reversible, PSD chain on three prompts whose learned kernel has the entry `−1/80` | `negKernel`, `negKernelLaw`, `learnedKernel_neg_entry` | Ours (counterexample) | counterexample |
| S2 (d). Doubly stochastic kernels never lower the Shannon entropy or the Gini-Simpson index | `IsDoublyStochastic`, `sum_concave_vecMul_ge`, `shannonEntropy_vecMul_ge`, `giniSimpson_vecMul_ge` | Known (Schur concavity; Marshall and Olkin 1979) | proved (nonnegative vectors) |
| S2 (d). Every symmetric quasi-concave diversity | `DoublyStochasticDiversityNoGo` | Known (Birkhoff's theorem; Marshall and Olkin 1979) | open |
| S2 (e). For a reversible stochastic kernel, `KL(νS ‖ π) ≤ KL(ν ‖ π)` and `χ²(νSᵗ ‖ π) ≤ c^{2t} χ²(ν ‖ π)` | `density_vecMul`, `klDiv_vecMul_le`, `chiSq`, `chiSq_eq_weightedNormSq`, `chiSq_vecMul_pow_le` | Known (data processing inequality; Cover and Thomas 2006) | proved (`π > 0`; KL for reversible kernels only) |
| S2 (e). KL contraction for a non-reversible stationary kernel | `StationaryKLContraction` | Known (data processing inequality; Cover and Thomas 2006) | open |
| Sanity: the lazy swap is doubly stochastic and raises Gini-Simpson from `0` to `3/8` | `lazySwap_doublyStochastic_sanity` | check | proved |

### Arrangements: same components, different joint structure

A law on tuples of components (a region, a family photograph, an archive slot) can share every
component and every lower marginal with another law and still arrange them differently. These
rows formalize the exact finite statements of the corrected design. KNOWN marks a classical
result; NEW marks a construction made for this reading.

| Statement | Lean | Status |
|---|---|---|
| Laws on tuples, readouts and marginals: `E_q a`, the pushforward `c_* q`, the set mass `q(S)` | `lawMean`, `pushLaw`, `setMass`, `setReadout`, `twoTypeLaw` | definition |
| T-a1. Every linear statistic, so every marginal of every order and every set mass, keeps its mean for ever under refit (eigenvalue `1`) | `retrain_lawMean`, `retrainExpect_lawMean`, `retrainExpect_pushLaw` | proved (KNOWN) |
| Draws at distinct positions are independent, for any functions | `sum_sampleWeight_prod_apply`, `sum_sampleWeight_apply_two`, `sum_sampleWeight_apply_three` | proved |
| An eigenfunction on the simplex iterates: `E F(p_t) = λ^t F(p₀)` | `retrainExpect_of_eigen` | proved |
| T-a1. A readout lumps the refit chain exactly: the marginal chain is a refit chain on the readout's values | `pushLaw_sampledMessage`, `sum_sampleWeight_comp`, `retrainStep_comp_pushLaw`, `retrainExpect_comp_pushLaw` | proved (KNOWN: lumpability) |
| T-a1. The mass of any set of tuples follows the two-type chain of its own mass; equal mass gives the same law of mass at every round, so loss of a rare arrangement is arrangement-blind | `pushLaw_setReadout`, `retrainExpect_setMass_lump`, `retrainExpect_setMass_eq_of_mass_eq` | proved (KNOWN) |
| Covariance and joint third central moment; raw-moment forms; shift invariance; covariance of indicators is `q(A ∩ B) - q(A) q(B)` | `centralCov`, `centralMoment3`, `centralCov_eq`, `centralMoment3_eq`, `centralCov_indicator`, `centralCov_sub_const`, `centralMoment3_sub_const` | definition, proved |
| T-a2, `s = 2`. One refit round multiplies the covariance of any two statistics by `λ_2 = 1 - 1/m` on average; `t` rounds by `λ_2^t` | `retrain_centralCov`, `retrainExpect_centralCov` | proved (KNOWN: sample-covariance bias; Hill and Robertson 1968) |
| T-a2, `s = 3`. One refit round multiplies the joint third central moment of any three statistics by `λ_3 = (1 - 1/m)(1 - 2/m)` on average; `t` rounds by `λ_3^t` | `retrain_lawMean_mul`, `retrain_lawMean_mul_three`, `retrain_centralMoment3`, `retrainExpect_centralMoment3` | proved (KNOWN: bias of the sample third central moment; Fisher 1929; Kendall and Stuart 1977) |
| T-a2, `s = 4`. `f₄ = 3(m-1) μ₀₁₂₃ - (2m-3)(c₀₁c₂₃ + c₀₂c₁₃ + c₀₃c₁₂)` is a `λ_4` eigenfunction of refit on average, for any four statistics | `centralMoment4`, `covPairings`, `orderFourStatistic`, `RetrainOrderFourEigen`, `retrain_orderFourStatistic`, `retrainOrderFourEigen` | proved (KNOWN classically for one statistic: the bias of the sample fourth central moment; Fisher 1929; Kendall and Stuart 1977) |
| Moments of draw sums by induction on the draws: `E[S_f S_g] = m E[f g]`, `E[S₀S₁S₂S₃] = m μ + m(m-1) P` for centred statistics; means of products of two, three and four empirical means | `drawSum`, `sampleExpect`, `sum_sampleWeight_cons`, `sum_sampleWeight_drawSum_mul`, `sum_sampleWeight_drawSum_four`, `retrain_lawMean_mul_general`, `retrain_lawMean_mul_mul`, `retrain_lawMean_mul_four` | proved |
| Slot marginals and slot means on `ι → α`; a slot marginal has the joint law's mass | `slotMarginal`, `slotMean`, `slotMean_eq`, `sum_slotMarginal`, `slotMean_sub_const` | definition, proved |
| T-a4. Slot resampling `R_ρ` and the noise-operator formula `E_{R_ρ p} ∏ φ_k = E_p ∏ (ρ φ_k + (1-ρ) E_{p_k} φ_k)` | `slotResample`, `sum_slotResample_mul_prod` | definition, proved (KNOWN: the Bonami-Beckner noise operator; Bonami 1970; Beckner 1975) |
| T-a4. `R_ρ` keeps every slot marginal and slot mean | `slotMarginal_slotResample`, `slotMean_slotResample` | proved |
| T-a4. `R_ρ` scales the joint central moment of any set `S` of distinct slots by `ρ^|S|`, and the joint cumulant of four distinct slots by `ρ⁴` | `slotCentralMoment`, `slotCentralMoment_slotResample`, `slotCumulant4`, `slotCumulant4_slotResample` | proved (KNOWN) |
| T-a4, T-c1. For `0 ≤ ρ ≤ 1`, `R_ρ p(y) ≥ (1-ρ)^K ∏_k p_k(y_k)`: for `ρ < 1` every arrangement of seen atoms gets positive mass; an arrangement with an unseen atom gets none | `slotResample_nonneg`, `slotResample_ge`, `slotResample_pos`, `slotResample_eq_zero` | proved (KNOWN, elementary) |
| T-c1. The factorized fit is `R_0`; its support is the product of the marginal supports; every tilt of it reaches every arrangement of seen atoms, while a tilt of the joint keeps the joint's support | `factorizedLaw`, `slotResample_zero`, `factorizedLaw_pos_iff`, `tilt_factorized_pos` (with `Bridges.tilt_eq_zero_of_eq_zero`) | proved (KNOWN, elementary) |
| T-e1. Pooling creates arrangement: a `w`-mixture of two product laws has slot covariance `w(1-w)(U_k - V_k)(U_l - V_l)` | `prodLaw`, `slotCentralMoment_pair`, `slotCentralMoment_pair_mixture` | proved (KNOWN: admixture linkage disequilibrium) |
| T-b1. Even and odd parity laws on `{0,1}³` share every one- and two-slot marginal, have disjoint supports and opposite three-way central moments `∓1/8` | `evenParityLaw`, `oddParityLaw`, `parity_sum`, `parity_slotMarginal`, `parity_pairMarginal`, `parity_disjoint`, `parity_slotCentralMoment` | proved (KNOWN: Bernstein's example) |
| T-b1. Every law with uniform two-slot marginals on `{0,1}³` is `s D + (1-s) Q` with `s = 4 q(0,0,0)`: the only alternative is the mirror | `pairMarginal`, `parity_line` | proved (KNOWN) |
| T-c1 instance. The odd tuple `(1,0,0)` has mass `0` under `D` and every tilt of `D`; the factorized fit gives it `1/8`, and its tilts and `R_ρ D` (`ρ < 1`) give it positive mass | `parity_tilt_unseen` | proved |
| T-b2. On `{0,1,2}³`, the recode `y₀ ↦ y₀ + 1` moves `Q_r = U{sum = r}` to `Q_{r+1}`; all class laws share every one- and two-slot marginal | `classLaw`, `recodeSlot`, `recodeSlot_injective`, `classLaw_recode`, `classLaw_slotMarginal`, `classLaw_pairMarginal` | proved (NEW construction) |
| T-b2. Three-way interactions `27 q - 1` under the uniform law: `‖h_D‖² = ‖h_{Q₁}‖² = 2`, `⟨h_D, h_{Q₁}⟩ = -1` (cosine `-1/2`, orthogonal energy `3/2`); the mirror on `{sum ≠ 0}` has `⟨h_D, h_M⟩ = -1`, `‖h_M‖² = 1/2` (cosine `-1`) | `interactionInner`, `sum_class`, `mirrorLaw_marginals`, `recode_interaction_energy`, `recode_interaction_cos`, `mirror_interaction_cos` | proved (NEW construction) |
| Sanity: nonzero covariance `1/4` and third central moment `3/32` with `m = 3`; the even law's three-way moment `-1/8` fades to `-1/64` under `R_{1/2}` | `arrangementRefit_hypotheses`, `arrangementSlots_hypotheses` | proved |

Not formalized, by design: the per-run decay of the order-3 arrangement at `λ_2` (T-a2b, an
asymptotic statement about the full chain), the curation rates (T-d1, T-d2, asymptotic), and the
interpretive readings of identification, counteridentification and disidentification. The reading
that the orthogonal part of the recoded interaction is what disidentification adds is
INTERPRETIVE.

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

### WP-B

The chain's filter is a real matrix `S`; stationarity is `Matrix.vecMul π S = π`. The
drift law needs only that and rows of the state adding up to `1`. The iterated results ask for
`S ∈ Matrix.rowStochastic ℝ X`, so that every refitted state is a prompt state. The Doeblin
bound takes any `ε ≥ 0` with `ε π(u) ≤ S(x, u)`, not only the minimal ratio. The lower bracket
takes any bound `π_max` on the weights; its iterated form adds `π_max ≤ M`. The one-hot results
use the name axes `nameAxes n`. The link to `meanSqDeviance` needs at least one axis.

### WP-C

* Kernels across prompts are `PMF` kernels in `FilterTransfer` and `FilterRate`, and real
  matrices elsewhere. Reversible results ask for a positive prompt weight.
* The spectral rate of S2 (b) takes a bound `c` on the quadratic form of the centered
  symmetrization `A − √π√πᵀ`. It is equivalent to all its eigenvalues in `[-c, c]`; the best `c`
  is `λ_*`.
* Eigenlearning assumes a Mercer expansion with `μ`-orthonormal eigenfunctions, nonnegative
  eigenvalues, a ridge `δ ≥ 0` and an invertible Gram matrix.
* The fresh-data results are for the mean recursion `m ↦ S((1 − α) m + α q)`, with `S`
  stochastic and `0 < α ≤ 1`; modes are left eigenvectors of `S`.
* The learned-kernel limit takes the symmetrized spectrum of `P` in `[0, 1]` and the eigenvalue
  `1` simple, as explicit hypotheses.
* Retained-mode powers take a positive spectrum; counts take eigenvalues in `[0, 1]`.
* The Fisher results are local: a tabular softmax, linearized at `p`.

### Arrangements

* Tuples are enumerated as `Fin n` for refitting; a slot or a pair of slots is a readout
  `c : Fin n → Fin n'`. The refit decay statements hold for any statistics, slot indicators
  included, and are statements about the mean over runs.
* Slot resampling uses one shared atom type `α` for all slots. Its support statements take a
  nonnegative law of total mass `1` and `0 ≤ ρ ≤ 1` (`ρ < 1` for positivity).
* The interaction inner product `interactionInner` reads `27 q - 1` as the three-way interaction.
  This is the interaction only for laws with uniform one- and two-slot marginals, which every law
  it is applied to here has (`classLaw_slotMarginal`, `classLaw_pairMarginal`,
  `mirrorLaw_marginals`).

## Open

### WP-A

* `RetrainMonomialTriangular` (S1(b)): the refit operator is triangular on monomials, so its
  spectrum on degree `≤ d` is `{λ_0, …, λ_d}`. The eigenvalue-`1` half does not need it and is
  proved: the functions fixed by refitting are exactly the affine ones (`retrain_fixed_iff_affine`).
* `MixRefitOrderDiversityTriangular` (S1(c)): with mixing after the draw, `D_d` goes to
  `(1-u)^d λ_d D_d` plus lower orders. The design stated `refitStep (mixUniform u) m D_d p =
  λ_d D_d((1-u)p + u/n)`, which is false (`refitStep_mixUniform_orderDiversity_ne`). The true
  eigenfunction statement is for mixing before the draw (`mixRefit_orderDiversity`).
* `TwoNameTiltGlobalAttraction` (S10(c), restated): for `β > 4`, every start whose orbit never
  reaches balance is attracted to `±l*`. The design's version, attraction from every `l₀ ≠ 0`,
  is false (`not_twoNameTilt_attraction_of_ne_zero`): a start with `f_β(l₁) = 0` stays at
  balance. The excluded starts form the backward orbit of `0`, a countable set. We checked the
  restated claim numerically for `4.05 ≤ β ≤ 20`, on random starts and on starts near `±l₁`.
  The design's claim that iterates alternate in sign for `2 < β < 4` holds only near balance
  (`twoNameTiltMap_three_ten_pos`).
* `TiltSpectralRadiusMaxPlus` (S9(c)): `(1/β) log ρ(A_β)` tends to the best cycle mean. The
  lower half is proved (`tiltSpectralRadius_maxPlus_lower`); the upper bound is open.
* Not formalized: the multiplier of the period-two orbit tending to `1` (S10(c)), the sign
  alternation near balance for `2 < β < 4` (S10(b)), the Perron vector limit `v_β → δ_{x*}` and
  its failure off the best cycle (S9(c)), and the reversible eigenbasis form of S11(ii).
* Also not formalized: the convergence rate `(|λ_2|/ρ)^t` of the power method and the identity
  `v = π` at `β = 0` (S9(a)), and the statement that prompt mode `k` grows iff `rF(λ_k) > 1`
  (S11(iii)). We prove only that `φ_k ⊗ v` has eigenvalue `rμ_k`
  (`sharpenFilter_linearization_eigen`).

### WP-B

* `ReducibleClassLimit` (S4(d)). For a block-diagonal filter with primitive blocks, the expected
  pooled Gini-Simpson index tends to `∑_{k≠k'} π(C_k)π(C_k')(1 − ⟨p̄_k, p̄_k'⟩)`. The design's
  exact computation matches it (`0.323115`, against `0.534215` for the per-prompt formula). A
  proof needs convergence inside each primitive block.
* `MalecotTopEigenvalue` (S8(d)). The top eigenvalue of the Malécot operator on symmetric
  matrices is `1 − ∑π²/M + O(M⁻²)`. It is checked numerically. A proof needs a simple-eigenvalue
  perturbation result that Mathlib lacks. The effective-size bracket is the proved substitute.

### WP-C

* `DoublyStochasticDiversityNoGo` (S2(d)): every symmetric quasi-concave diversity (Rényi
  entropies and Hill numbers of every order) is at least as large after a doubly stochastic
  kernel. Proved here for Shannon and Gini-Simpson. The route is Birkhoff's theorem.
* `StationaryKLContraction` (S2(e)): KL to the stationary law never rises under a stationary
  kernel. Proved here for reversible kernels; the general case needs the time reversal.
* Not formalized: full interlacing `p_(k+1) ≤ ν_k ≤ p_(k)` of the Fisher eigenvalues
  (S13(b); the zero mode is proved); the link from the retained count to the number of
  components and the limit of the normalized field (S12(b)); the base-weighted exp-entropy
  counterexample (S12(c); the participation-ratio one is proved); the refit-each-round variant
  of the learned kernel (S6(a)); and the recovery of `soft_stateSpread_change` from the complete
  graph (S14).

### Arrangements

Nothing open. `RetrainOrderFourEigen` is proved (`retrainOrderFourEigen`).
