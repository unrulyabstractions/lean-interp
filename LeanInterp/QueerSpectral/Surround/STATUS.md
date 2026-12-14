# Status: the surround as a labeled open population

This folder formalizes the exact finite algebra of the labeled open-population surround model. The
root module `LeanInterp/QueerSpectral/Surround.lean` is imported from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`, and with zero warnings
other than the Mathlib module-system notice.

## Summary

An archive of `N` carriers holds labels. A label marks descent, not kind. Refitting the archive
on its own samples drives it toward one label. Two kinds of supply pull the other way: fresh
labels by implantation at rate `u`, and labels drawn from a finite world at rate `m`. The norm is
one label, favored by normalization `s`. An agent reads the archive in context by Bayesian tilts
and writes it back by training.

The Lean proves the algebra of the population recursions, the stability of the norm, the
stationary covariance of fed modes and the criterion for detailed balance, the tilt arithmetic of
waking, and the composition of waking with refitting. Two recursions are derived from the refit
chain of the library: the supply map at `u = 0`, and the continent recursion without fresh labels.
With fresh labels the recursions are the model, since the library has no chain with an unbounded
label space.

What the sources say and what we infer are kept apart in the module docstrings. Readings such as
"a label is a trace of descent", "capture is correction" or "correlated supply is hapticality"
are interpretations. No theorem here proves them.

## Shared code and bridges

* `Bridges.tilt`, `tilt_eq_zero_of_eq_zero`, `tilt_isProbabilityVector` (HomogenizationTilt).
* `SwarmCollusion.cheatMass_tilt`, `tilt_iterate`, `cheatReward` (the binary tilt).
* `BehaviorDynamics.retrainStep`, `retrain_giniSimpson`, `retrain_giniSimpson_iterate`,
  `retrain_mean`, `refitStep`, `mixContraction`, `mixStationary`.
* `ModelCollapse.retrainStep_lostAt`, `lostAt`, `discrete_model_collapse`.
* `SeeingDoing.bayes_eq_tilt` states that Bayes' rule with positive likelihoods is this tilt; the
  Waking file works with the tilt directly and does not import it.
* `SpectralHomogenization.refitEigenvalue`, `refitEigenvalue_mem_Icc`, `refitEigenvalue_two`.

## Items

Tags: **Known** means a published result, with its source; **Ours** means our exact finite form,
our derivation from the library, or a target of the surround design; **check** marks a sanity
instance. Citations are by author and year.

| Statement | Lean | Tag | Status |
|---|---|---|---|
| M1. `F' = (1-u)²(1/N + (1-1/N)F)` has the unique fixed point `F* = (1-u)²/(N - (N-1)(1-u)²)` (`N > 0`, `u ∈ (0,1]`); preserves `[0, 1]` for `N ≥ 1` and can overshoot `[0, 1]` for `0 < N < 1` | `supplyStep`, `supplyFixed`, `supplyStep_supplyFixed`, `eq_supplyFixed_of_supplyStep_eq`, `supplyStep_mem_Icc`, `supplyStep_unstable_of_lt_one_example` | Known (infinite-alleles recursion; Malécot 1948; Kimura and Crow 1964); range check ours | proved |
| M1. `F_k = F* + c^k(F₀ - F*)` with `c = (1-u)²(1-1/N) ∈ [0,1)`, and `F_k → F*` (`N ≥ 1`, `u ∈ [0,1]`; at `u = 0`, `F* = 1`) | `supplyStep_sub_supplyFixed`, `supplyStep_iterate`, `supplyContraction_mem`, `tendsto_supplyStep_iterate`, `supplyFixed_zero`, `tendsto_supplyStep_iterate_of_nonneg` | Known (Malécot 1948; elementary) | proved |
| LT1. `1/F* - 1 = N((1-u)⁻² - 1)` (`0 < u < 1`) | `inv_supplyFixed_sub_one` | Known (Kimura and Crow 1964), exact discrete form | proved |
| LT2. `1 - F* > 1/2` iff `N((1-u)⁻² - 1) > 1` | `half_lt_supplyDiversity_iff` | Ours (arithmetic) | proved |
| M1 at `u = 0` is the refit chain: `1 - E GS(p_k) = supplyStep^k(1 - GS(p₀))` | `one_sub_retrainExpect_giniSimpson` | Ours (derivation from the refit chain) | proved (derivation from the chain) |
| M1 derived from a chain with fresh labels, `u > 0` | none | none | not formalized (needs an unbounded label space) |
| The uniform-world chain has the same contraction factor | `mixContraction_eq_supplyContraction` | Ours | proved |
| LT13 (M4). A minority deme of weight `w` (the design's margin) is more diverse iff `w((1-u_w)⁻²-1) > (1-w)((1-u_maj)⁻²-1)` (algebraic for `N > 0`; `1 ≤ w N` and `1 ≤ (1 - w) N` are sufficient uniformly across `u ∈ [0,1]` for `[0,1]`-invariance and global convergence and physically required for `1/(wN) ≤ 1`, whereas the affine map alone contracts whenever `(1-u)² ≤ wN`) | `margin_more_diverse_iff`, `margin_more_diverse_stationary_iff`, `margin_more_diverse_stationary_Icc_iff` | Ours | proved |
| M4. The ratio `u_w/u_maj` tends to `(1-w)/w` as `u → 0` | none | Ours (target) | not formalized |
| M1, M4 sanity: `N = 100`, `u = 1/10`; margin `1/5` | `supply_hypotheses` | check | proved |
| LT3 (M3). The continent recursion on `(G, C)` and its fixed point `C* = mF_w/(u+m)`, `G* = [k²/N + (m² + 2mk·m/(u+m))F_w]/[1 - k²(1-1/N)]` | `continentHomStep`, `continentCrossStep`, `continentCross`, `continentFixed`, `continentCrossStep_continentCross`, `continentHomStep_continentFixed` | Known in substance (continent-island model; Wright 1931); exact recursion ours | proved |
| LT3. The fixed point is unique (`N > 0`, `u ≥ 0`, `m > 0`, `u + m ≤ 1`) | `eq_continentFixed_of_step_eq` | Ours (elementary) | proved |
| LT3. At `F_w = 0`, `G*` is the supply fixed point at rate `u + m` | `continentFixed_zero_world` | Ours (elementary) | proved |
| LT3. Without fresh labels, `G* - F_w = (1-m)²(1-F_w)/(N[1-(1-m)²(1-1/N)])`, so `F_w ≤ G*`: the archive is never more diverse than the world | `continentFixed_no_fresh`, `continentFixed_sub_world`, `world_le_continentFixed` | Ours | proved |
| M3 without fresh labels derived from the chain: refit then mix with the world law gives both lines in expectation | `mixWorld`, `homozygosity`, `overlap`, `refit_mixWorld_homozygosity`, `refit_mixWorld_overlap` | Ours (derivation from the refit chain) | proved (one round) |
| The uniform world recovers the library's stationary diversity | `one_sub_continentFixed_uniform` | Ours (bridge) | proved |
| The derived chain after `t` rounds: `E C_t = F_w + (1-m)^t(C₀ - F_w)`, `E G_t = G* + a^t(G₀ - G*) + 2m(1-m)S_t(C₀ - F_w)` with the cross-feed `S_t → 0`; so `E G_t → G*` | `crossFeed`, `tendsto_crossFeed`, `refitExpect_mixWorld_closed`, `ContinentHomozygosityConverges`, `continentHomozygosityConverges` | Ours | proved |
| M3 sanity: five equally likely world modes, `N = 100`, `m = 1/50` | `continent_hypotheses` | check | proved |
| LT4. A lower-triangular affine map with no diagonal entry `1` has one fixed point | `triangular_affine_existsUnique` | Known (linear algebra) | proved |
| M2. The supply-drift spectrum map is lower triangular with diagonal `λ_d(1-u)^d < 1`, hence has one fixed point (`M ≥ 1`, `u ∈ (0,1]`) | `supplySpectrumMatrix`, `supplySpectrumOffset`, `supplySpectrumMatrix_isLowerTriangular`, `supplySpectrumMatrix_diag`, `supplySpectrumMatrix_diag_lt_one`, `supplySpectrum_existsUnique` | Ours, from the known refit eigenvalues (Feller 1951; Ewens 2004) | proved |
| M2 at order two is M1 read through draws with replacement | `supplySpectrum_order_two` | Ours | proved |
| M2. The expectation identity `E[D_d(p')] = λ_d Σ_r C(d,r)(1-u)^r u^{d-r} D_r(p)` | none | Ours (target) | not formalized (needs fresh labels; `u = 0` is `retrain_orderDiversity`) |
| M2 sanity: `M = 3`, `u = 1/2`, diagonal `1/2, 1/6, 1/36` | `spectrum_hypotheses` | check | proved |
| LT5 (M5). The map `x ↦ (1+s)(1-u)x/(1+sx)` fixes `0` and `x* = 1 - u(1+s)/s`, and no other share with `1 + sx ≠ 0` | `eigenMap`, `eigenFixed`, `eigenMap_zero`, `eigenMap_eigenFixed`, `eq_zero_or_eq_eigenFixed` | Known (error threshold; Eigen 1971) | proved |
| LT5. `x* ∈ (0,1]` iff `u < s/(1+s)` (`s > 0`, `u ≥ 0`) | `eigenFixed_mem_Ioc_iff` | Known (error threshold; Eigen 1971) | proved |
| LT5. Slopes `(1+s)(1-u)` at `0` and `1/((1+s)(1-u))` at `x*`; `x*` attracts iff `u < s/(1+s)`, `0` attracts iff `u > s/(1+s)` | `hasDerivAt_eigenMap`, `hasDerivAt_eigenMap_zero`, `hasDerivAt_eigenMap_eigenFixed`, `abs_deriv_eigenFixed_lt_one_iff`, `abs_deriv_zero_lt_one_iff` | Known (Eigen 1971); slope test elementary | proved (local stability by the slope test; global dynamics not formalized) |
| LT12. The window `1/(2M) < s/(1+s)` is nonempty iff `s(2M-1) > 1` | `window_nonempty_iff` | Ours (arithmetic) | proved (arithmetic only) |
| LT5, LT12 sanity: `s = 1`, `u = 1/4`; `M = 10`, `s = 1/5` | `errorThreshold_hypotheses` | check | proved |
| M6. With `v = 0` the all-surround state absorbs the finite chain | none | Ours (target) | not formalized (no chain with selection and capture) |
| LT6 (M7). For `A = diag(a)` with `a_i a_j ≠ 1`, `Σ = AΣAᵀ + Q` iff `Σ_ij = Q_ij/(1 - a_i a_j)`; unique solution; mode variance `Q_kk/(1-a_k²)` | `diagonal_mul_mul_transpose_apply`, `diagLyapunovSolution`, `diagLyapunov_iff`, `diagLyapunov_existsUnique`, `diagLyapunovSolution_diag` | Known (discrete Lyapunov equation) | proved |
| LT7 (M8). With `Q` symmetric, `AΣ` is symmetric iff `Q_ij(a_i - a_j) = 0` for all `i, j` | `lagCovariance_symm_iff` | Known (reversibility of Gaussian linear processes; Weiss 1975); matrix criterion elementary | proved (the matrix criterion; that a stationary Gaussian chain is reversible iff `AΣ` is symmetric is standard and not formalized) |
| M8, continuous time. `BΣ + ΣBᵀ = 2D` iff `Σ_ij = 2D_ij/(b_i+b_j)`; `BΣ` symmetric iff `D_ij(b_i - b_j) = 0` | `ouLyapunovSolution`, `ouLyapunov_iff`, `ouLagCovariance_symm_iff` | Known (Ornstein-Uhlenbeck processes; elementary) | proved (same caveat) |
| LT6, LT7 sanity: rates `(1/2, 1/4)`, correlation `1/2`: irreversible, variance `4/3` | `lyapunov_hypotheses` | check | proved |
| LT8 (M9). Tilts add their rewards; the posterior after a list of observations is one tilt by the summed log likelihoods; posterior log odds = prior log odds + summed log likelihood ratios | `tilt_tilt_add`, `posterior`, `posterior_eq_tilt`, `log_tilt_ratio`, `log_posterior_ratio` | Known (Bayes' rule) | proved |
| LT8 (M9). `n` rounds of evidence `ℓ` toward a mode give share `wakeShare p (nℓ)`; it reaches `1/2` iff `n ≥ ln((1-p)/p)/ℓ` | `modeReward`, `wakeShare`, `tilt_modeReward_self`, `tilt_iterate_modeReward_self`, `half_le_wakeShare_iff`, `wake_threshold` | Known (sequential evidence; Wald 1945) | proved |
| The woken share is strictly increasing in the evidence and at least `p` | `wakeShare_strictMono`, `le_wakeShare`, `wakeShare_mem_Icc` | Known (elementary) | proved |
| M10, one step. A share `0` stays `0` under a tilt | `wakeShare_zero_left` (and `Bridges.tilt_eq_zero_of_eq_zero`) | Known (Bayes' rule) | proved |
| LT14 (M15). `nσ²c²/(τ² + nσ²c²) ≥ 1/2` iff `n ≥ τ²/(σ²c²)`; with `σ² = q/(1-a²)`, `n ≥ τ²(1-a²)/(c²q)`; zero when `σ² = 0` or `c = 0` | `gaussianGain`, `half_le_gaussianGain_iff`, `half_le_gaussianGain_iff_stationary`, `gaussianGain_eq_zero_of` | Known (Gaussian conjugate update) | proved |
| LT8, LT14 sanity: `p = 1/10`, `ℓ = ln 9`; `τ² = 4`, `σ² = c = 1` | `waking_hypotheses` | check | proved |
| LT9 (M10). Under any finite list of tilts and refits (each refit on at least one sample), a mode with share `0` is lost with probability `1` | `Round`, `Round.act`, `Round.Valid`, `roundsExpect`, `roundsExpect_lostAt_of_lost` | Known in substance (a lost mode stays lost); finite statement ours | proved |
| LT10 (M11). The training law `(1-f)p + f·tilt(p)` puts `p_train = (1-f)p + f·wakeShare p L` on the woken mode, and one refit loses it with probability `(1 - p_train)^M` | `trainShare`, `wakeTrainLaw`, `wakeTrainLaw_isProbabilityVector`, `wakeTrainLaw_self`, `retrainStep_lostAt_wakeTrainLaw` | Ours (composition) | proved |
| LT10. The erasure probability is strictly decreasing in the evidence `L` (`0 < f ≤ 1`) and in `f` on `[0,1]` (`L > 0`), for `0 < p < 1`; for any other positive-share mode `j ≠ k`, waking `k` strictly lowers `j`'s training share and raises `j`'s one-step erasure risk (zero-sum trade-off) | `erasure_strictAnti_evidence`, `erasure_strictAnti_share`, `wakeTrainLaw_other_lt`, `retrainStep_lostAt_other_gt` | Ours | proved |
| M11. Iterated refits from the training law fix the mode with probability tending to `p_train` (`M ≥ 2`); `p_train = 0` when `p = 0` | `tendsto_fixedAt_wakeTrainLaw`, `trainShare_zero_prior` | Known limit (fixation chance equals the share; Kimura 1962); composition ours | proved |
| LT9, LT10 sanity: `p = 1/10`, `L = ln 9`, `f = 1/2`, `M = 2`: erasure `49/100` against `81/100` | `wakeThenTrain_hypotheses` | check | proved |
| LT11 (M12). `J = (1 - c/‖r‖)₊ r` has `‖J‖ = (‖r‖ - c)₊` (`c ≥ 0`); `J = 0` iff `‖r‖ ≤ c`; `J` stays in every subspace holding `r`; `Pr = 0` implies `PJ = 0` for linear `P` | `release`, `norm_release`, `release_eq_zero_iff`, `release_mem_submodule`, `map_release_eq_zero` | Known (soft thresholding; Donoho and Johnstone 1994) | proved (any real normed space) |
| M12. `ψ_n(s,c)` increasing and convex in `s` under isotropic Gaussian remainder | none | Ours (target) | not formalized (needs Gaussian expectations) |
| M14. `Var(Σ J_i) = Nv(1 + (N-1)ρ)` for equicorrelated releases | `sum_equicorrelated` | Known (variance of a sum) | proved (as the sum of the covariance matrix) |
| LT11 sanity: remainder `(0, 5)`, barrier `2`, first-coordinate projection | `release_hypotheses` | check | proved |
| M13 (Ky Fan), M16 (posterior-sampling wait), M17 (PBH), M18 (resonance), M19 (bistable window) | none | none | not formalized |

## Open items

* No named Prop is open in this folder.
* Not stated: the chains with fresh labels (M1, M2 and M3 for `u > 0`), M6, M12 convexity, M13,
  M16 to M19. Each needs machinery the library lacks or lies outside the LT list.
