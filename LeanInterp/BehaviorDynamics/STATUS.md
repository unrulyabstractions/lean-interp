# Behavior dynamics: status

This folder is the first formal layer of one program. A **behavior** is a score
`b : Y → [0,1]` on finished texts. Generation reveals a text one token at a time, so the
conditional expectation of `b` given the prefix is a process on a finite tree. We prove five
theorems about that process. They use only `0 ≤ b ≤ 1`, so they apply to every instance of the
object listed in `Bridges/BehaviorDynamics.lean`.

Sources. Forking tokens: Bigelow et al. (arXiv 2412.07961). Spontaneous misalignment: the
Anthropic alignment blog post of 2026-12-09, "Pretraining Data Can Play a Large Role in
Misalignment". The default behavior and the tilt come from the Homogenization paper (Rios-Sialer),
see `Homogenization/` and `Bridges/HomogenizationGeneration.lean`,
`Bridges/HomogenizationTilt.lean`.

Setting. `PrefixFiltration Ω S` gives each finished text its prefix of length `t`. `condExp P f t y`
is the `P`-weighted mean of `f` over the texts that share `y`'s prefix of length `t`. Standing
hypotheses, named in each theorem: `P` is a probability vector with full support, every text has
the same prefix at time `0`, and the prefix of length `N` fixes `b`. No Mathlib measure theory is
used. Mathlib has no finite-tree martingale API and no Pinsker inequality, so we prove both.

All rows are proved (no `sorry`, standard axioms only) unless marked open.

| Result | Lean | Status |
|---|---|---|
| Conditional expectation is the defining projection | `PrefixFiltration.condExp_mul`, `condExp_known` | proved |
| Default behavior along generation is a martingale (tower property for whole texts) | `PrefixFiltration.isMartingale_condExp` | proved |
| Increments are orthogonal: `∑_{t<n} E[(M_{t+1}-M_t)²] = E[(M_n-M_0)²]` | `IsMartingale.sum_sq_increments` | proved |
| **Theorem 1.** Forking mass is `E[(b-p)²] = E[b²]-p²` | `forking_mass_eq` | proved |
| Forking mass `≤ p(1-p)` for `b ∈ [0,1]`, `= p(1-p)` for an indicator | `forking_mass_le`, `forking_mass_indicator` | proved |
| Expected number of forking steps (`|ΔM| ≥ δ`) is `≤ p(1-p)/δ²` | `expected_forkCount_le`, `IsMartingale.expected_forkCount_le_sum_sq` | proved |
| Example: two fair flips, `b` = both heads, forking mass `3/16` | `twoFlips_forking` | proved |
| **Theorem 2.** Maximal inequality for nonnegative martingales, weighted by `h` known at `t₀` | `maximal_inequality` | proved |
| Probability of ever reaching conditional probability `λ` is `≤ p/λ` | `ever_reaches_le` | proved |
| Companion: `λ P(M_{t₀} ≤ a, later M ≥ λ) ≤ a P(M_{t₀} ≤ a)` | `upcrossing_le` | proved |
| Example: the `p/λ` bound is attained (two flips, `λ = 1/2`) | `twoFlips_ever_reaches` | proved |
| **Theorem 3.** `|E_q[b]-E_p[b]| ≤ TV(q,p)` for `b ∈ [0,1]` | `abs_expect_sub_le_tv` | proved |
| Pinsker: `2 TV(q,p)² ≤ KL(q ‖ p)` for finite `p > 0` | `pinsker_finite` | proved (Mathlib has none) |
| `KL(q ‖ p) ≤ ε` gives `|E_q[b]-E_p[b]| ≤ √(ε/2)` | `abs_expect_sub_le_sqrt`, `behaviorShift_le_sqrt_budget` | proved |
| RLHF optimum: `KL(π* ‖ π_ref) ≤ (hi-lo)/β` | `rlhf_klDiv_le` | proved |
| RLHF optimum: behavior shift `≤ √((hi-lo)/(2β))` | `rlhf_behaviorShift_le` | proved |
| Example: a two-response RLHF optimum with a nonzero shift | `rlhf_shift_nondegenerate`, `pinsker_hypotheses_nondegenerate` | proved |
| **Theorem 4.** `V(q) = 1 - q(argmax r)` is non-increasing under iterated tilting | `lyapunov_tilt_le`, `lyapunov_xeno_antitone` | proved, for `t ≥ 0` |
| Geometric decay: `V(q_n)(1-V(q₀)) ≤ exp(-n t Δ) V(q₀)` for reward gap `Δ` | `lyapunov_xeno_le`, `offMass_xeno_mul_le` | proved, needs `q₀(argmax) > 0` |
| Behaviors that vanish on the argmax set vanish: mean `≤ V(q_n)` | `expect_xeno_vanishes` | proved |
| Behaviors constant `c` on the argmax set survive: `|mean - c| ≤ V(q_n)` | `abs_expect_xeno_sub_const_le` | proved |
| Inside the argmax set the iteration only rescales: the conditional law is frozen | `xeno_argmax_conditional` | proved |
| Example: `(1,1,0)` rewards, `V` falls strictly from `1/3` | `xeno_example` | proved |
| Theorem 4, ties: `n` rounds at strength `t` are one tilt at strength `n t` | `tilt_tilt`, `xeno_eq_tilt` (`XenoTies.lean`) | proved, `q₀` a probability vector |
| Theorem 4, ties: the face `E_S` of distributions on the argmax set is invariant and made of fixed points; `V = 0` exactly on `E_S` | `tilt_supportedOnArgmax`, `tilt_eq_self_of_supportedOnArgmax`, `lyapunov_eq_zero_iff` | proved |
| Theorem 4, ties: the `ℓ¹` distance from `q_n` to each point of `E_S` never grows | `l1_tilt_le`, `l1_xeno_le` | proved, `t ≥ 0` |
| Theorem 4, ties: the `ℓ¹` distance from `q` to `E_S` is `2 V(q)` | `two_lyapunov_le_l1`, `l1_witness_eq`, `argmaxProjection` | proved, `S` nonempty |
| Theorem 4, ties: `V(q_n) → 0` exactly when `q₀(S) > 0` | `tendsto_lyapunov_xeno_iff`, `exists_reward_gap`, `argmaxMass_xeno_eq_zero` | proved, `t > 0` |
| **Theorem 5.** If `TV(τ_* q, p) ≤ ε` then `|E_q[b∘τ]-E_p[b]| ≤ ε` for `b ∈ [0,1]` | `alteration_bound` | proved |
| Reachable behavior values of two `ε`-abstracted intervention families agree up to `ε` | `ApproxAbstracts`, `reachable_close` | proved |
| Example: the bound is attained | `alteration_nondegenerate` | proved |

## Retraining on its own samples (`Retraining.lean`, `RetrainingFixation.lean`)

A model is a probability vector `p` on `n` names. One round draws `m` names i.i.d. from `p` and
refits to their empirical frequencies `p̂` (the sampled channel `sampleWeight`, `sampledMessage` of
Homogenization B.9.4). `retrainExpect m k f p` is `E[f(p_k) | p₀ = p]`, the `k`-fold iterate of the
one-round operator `retrainStep`. `GS = giniSimpson = 1 - ∑ pᵢ²`.

| Result | Lean | Status |
|---|---|---|
| One round: `E[p̂ᵢ] = pᵢ`, `E[(p̂ᵢ - pᵢ)²] = pᵢ(1 - pᵢ)/m`, `E[p̂ᵢ²] = pᵢ²(1 - 1/m) + pᵢ/m` | `retrain_mean`, `retrain_variance`, `retrain_second_moment` | proved (`∑ p = 1`, `m > 0`) |
| One round: `E[GS(p̂)] = (1 - 1/m) GS(p)` | `retrain_giniSimpson` | proved |
| `k` rounds: `E[GS(p_k)] = (1 - 1/m)^k GS(p₀)`; `E[GS(p_k)] → 0` | `retrain_giniSimpson_iterate`, `tendsto_retrain_giniSimpson` | proved |
| Shares are a martingale: `E[p_{k+1,i} \| p_k] = p_{k,i}`, `E[p_{k,i}] = p_{0,i}` | `retrainStep_share`, `retrain_share_iterate` | proved |
| Link to Homogenization: `n E[∂²]` under the one-hot name axes decays as `(1 - 1/m)^k` | `nameAxes`, `scaledMeanSqDeviance_eq`, `retrain_meanSqDeviance_iterate` | proved (`n > 0`, `p` a probability vector) |
| Link, binary axis (B.3.1): expected `E[∂] = 2μ(1 - μ)` decays to `(1 - 1/m)^k 2μ₀(1 - μ₀)` | `firstNameAxis`, `binaryExpectedDeviance_eq`, `retrain_expectedDeviance_iterate` | proved |
| A point mass is absorbing | `retrainStep_pointMass`, `retrainExpect_pointMass` | proved |
| Gap: a non-fixed empirical vector of `m` draws has `GS ≥ 2(m - 1)/m²` | `gap_notFixed_le` | proved (stated as `2(m-1)·notFixed ≤ m²·GS`) |
| `P(p_{k+1} not a point mass) ≤ (m/2)(1 - 1/m)^k GS(p₀)` | `retrain_notFixed_le` | proved (`m ≥ 2`); attained at `m = 2`, `k = 0`, fair pair (`retrain_notFixed_fairPair`) |
| `P(p_k not fixed)` is non-increasing and tends to `0` | `retrain_notFixed_antitone`, `tendsto_retrain_notFixed` | proved, finite horizon only (no path-space measure) |
| `\|P(p_{k+1} fixed on i) - p_{0,i}\| ≤ (m/2)(1 - 1/m)^k GS(p₀)`; fixation probability `→ p_{0,i}` | `abs_retrain_fixedAt_sub_le`, `abs_retrain_fixedAt_sub_le_notFixed`, `tendsto_retrain_fixedAt` | proved (`m ≥ 2`) |
| Counterexample: exponent `k` at round `k` (`≤ (m/2)(1-1/m)^k GS` for `P(p_k not fixed)`) fails at `m = 2`, `k = 1`, fair pair (`1/2 > 1/4`) | `retrain_notFixed_exceeds_round_exponent` | counterexample to the stronger form |
| Sanity: `m = 2`, fair pair, `E[GS(p₁)] = 1/4`; hypotheses non-degenerate | `retrain_fairPair`, `retrain_hypotheses`, `retrainFixation_hypotheses` | sanity check |

## Where diversity is lost along one generation

Files `ForkLocalization.lean`, `ForkDetector.lean`, `ForkToyTree.lean`. The pull `M_t` is the
vector of defaults of Homogenization (`pullProcess`), `GS(m) = 1 - ∑ᵢ mᵢ²` is `giniSimpson`, and a
step is `δ`-forking when `‖M_{t+1} - M_t‖ ≥ δ` (Euclidean norm).

| Result | Lean | Status |
|---|---|---|
| One step: `E[GS(M_t)] - E[GS(M_{t+1})] = E‖M_{t+1} - M_t‖²` for any vector martingale | `expected_giniSimpson_fall`, `giniSimpson_loss_eq_sum` | proved |
| Budget for the pull: `GS(p) - E[GS(B)] = ∑_t E‖ΔM_t‖²`; `= GS(p)` one-hot; `n` times the deviance budget | `pull_giniSimpson_budget`, `pull_giniSimpson_budget_oneHot`, `stepSq_eq_mul_rms_sq` | proved |
| Localization: `L = L_fork + L_quiet`, `L_quiet ≤ δ T_quiet ≤ δ² Q_δ ≤ δ² N`, so `L_fork ≥ L - δ² Q_δ ≥ L - N δ²` | `forkingLoss_add_quietLoss`, `quietLoss_le_travel`, `travel_le_quietMass`, `quietMass_add_forkCount`, `quietMass_le`, `forkingLoss_ge` | proved, any `δ`, `P` a probability vector |
| Localization for the pull, one-hot: `L_fork ≥ GS(p) - N δ²` | `pull_forkingLoss_ge` | proved |
| Number of forking steps (vector Chebyshev) `E[F_δ] ≤ ∑_t E‖ΔM_t‖²/δ²`; with one axis it is `forkCount` | `expected_vecForkCount_le_sum_sq`, `vecForkCount_fin_one` | proved |
| `E[F_δ] ≤ ∑ᵢ pᵢ(1-pᵢ)/δ²` for scores in `[0,1]` (generalizes `expected_forkCount_le`) | `pull_sum_stepSq_le`, `expected_pullForkCount_le` | proved |
| `E[F_δ] ≤ GS(p)/δ²` when `∑ᵢ Bᵢ(y)² ≤ 1` for every `y` (one-hot included) | `expected_pullForkCount_le_giniSimpson`, `sum_score_sq_le_of_oneHot` | proved |
| `E[F_δ] ≤ GS(p)/δ²` fails without `∑ᵢ Bᵢ(y)² ≤ 1`: two axes always `1`, `GS(p) = -1`, no forks | `giniSimpson_bound_needs_small_scores` | counterexample |
| Fork identity: `GS(m) - ∑_b w_b GS(c_b) = ∑_b w_b ‖c_b - m‖²` for `m = ∑ w_b c_b` | `giniSimpson_sub_sum_eq`, `giniSimpson_jensen_gap`, `nextStepLoss` | proved |
| Relation to `forkingMagnitude` (B.26): the definitions differ (KL against squared distance); `nextStepLoss ≤ 2 ∑_b w_b Δ(b) ≤ 2 H(w)` | `sum_sq_sub_le_two_mul_klDiv`, `nextStepLoss_le_two_mul_forkingMagnitude`, `nextStepLoss_le_two_mul_entropy` | proved, needs `w`, `c_b` probability vectors and the parent default `> 0` on every axis |
| Local formula on a prefix filtration: `M_t(y) = ∑_s π(s) c(s)`, `E[‖ΔM_t‖² ∣ pre_t] = ∑_s π(s)‖c(s) - M_t(y)‖² = GS(M_t(y)) - ∑_s π(s) GS(c(s))` | `children`, `childProb`, `sum_childProb`, `eq_sum_childProb_smul`, `condExp_stepSq_eq_children`, `local_giniSimpson_loss` | proved, full support; `c` the children's values (`hc`) |
| Expected loss of step `t` is the average local loss | `expected_stepSq_eq_condExp` | proved |
| Fig. B.14 toy tree: step losses `10773/2000000`, `20349/200000`, `483/10000`, sum `GS = 310863/2000000`; step `1` (counted from `0`: the token after `don't`) carries more than half | `FigB14.toy_stepSq_positions`, `toy_giniSimpson_budget`, `toy_forking_step` | proved, exact |
| Toy tree local losses: prompt `10773/2000000`, `block` `0`, `don't` `2907/20000`, `don't block` `23/50`; children of `don't` and `π = 17/20, 3/20`; fork hypotheses; `L_fork > 0` at `δ = 1/10` | `toy_local_losses`, `toy_detector_dont`, `toy_children_defaults`, `toy_dont_fork`, `toy_forkingLoss_pos` | sanity check |

## Can xeno-reproduction stop model collapse?

Each round draws `m` names from the model `p` over `n` names, refits to the empirical frequencies
`p̂`, and applies a refit map `F`. Diversity is the Gini-Simpson index `GS(p) = 1 - ∑ pᵢ²`. The
chain is encoded as operators on observables (`refitStep`, `refitExpect`), as in `Retraining.lean`.
`IsPointMass` and `notFixed` come from `RetrainingFixation.lean`.
Files: `Refit.lean`, `RefitMixing.lean`, `RefitAbsorption.lean`, `XenoCollapse.lean`,
`XenoCollapseSharp.lean`.

| Result | Lean | Status |
|---|---|---|
| With `F = id` the operators are `retrainStep`, `retrainExpect`, so `retrain_giniSimpson` gives one refit | `refitStep_id`, `refitExpect_id` | proved |
| Mixing step: `GS((1-u)q + u/n) = (1-u)² GS(q) + (1-1/n) u(2-u)` | `giniSimpson_mixUniform` | proved |
| Mixing round: `E[GS'] = a GS + c`, `a = (1-u)²(1-1/m)`, `c = (1-1/n)u(2-u)` | `mixRound_giniSimpson`, `mix_giniSimpson_succ` | proved |
| Stationary level `GS* = c/(1-a)`, the unique fixed point | `mixStationary`, `mixStationary_isFixed`, `mixStationary_unique` | proved, for `0 ≤ u ≤ 1`, `m ≥ 1` |
| `E[GS_k] = GS* + a^k (GS(p₀) - GS*)`; geometric convergence | `mix_giniSimpson_iterate`, `abs_mix_giniSimpson_sub`, `tendsto_mix_giniSimpson` | proved, for `0 ≤ u ≤ 1`, `m ≥ 1` |
| `GS* > 0 ↔ u > 0` (`n ≥ 2`); `GS* ≤ 1 - 1/n` | `mixStationary_pos_iff`, `mixStationary_le` | proved, for `0 ≤ u ≤ 1`, `m ≥ 1` (and `n ≥ 1` for the bound) |
| Rate for a target: `g ≤ GS*(u) ↔ u ≥ 1 - √((N-g)/(N-gq))`, `N = 1-1/n`, `q = 1-1/m` | `le_mixStationary_iff`, `mixRateFor` | proved, for `g ≤ 1 - 1/n`, `n ≥ 2`, `m ≥ 1`, `0 ≤ u ≤ 1` |
| Example `n = m = 2`, `u = 1/2`: `GS* = 3/7`, collapsed start gives `(3/7)(1 - 8^{-k})`; target `3/7` needs `u = 1/2` | `mix_example`, `mixRateFor_example` | proved |
| One round samples a single name with probability `∑ pᵢ^m ≥ n^{1-m}` | `sampleWeight_pointMass`, `inv_pow_le_sum_pow` | proved |
| Any refit map keeping probability vectors and point masses: survival after `k` rounds `≤ (1 - n^{1-m})^k`; collapse with probability `1`; `E[GS_k] ≤ (1 - n^{1-m})^k`; partial sums of survival probabilities `≤ n^{m-1}` (informally `E[T] ≤ n^{m-1}`) | `refit_notFixed_le`, `tendsto_refit_notFixed`, `refit_giniSimpson_le`, `sum_refit_notFixed_le` | proved |
| The tilt of `q` is collapsed exactly when `q` is | `tilt_isPointMass_iff` | proved |
| **The tilt cannot stop collapse**, for every reward rule and strength: one-round collapse is exactly `∑ pᵢ^m`; survival `≤ (1 - n^{1-m})^k`; `E[GS_k] → 0`; survival partial sums `≤ n^{m-1}` | `tiltRefit_collapse_one_round`, `tiltRefit_notFixed_le`, `tendsto_tiltRefit_notFixed`, `tendsto_tiltRefit_giniSimpson`, `sum_tiltRefit_notFixed_le`, `xenoRefit_notFixed_le` | proved |
| Stray reward of a vector model equals the paper's local deviance; on two names it is `1 - qᵢ` | `strayReward_eq_localDeviance`, `strayReward_twoNames` | proved |
| Mixing at `0 < u ≤ 1` on `n ≥ 2` names never produces a collapsed model, so the absorption theorem does not apply | `mixUniform_not_isPointMass` | proved |
| Examples: `β = 2 ln 3` sends `(1/4,3/4)` to `(1/2,1/2)`; one-round survival `3/8`; the bound `1/2` is attained at `n = m = 2` | `xenoRefit_recenter_example`, `xenoRefit_collapse_example`, `xenoRefit_survival_tight` | proved |
| **Both bounds are sharp**: `n = 2`, `m = 4`, `β = 2 ln 3`, uniform start: survival exactly `(7/8)^k`, `E[T] = 8 = 2^{4-1}` | `xenoSharp_survival`, `tendsto_xenoSharp_expectedTime` | proved |

Numerics (`scripts/xeno_collapse_numerics.py`, exact chain on sample counts, uniform start). Plain
retraining collapses in `E[T] = 9.89` rounds at `n = 2, m = 8`. The best tilt strength
`β* = 2.2864` raises it to `123.225`, within `4%` of the bound `128`. At `m = 20` the values are
`26.23` and `485113` against `524288`. A strong tilt (`β = 50`) collapses in about `2.4` rounds,
faster than plain retraining. For `n = 3, m = 12` the best tilt gives `1931.12` against the bound
`177147`.

Open:
* ~~Conjecture: on two names `sup_β E[T] / 2^{m-1}` stays above a positive constant~~. Numerically
  false; see the next section (the ratio is `0.54` at `m = 1000` and falls exponentially).
* ~~For `n ≥ 3` the growth rate of the best `E[T]` in `m`~~: at most `2^{m-1} + (n-2)(3/2)^m` for
  every tilt (proved, next section).
* The quasi-stationary diversity conditional on survival.
* The small-rate approximation `GS* ≈ θ/(1+θ)`, `θ = 2mu`, is stated in a docstring, not proved.

## How long can xeno-reproduction delay collapse?

Files: `RefitSupport.lean`, `XenoTwoNames.lean`, `XenoTwoNamesStrict.lean`; numerics
`scripts/xeno_collapse_delay.py`. `T` is the number of rounds until the model is collapsed;
"`E[T] ≤ C`" means every partial sum `∑_{k<K} P(T > k)` is at most `C`, as in the rows above.
The **support size** of a model is its number of names with nonzero mass, and the **support
budget** is `a(m, k) = 2^{m-1} + ∑_{j=3}^{k} (j/(j-1))^m` for `k ≥ 2`, `a(m, 1) = 0`.

| Result | Lean | Status |
|---|---|---|
| Drift bound: a potential `V ≥ 0` with `f + E[V(next)] ≤ V` bounds `∑_{k<K} E[f(p_k)]` by `V(p)`; one round is linear | `sum_refitExpect_le_of_drift`, `refitStep_sum`, `refitStep_const_mul`, `refitExpect_const_mul` | proved |
| Support size; a support-preserving refit map; every tilt preserves the support | `supportSize`, `PreservesSupport`, `tiltRefit_preservesSupport` | proved |
| A round misses name `i` with probability `(1 - pᵢ)^m`; it collapses with probability `≥ k^{1-m}` at support size `k` | `sum_sampleWeight_avoid`, `inv_supportSize_pow_le_sum_pow` | proved |
| **Collapse passes through two names**: every refit map that keeps probability vectors and preserves supports has `E[T] ≤ a(m, supportSize p) ≤ a(m, n) ≤ 2^{m-1} + (n-2)(3/2)^m` from every start `p`; so for every tilt and every xeno strength, on every characterization | `sum_refit_notFixed_le_supportBudget`, `sum_refit_notFixed_le_supportBudget_card`, `supportBudget_le_add`, `sum_tiltRefit_notFixed_le_supportBudget`, `sum_xenoRefit_notFixed_le_supportBudget` | proved, `m ≥ 1` (and `n ≥ 2` for the last form) |
| Sanity: three names, uniform start, any characterization and strength, `m = 12`: `E[T] ≤ 2048 + (3/2)^{12} ≈ 2178 < 3^{11} = 177147` | `supportBudget_three_twelve`, `sum_xenoRefit_notFixed_le_example` | proved |
| **Recentering attains the bound on two names**: a refit map that keeps probability vectors, is collapsed exactly when its input is, and sends every non-collapsed refit of `m` samples to `(1/2,1/2)` has survival exactly `(1 - 2^{1-m})^k` and `E[T] = 2^{m-1}` from the uniform start | `survival_of_recenters`, `tendsto_expectedTime_of_recenters` | proved, `m ≥ 1` |
| **The flattening tilt** (reward `-log qᵢ`, strength `1`) sends every model to the uniform model on its support, so on two names it attains `E[T] = 2^{m-1}` for every `m`: the bound of `sum_tiltRefit_notFixed_le` is sharp on two names for every `m` | `flattenReward`, `flattenRefit`, `flattenRefit_apply`, `flattenRefit_twoNames`, `flattenRefit_survival`, `tendsto_flattenRefit_expectedTime` | proved, `m ≥ 1` |
| The xeno tilt under the one-hot characterization `twoNames` (as in every row below) sends `q` to `(1/2,1/2)` iff `q₀ e^{β q₁} = q₁ e^{β q₀}` | `xenoRefit_eq_half_iff` | proved |
| **The xeno tilt attains `2^{m-1}` for `m ≤ 4`**: `m = 2` every `β` (survival `(1/2)^k`, so `E[T] = 2`; the limit itself is not stated in Lean); `m = 3`, `β = 3 ln 2` (survival `(3/4)^k`, `E[T] = 4`); `m = 4`, `β = 2 ln 3` (`tendsto_xenoSharp_expectedTime`, row above) | `xenoTwoSamples_survival`, `xenoThree_recenters`, `xenoThree_survival`, `tendsto_xenoThree_expectedTime` | proved |
| **No xeno strength attains `2^{m-1}` for `m ≥ 5`**: some count `1 ≤ c < m` is not recentered; two-round survival `< (1 - 2^{1-m})^2`; `E[T] ≤ C` with `C = 1 + r + 2^{m-1} P₂ < 2^{m-1}` (`r = 1 - 2^{1-m}`, `P₂` the two-round survival) | `exists_count_not_recentered`, `xenoRefit_countModel_balance`, `inv_two_pow_lt_sum_pow`, `xenoTwo_survival_two_lt`, `xenoTwo_expectedTime_lt` | proved, uniform start |
| Sanity at `m = 5`: the strength `2 ln 3` misses some count | `exists_count_not_recentered_five` | proved |

Numerics (`scripts/xeno_collapse_delay.py`). The solver eliminates the count chain adding only
nonnegative numbers; it matches 80-digit Decimal elimination to relative error `≤ 2.5e-15` at
`m = 8, 20, 40`. The earlier script's `m = 40` value `5.13452e11` (float64 solve) is off in the
fifth digit: the correct value at `β = 2.0914` is `5.13483e11`, and the best is `5.13489e11` at
`β* = 2.08996`.

Recorded output: `scripts/xeno_collapse_delay.out.txt`. Floating point, not proved in Lean.

Two names, best `β*` in `[1, 4]`, uniform start:

| `m` | 4 | 5 | 8 | 12 | 20 | 40 | 80 | 160 | 320 | 640 | 1000 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `β*` | 2.1972 | 2.2591 | 2.2864 | 2.2415 | 2.1686 | 2.0900 | 2.0504 | 2.0333 | 2.0253 | 2.0213 | 2.0199 |
| `E[T]* / 2^{m-1}` | 1 | 0.9959 | 0.9627 | 0.9336 | 0.9253 | 0.9340 | 0.9245 | 0.8857 | 0.8065 | 0.6667 | 0.5376 |

The slope of `-log(ratio)` is `5.85e-4`, `5.95e-4`, `5.97e-4` per sample on `[160, 320]`,
`[320, 640]`, `[640, 1000]`. Recentering needs `β = 2 artanh(x)/x` for `x = 2c/m - 1`: one value
for `m = 3` (`3 ln 2`) and `m = 4` (`2 ln 3`), two or more from `m = 5` on (`2.027` and `2.310` at
`m = 5`). Heuristic (Part D): from the uniform model a round reaches `x` with probability
`≈ e^{-m I(x)}`, and the tilted model then collapses with probability `≈ 2^{-m} e^{m log(2σ(|g(x) -
βx|))}`, `g = 2 artanh`; the exponent `κ = min_β sup_x (…) = 4.08e-4` at `β = 2.0575`. At
`β = 2` the maximizer is the edge `x ≈ ±0.9987`, and the edge term alone gives
`log(1 + e^{-e²}) = 6.18e-4`.

Three and four names, stray tilt, best `β*` in `[1, 5]`; `V_n` is the exact `E[T]` of the
flattening tilt (uniform model on the support after every round); `a(m, n)` is the support budget:

| `n` | `m` | `β*` | `E[T]*` | rounds at full support | `V_n` | `a(m, n)` | `n^{m-1}` | `E[T]*/2^{m-1}` |
|---|---|---|---|---|---|---|---|---|
| 3 | 12 | 2.7475 | 1931.12 | 19.99 | 2090.76 | 2177.75 | 177147 | 0.9429 |
| 3 | 20 | 2.6560 | 485244 | 132.1 | 525396 | 527613 | 1.16e9 | 0.9255 |
| 3 | 28 | 2.6033 | 1.24786e8 | 826.5 | 1.34246e8 | 1.34303e8 | 7.63e12 | 0.9297 |
| 4 | 12 | 3.1728 | 1934.9 | 5.0 | 2098.24 | 2209.32 | 4.19e6 | 0.9448 |

For `n ≥ 3` the run spends few rounds with all names and most of them on two names, so the best
delay tracks the two-name delay (at `m = 20`: ratio `0.9255` on three names, `0.9253` on two). On
a two-name face of `n` names the stray reward is `√(2/n)` times the two-name stray reward (direct
computation from `d_q(i)² = (1 - 2qᵢ + ‖q‖²)/n`; not formalized). Indeed `√(2/3)` times the
three-name `β*` equals the two-name `β*` to four digits: `2.1686` at `m = 20` and `2.1256` at
`m = 28` (two-name ratio `0.9297` at `m = 28`, as on three names).

Conjectures and open problems:
* Conjecture (numerics and a one-step large-deviation heuristic, not proved): on two names
  `sup_β E[T] = 2^{m-1} e^{-κ m + o(m)}` with `κ ≈ 4.1e-4` (optimal `β → 2.06`). A rigorous proof
  that `sup_β E[T] / 2^{m-1} → 0` needs a two-round collapse bound uniform in `β` and the model.
* For `n ≥ 3`, a lower bound of order `2^{m-1}` on the best stray-tilt `E[T]` is not proved
  (numerics: the ratio to `2^{m-1}` tracks the two-name ratio).
* Whether the flattening tilt is optimal among all support-preserving maps on `n ≥ 3` names.

## Concave diversities along one generation

Files `Supermartingale.lean`, `SupermartingaleDiversity.lean`, `SupermartingaleExample.lean`.
Hypotheses as named in each theorem: full support `0 < P y` everywhere; for the budgets also
`∑ P = 1`, one prompt at time `0`, scores fixed at time `N`.

| Result | Lean | Status |
|---|---|---|
| Supermartingale on a prefix filtration; expectation never rises | `IsSupermartingale`, `IsSupermartingale.sum_mul_le`, `IsSupermartingale.expect_antitone` | proved |
| A martingale is the conditional expectation of its next value | `IsMartingale.condExp_succ` | proved |
| **Result 1.** Conditional Jensen: if every coordinate of `M` is a martingale, `M ∈ C` and `φ` is concave on `C`, then `φ(M)` is a supermartingale | `concave_isSupermartingale` | proved |
| **Result 2.** Shannon entropy, Gini-Simpson `1 - ∑ qᵢ²`, binary deviance `2q(1-q)` of a vector martingale are supermartingales (Shannon needs `M ≥ 0`) | `shannon_isSupermartingale`, `giniSimpson_isSupermartingale`, `binaryAxisDeviance_isSupermartingale`, `concaveOn_shannonEntropy`, `concaveOn_binaryAxisDeviance` | proved |
| Result 2 on the pull of any characterization; profile entropy under a one-hot characterization | `pull_shannon_isSupermartingale`, `pull_giniSimpson_isSupermartingale`, `pull_binaryAxisDeviance_isSupermartingale`, `pull_profileEntropy_isSupermartingale` | proved |
| Counterexample: without one-hot axes the profile entropy can rise in expectation (two flips, scores `(1,0)` and `(1/14,1/14)`) | `profileEntropy_not_supermartingale` | proved |
| **Result 3, Gini-Simpson.** `E[GS(M_{t+1}) \| F_t] = GS(M_t) - E[‖M_{t+1}-M_t‖² \| F_t]`; unconditional form | `condExp_giniSimpson_step`; unconditional form is `expected_giniSimpson_fall` (`ForkLocalization.lean`) | proved |
| Result 3, binary deviance: fall is `2 E[(ΔM)² \| F_t]` | `condExp_binaryAxisDeviance_step` | proved |
| **Result 3, Shannon.** `E[H(M_{t+1}) \| F_t] = H(M_t) - E[KL(M_{t+1} ‖ M_t) \| F_t]` for `M ≥ 0`; unconditional form | `condExp_shannonEntropy_step`, `expected_shannon_fall` | proved (mutual-information reading not formalized) |
| Gini-Simpson falls sum to `n E[∂²]` (link to `deviance_budget`, Eq. B.32); one-hot: to `GS(⟨B⟩(x_0))` | `giniSimpson_fall_budget`; one-hot form from `pull_giniSimpson_budget_oneHot` with `expected_giniSimpson_fall` (`ForkLocalization.lean`) | proved (`n > 0` for the first) |
| Shannon falls sum to `H(⟨B⟩(x_0))` (link to `entropy_budget`, Eq. B.33), one-hot | `shannon_fall_budget` | proved |
| **Result 4.** Expected fall at step `t` is zero iff `M_{t+1} = M_t` on the whole cell (no fork), Gini-Simpson and Shannon | `giniSimpson_fall_eq_zero_iff`, `shannon_fall_eq_zero_iff`, `condExp_sum_sq_step_eq_zero_iff` | proved |
| Example: two fair flips, `b` = both heads: expected Gini-Simpson `3/8`, `1/4`, `0`, strictly falling; one path rises from `3/8` to `1/2` | `twoFlips_expected_giniSimpson`, `twoFlips_giniSimpson_strict`, `twoFlips_giniSimpson_rises_on_heads` | proved |
| Sanity: the hypotheses of Result 1 hold on two flips with a moving pull | `concave_hypotheses_nondegenerate` | proved |

## Stopping times and optional stopping

Files `StoppingTime.lean`, `OptionalStopping.lean`, `OptionalStoppingExample.lean`,
`ForkingSupport.lean`. A stopping time `τ ≤ N` decides at time `t` whether to stop from the prefix
of length `t`. `M_τ` is the text-by-text value `y ↦ M (τ y) y`. A function is known at `τ` when it
depends on `y` only through the prefix of length `τ y`.

| Result | Lean | Status |
|---|---|---|
| Bounded stopping time; what is known at `τ`; `{τ = t}`, `{τ ≤ t}`, `{t < τ}` known at `t`; `M_τ` and functions of `τ` known at `τ`; constants are stopping times | `PrefixFiltration.IsStoppingTime`, `PrefixFiltration.KnownAt`, `IsStoppingTime.known_eq`, `IsStoppingTime.known_le`, `IsStoppingTime.known_lt`, `knownAt_stopped`, `knownAt_comp_stop`, `IsStoppingTime.const`, `KnownAt.mono` | proved |
| The first time a prefix-decided condition holds, capped at `N`, is a stopping time | `PrefixFiltration.hitTime`, `isStoppingTime_hitTime`, `hitTime_lt_iff` | proved |
| `E[f \| F_τ]` and its defining property against every `g` known at `τ` | `PrefixFiltration.condExpAt`, `condExpAt_mul`, `condExpAt_knownAt` | proved, `P ≥ 0` |
| **Optional stopping, conditional form.** `E[M_N g] = E[M_τ g]` for `g` known at `τ`; text by text `E[M_N \| F_τ] = M_τ` | `IsMartingale.sum_mul_final_eq_stopped`, `IsMartingale.condExpAt_final_eq_stopped` | proved (text-by-text form needs `P > 0`) |
| **Optional sampling and stopping.** `E[M_τ g] = E[M_σ g]` for `σ ≤ τ`, `g` known at `σ`; `E[M_τ] = E[M_0]` | `IsMartingale.optional_sampling`, `IsMartingale.optional_stopping` | proved |
| Supermartingale: `E[X_τ g] ≤ E[X_σ g]` for `σ ≤ τ`, `g ≥ 0` known at `σ`; `E[X_τ] ≤ E[X_0]` | `IsSupermartingale.optional_sampling_le`, `IsSupermartingale.optional_stopping_le`, `sum_range_window` | proved, `P ≥ 0` |
| Maximal inequality from a stopping time: `λ E[g · 1{M reaches λ in [τ, N]}] ≤ E[g M_τ]` | `maximal_inequality_stopping` | proved, `M ≥ 0`, `P ≥ 0`, `g ≥ 0` known at `τ` |
| Sanity: two flips, `τ` = first head (not constant), `M_τ` is `1/2` or `0`, `E[M_τ] = 1/4`; `M_t - t` is a supermartingale with `E[X_τ] = -5/4 < 1/4` | `firstHeads_isStoppingTime`, `twoFlips_condExp_firstHeads`, `twoFlips_optional_stopping`, `twoFlips_supermartingale_stopping` | sanity check |
| Optional stopping fails for a bounded time that peeks one flip ahead: mean `3/8 ≠ 1/4` | `peekTime_not_isStoppingTime`, `optional_stopping_needs_stopping_time` | counterexample |
| Theorem 1 with nonnegative weights (texts of probability zero allowed): forking mass `E[b²] - p² ≤ p(1-p)`; forking steps `≤ p(1-p)/δ²` | `PrefixFiltration.condExp_of_known_of_pos`, `forking_mass_eq_of_nonneg`, `forking_mass_le_of_nonneg`, `expected_forkCount_le_of_nonneg`, `forkingSupport_hypotheses` | proved |

## Instances and bridges

| Item | Lean | Status |
|---|---|---|
| Axis of a Homogenization behavior characterization; default behavior shift `≤ √(KL/2)` | `axisBehavior`, `defaultBehavior_shift_le` | proved (`Bridges/BehaviorDynamics.lean`) |
| Reward rescaled to `[0,1]`; RLHF shift of the rescaled mean reward | `rescaledReward`, `rlhf_rescaledReward_shift_le` | proved |
| Membership indicator of a `LearningInTheLimit` language; probability shift and forking mass | `membershipBehavior`, `membership_probability_shift_le`, `membership_forking_mass` | proved |
| `V` is a `DiscreteLyapunov` function of the tilt map on the simplex with the `ℓ¹` metric, at the point mass on a unique maximizer | `xeno_discreteLyapunov`, `tiltMap_pointMass`, `dist_pointMass` | proved (`Bridges/BehaviorDynamicsLyapunov.lean`) |
| The point mass is `ε`-`δ` stable in the metric balls of the simplex | `xeno_epsilon_delta_stable` | proved, via the ball lemmas of `FunctorialDynamicsLyapunov` (not the sublevel filter) |
| Ties: the iterates converge to `q₀` conditioned on the argmax set, pointwise, in `ℓ¹` and in the simplex; the limit is a fixed point and depends on `q₀` | `tendsto_xeno`, `tendsto_l1_xeno`, `tendsto_iterate_tiltMap`, `tilt_argmaxCond` | proved (`Bridges/BehaviorDynamicsTies.lean`), `q₀` with full support, `t > 0` |
| Ties: the set `E_S` is `ε`-`δ` stable (`δ = ε`), its distance is `2 V`, and it attracts exactly the starts with `q₀(S) > 0` | `infDist_argmaxFace`, `infDist_iterate_le`, `argmaxFace_eps_delta_stable`, `tendsto_infDist_argmaxFace_iff`, `tiltMap_mapsTo_argmaxFace` | proved, `t ≥ 0` (attraction `t > 0`); metric form, not Wang's filters |
| Ties: each point of `E_S` is stable (pointwise and categorically, the distance to it is a Lyapunov function) | `contractsToward_of_mem`, `discreteLyapunov_of_mem`, `discreteStable_of_mem`, `isStable_of_mem` | proved, `t ≥ 0` |
| Ties: with two maximizers no point of `E_S` is asymptotically stable: every neighbourhood holds another fixed point of `E_S` | `not_attractive_of_mem`, `exists_mem_near` | proved (counterexample) |
| Ties, examples: rewards `(1,1,0)`; `(1/2,1/4,1/4)` tends to `(2/3,1/3,0)`; `(1/2,1/2-s,s)`, at distance `2s` from `(1/2,1/2,0)`, tends to a limit whose first entry is `1/(2(1-s)) ≠ 1/2` | `xeno_ties_sanity`, `xeno_ties_counterexample` | proved |
| Kalai et al. "Is-It-Valid" indicator is a `membershipBehavior` of the valid pairs | `iivScore_eq_membershipBehavior` | proved (`Bridges/HomogenizationHallucination.lean`) |
| Homogenization's `textDefault` at an unfinished `x` with `π(x \| ⊥) ≠ 0` is `condExp` for `textFiltration`; the literal `TextDefaultIsCondExp` holds exactly when every unfinished text has positive probability, and fails for the model of Fig. B.14 | `textDefault_eq_condExp`, `textDefaultIsCondExp_iff`, `toy_not_textDefaultIsCondExp` | proved (`Bridges/BehaviorDynamicsTextDefault.lean`, `...Toy.lean`); extra hypothesis `π(x \| ⊥) ≠ 0` |
| Theorems 1 and 2 for `textDefault` itself: martingale, forking mass, ever-reaches bound | `isMartingale_textDefault`, `textDefault_forking_mass_le`, `textDefault_ever_reaches_le` | proved, every output (finished or cut off) of positive probability |
| Homogenization's pull (Appendix B.7) is `condExp` per axis; deviance, entropy and convention budgets (B.9.2, B.9.7) | `pullProcess_isMartingale`, `deviance_budget`, `entropy_budget`, `convention_budget`, `lottery_eq_initial_share` | proved (`Homogenization/PopulationsBudgets.lean`) |
| Theorem 2 given a prefix, applied to the pull: a minority axis with share `p` ever becomes dominant with probability `≤ n p` (`2p` for two axes), when the scores add up to `1` and `P > 0` | `Bridges.condExp_reaches_le`, `Bridges.dominant_takeover_le` | proved (`Bridges/HomogenizationTakeover.lean`) |
| The takeover bounds from a stopping time; a share at most `a` at `τ` gives takeover probability `≤ n a` | `Bridges.dominant_takeover_le_stopping`, `Bridges.takeover_given_low_share_le` | proved (`Bridges/HomogenizationTakeoverStopping.lean`) |
| The hack probability of a swarm run, stopped at the first cheating round (SwarmCollusion target L11) | `SwarmCollusion.stopped_hack_mass_eq_hackRate`, `SwarmCollusion.Config.stopped_hack_mass_eq_hackRate` | proved (`SwarmCollusion/HackMartingale.lean`, `HackMartingaleRun.lean`) |

## Open

* `TextDefaultIsCondExp` is settled (rows above): the literal form needs every unfinished text to
  have positive probability. The upcrossing bound applies to `textDefault` through
  `textDefaultProcess_eq_condExp` but is not restated on it.
* Theorem 4 for a non-unique argmax set is closed in `XenoTies.lean` and
  `Bridges/BehaviorDynamicsTies.lean` (rows above). The set `E_S` is stable in the `ε`-`δ` form
  on metric neighbourhoods. Wang's neighbourhood filter of an invariant subsystem
  (`FunctorialDynamics`) is not instantiated for a set; the existing bridge covers a point only.
  The limit for a start without full support but with `q₀(S) > 0` is not stated (the attraction
  to `E_S` is).
* Theorem 4 under the whole-simplex reading: only a tilt with `t ≥ 0` is covered.
* Link of Theorem 5 to `CausalAbstraction/Approximate.lean`: Geiger et al. grade an abstraction by
  a similarity score (Definition 41), not by total variation. This is an analogy, not a theorem.
* Next step, functorial dynamics: stability of the point mass is stated for metric balls. The
  full equality of Wang's metric neighbourhood filter with the sublevel filter is not proved
  upstream. The prefix filtration as a functor from the prefix poset is not stated.
* The categorical Lyapunov notion has landed. It is used for the unique-maximizer case above.

## Shared code and bridges: Bayesian persuasion

`Bridges/PersuasionBehaviorDynamics.lean` puts a signal of Kamenica and Gentzkow on a two-time
prefix filtration. Receiver's posterior of an event is `condExp`, so `isMartingale_condExp` is
Bayes plausibility, and `maximal_inequality` gives the persuasion ceiling `μ₀(E)/θ`. The ceiling
signal attains it, so the maximal inequality is tight.

## Shared code and bridges: Mathlib coherence

`Coherence/Martingale.lean` turns a prefix filtration into a Mathlib `Filtration`
(`PrefixFiltration.toFiltration`). `condExp` is a version of Mathlib's `condExp`, `IsMartingale` is
exactly Mathlib's `Martingale`, and `IsSupermartingale` implies Mathlib's `Supermartingale` (the
converse needs full support). See `LeanInterp/Coherence/STATUS.md`.
