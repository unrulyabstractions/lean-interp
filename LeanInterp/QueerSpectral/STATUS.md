# Status: queer spectral

This folder gives the linear algebra behind one reading of the Xenoreproduction program: what an
archive keeps, erases and misreads, and what a device that acts on the archive can change. It
reuses the spectral homogenization library (`SpectralHomogenization`), the retraining library
(`BehaviorDynamics`), and the tilt bridges (`Bridges/HomogenizationTilt.lean`). The root module
`LeanInterp/QueerSpectral.lean` is imported from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`.

## Summary

We start from a conjecture: queerness lives outside the principal frequencies, the archive keeps
only those, and a model retrained on its own output collapses knowledge. The results here support
a sharper version.

**Distinctiveness belongs to the pair, and mass assigns it a side.** For two groups, the product
of the two nonzero eigenvalues is mass times **distinctiveness**: `λ₁ λ₂ = w₁ w₂ (1 - c²)`, where
`1 - c²` is the squared part of one direction orthogonal to the other. Neither eigenvalue alone is
mass times distinctiveness (`w₁ = w₂ = 1`, `c = 0.6` gives `λ₂ = 0.4`, not `0.64`). Distinctiveness
is symmetric in the two groups. Swapping the masses leaves the spectrum unchanged, so mass alone
decides which group the smaller eigenvalue follows. The larger eigenvalue is at least
`max(w₁, w₂)`, so the smaller is at most `min(w₁, w₂) (1 - c²)`. As `w₂ / w₁ → 0` the smaller
eigenvalue approaches `w₂ (1 - c²)`. Neither the bound nor the limit is formalized. At fixed masses
the sum of the eigenvalues is fixed, so the smaller eigenvalue rises with distinctiveness. A
power-ordered archive therefore loses near-copies first at fixed mass, and loses a distinctive
small group through its mass.

**An archive erases or misreads.** A compressing archive erases from the bottom of the spectrum.
Iterated, it widens every gap and erases the fainter of two components in finite time. A sampling
archive folds what lies outside its band onto a band signal, an **impostor** that produces the
same record.

**A device has limits.** Reweighting turns the top axis toward the heavier group. It never
reaches a direction that every record misses. Linear decodability is a fixed budget, so a margin
that gains it takes it from someone else. A margin survives best in a window where a learner can
read it and a corrector cannot.

* **Operator-induced norms (`OperatorNorm.lean`, `OperatorNormDynamics.lean`).** Rather than
  defining a norm from a dataset alone (such as its statistical mean), we define the induced norm
  of `p` relative to a named archive/update operator `T` as the fixed set or attracting limit of
  `T p`, separating frozen-`p` follower stability (`q ↦ T p q`) from coupled closed-loop dynamics
  (`p ↦ T p p`). Existence holds under named hypotheses (contractive, simplex-invariant contractive,
  idempotent, monotone, Doeblin) and fails without regularity. Fixed sets and attracting limits
  separate on tilts and periodic maps, and frozen-`p` attraction vs. coupled attractivity and
  Lyapunov stability separate in both directions (`dampedCoupledModeOp` and `swapDampedOp`, where
  `swapDampedOp` achieves full coupled global asymptotic stability). Single-point attraction is
  empty on tied data `(2/5, 2/5, 1/5)`, where `IsClosedMinimalAttractingSet` identifies the tied
  face while ruling out adding erased vertices like `dirac 2`. On one dataset on `Fin 3`, four
  formally `S₃`-equivariant and genuinely `p`-dependent operators (`copyPull`, `modeTilt 1`,
  `antiModeTilt 1`, and a `p`-weighted tilt `sampleModeTilt`) induce four pairwise distinct
  attracting norms (`four_data_dependent_ops_equivariant_and_dependent`), alongside external
  `p`-independent standards (`uniformPull`, `declaredTilt`).
  Without restricting the operator class, self-consistency is vacuous even for continuous
  `1/2`-contractive families on every nonempty closed subset `A` of the simplex; under the named
  plurality tilt `modeTilt β`, self-consistency characterizes uniformity on support, attracting
  self-consistency characterizes pure vertices (`β > 0`) and is empty for `β < 0` even where
  `Coalitions.visibilityMap` linearly attracts. Concrete bridges instantiate the framework on
  `ObliqueRecord.readingMap` (band fixed set), `Coalitions.visibilityMap`, `RLForLLM.gibbsPolicy`
  (definitional `rfl`), single-reading `allowedLaw` (genuinely idempotent) vs. multi-reading
  `readingLaw` (constant one-step readout vs. non-idempotent iteration). Structural limits are
  stated beside the theorems: fixed finite alphabet `Y`, single-point monism of point attractors,
  neutral vs. coercive updates, frozen vs. coupled dynamics, and operator equivariance under
  relabeling (`equivariant_attractingNorm_perm`, alongside the elementary relabeling remark
  `perm_invariant_cannot_separate`).

Power ranks components here. These results do not say which structures are queer. They say which
differences a power-ordered archive loses. The records are linear and the norms are fixed. Real
norms are selected by social power, redraw their own labels, and treat orientation as
constitutive. Each result marks where its reading stops.

## How to read

Start with `TwoGroup.lean` for the two-group spectrum and its product formula. Then read
`WaterFilling.lean` and `WaterFillingLoop.lean` for erasure, and `Aliasing.lean` and
`ObliqueRecord.lean` for misreading. `Reweighting.lean` and `Legibility.lean` state what a device
can and cannot do. `Coalitions.lean` links to the refit spectrum.

## Items

### Compression and the archive loop (`WaterFilling.lean`, `WaterFillingLoop.lean`)

| Statement | Lean | Known or ours | Status |
|---|---|---|---|
| Kept set, water rate `∑_{θ < s i} (1/2) log (s i/θ)`, rate of a profile | `keptSet`, `waterRate`, `codeRate`, `waterRate_eq_sum_min` | Known (Cover & Thomas 2006, Ch. 10) | definition, proved |
| T1. Reverse water-filling is optimal: `0 < D ≤ s`, `codeRate s D ≤ waterRate s θ` give `∑ min θ (s i) ≤ ∑ D i` | `waterFilling_optimal` | Known (Kolmogorov 1956; Cover & Thomas 2006, Thm. 10.3.3) | proved |
| T1w. Weighted form, kept iff `θ < w i s i`, distortion `θ / w i` | `waterFilling_optimal_weighted` | Known (weighted water-filling); finite form ours | proved |
| T1a(i). `s i ≤ θ` gives `T s i = 0`; an erased component stays zero | `archiveStep`, `archiveStep_eq_zero`, `archiveStep_zero` | Ours | proved |
| T1a(ii). `θ > 0`, `s i > s j > θ` give `T s i / T s j > s i / s j` | `archiveStep_ratio_lt` | Ours | proved |
| T1a(iii). Ties never break | `archiveStep_tie` | Ours | proved |
| T1 sanity: `(4, 1)` at level `2` with the profile `(3, 1)` | `waterFilling_hypotheses` | Check | proved |
| T1b. Two-component level `√(s₁ s₂) e^{-R}` is the water level when `s₁/s₂ < e^{2R}` | `twoLevel`, `twoLevel_lt`, `twoLevel_waterRate` | Ours | proved |
| T1b. `r' - 1 ≥ (r - 1)/(1 - e^{-R})` | `twoLevel_ratio_gain` | Ours | proved |
| T1b corollary. A first round `t` with `s₁/s₂ ≥ e^{2R}`, both components positive before it; at `t` the fainter one lies below the one-component level | `twoStep`, `twoRatio`, `twoStep_invariant`, `twoComponent_erased`, `exp_two_mul_le_iff` | Ours | proved |
| T1b sanity: `(2, 1)` at rate `1` | `twoLevel_hypotheses` | Check | proved |
| T1c. Relative weights `1/s i`: level `e^{-2R/n}` keeps every component at rate `R`, and `T s = (1 - e^{-2R/n}) s` | `weightedArchiveStep`, `relativeWeights_level`, `relativeWeights_step`, `relativeWeights_hypotheses` | Ours | proved |
| T1d. Outside source at `α = 0`: the fixed point keeps only components the one-shot code keeps | `waterRate_lt_of_lt`, `outsideSource_kept_subset` | Ours | proved |
| T1d sanity: source `(4, 1)`, `ρ = 1/2`, fixed point `(3, 1/2)` at level `1`, one-shot level `4/3` | `outsideSource_hypotheses` | Check | proved |

### Aliasing and misreading (`Aliasing.lean`, `ObliqueRecord.lean`)

| Statement | Lean | Known or ours | Status |
|---|---|---|---|
| Decimation, `ω_N`, Mathlib's `ZMod.dft` as a sum of powers, orthogonality of roots of unity | `decimate`, `rootN`, `sum_zmod_eq_sum_range`, `dft_eq_sum_range`, `sum_rootN_pow` | Known (discrete Fourier analysis) | definition, proved |
| T2. `Y k = (1/L) ∑_{r<L} X (k + r K)` on `ZMod (K L)` | `dft_decimate` | Known (Nyquist-Shannon discrete aliasing) | proved |
| T2 corollary. A spectrum vanishing at `k + r K`, `0 < r < L`, is recorded as `X k / L` | `dft_decimate_of_band` | Known (discrete Nyquist sampling) | proved |
| T2 sanity: the constant signal on `ZMod 4` meets the band hypothesis | `dft_const_eq_zero`, `dft_decimate_of_band_hypotheses` | Check | proved |
| T2a. `Π = (A|_B)⁻¹ ∘ A` for a record bijective from the band onto its range; `A (Π q) = A q` | `bandRecord`, `readingMap`, `record_readingMap` | Known (oblique projection) | definition, proved |
| T2a. `Π ∘ Π = Π`, range `B`, kernel `ker A`, unique split `q = b + k` | `readingMap_idem`, `range_readingMap`, `ker_readingMap`, `existsUnique_split` | Known (linear algebra of oblique projections) | proved |
| T2a sanity: on `ℝ²` the record `x + y` with band the first axis reads `(0, 1)` as `(1, 0)` | `sumRecord_bijective`, `readingMap_example` | Check | proved |

### Two groups (`TwoGroup.lean`)

| Statement | Lean | Known or ours | Status |
|---|---|---|---|
| T3. `M = w₁ u uᵀ + w₂ v vᵀ`, `G`, `M = A Aᵀ`, `Aᵀ A = G` | `twoGroupMatrix`, `twoGroupGram`, `twoGroupFactor`, `twoGroupFactor_mul_transpose`, `twoGroupFactor_transpose_mul` | Known (Gram / outer-product factorization) | definition, proved |
| T3. `X² χ_M = X^d χ_G` | `twoGroup_charpoly` | Known (Sylvester determinant / `charpoly_mul_comm'`) | proved |
| T3. `det G = w₁ w₂ (1 - c²)`, `tr G = w₁ + w₂`, `χ_G = X² - (w₁ + w₂) X + w₁ w₂ (1 - c²)` | `twoGroupGram_det`, `twoGroupGram_trace`, `twoGroupGram_charpoly` | Elementary; pair-distinctiveness reading ours | proved |
| T3 sanity: `u = e₀`, `v = (e₀ + e₁)/√2`, masses `3`, `1` | `twoGroup_hypotheses` | Check | proved |
| T3a, two groups. `A₁ᵀ A₂ = 0` gives `X^{r₁+r₂} χ_M = X^d χ(w₁ A₁ᵀA₁) χ(w₂ A₂ᵀA₂)` | `orthogonalMixture_charpoly` | Known (block-diagonal Gram spectrum) | proved |
| T3a, any number of groups | `OrthogonalMixtureCharpoly` | Known (generalizes T3a) | open (named Prop) |
| T3b. Eigenpairs `(1 + c, (1, 1))`, `(1 - c, (1, -1))`, inverse, readout variance `σ²/(1 - c²)` | `overlapMatrix`, `overlap_mulVec_plus`, `overlap_mulVec_minus`, `overlap_inv`, `dualReadout_variance`, `dualReadout_example` | Known (2×2 collinearity / OLS variance inflation) | proved (eigenvectors not normalized) |
| T3c. `uᵀ (Σ + k u uᵀ)⁻¹ u = s/(1 + k s)` | `filterScore_rankOne` | Known (Sherman-Morrison 1950) | proved (`Σ` invertible, `1 + k s ≠ 0`) |

### Reweighting (`Reweighting.lean`, `ReweightingTilt.lean`)

| Statement | Lean | Known or ours | Status |
|---|---|---|---|
| T4. `p ≥ 0`, `q k = 0` whenever `p k = 0`: `ker M_p ⊆ ker M_q` | `weightedMoment`, `weightedMoment_mulVec`, `weightedMoment_mulVec_eq_zero`, `weightedMoment_hypotheses` | Elementary (support monotonicity of PSD sums) | proved (`q` of any sign) |
| T4 for tilts, through `tilt_eq_zero_of_eq_zero` | `weightedMoment_tilt_mulVec_eq_zero`, `weightedMoment_tilt_example` | Ours (bridge) | proved |
| T4a. Top eigenvector `x` of `w₁ u uᵀ + w₂ v vᵀ`, `0 < |c| < 1`: `|⟨x, u⟩| < |⟨x, v⟩| ↔ w₁ < w₂` | `topEigen_closer_iff` | Elementary; reading ours | proved ("top" as a hypothesis: no eigenvalue exceeds `λ`) |
| T4a with the top root `λ₊ = (w₁ + w₂ + √D)/2` named; every eigenvalue is at most `λ₊`, and `λ₊` is attained | `twoGroupTop`, `twoGroupTop_root`, `lt_twoGroupTop`, `twoGroupTop_eigen`, `eigenvalue_le_twoGroupTop`, `topEigen_closer_iff_of_top` | Elementary | proved |
| T4a sanity: `u = (1, 0)`, `v = (4/5, 3/5)`, masses `2`, `7`, `λ₊ = 42/5`, `x = (7, 4)` | `topEigen_hypotheses` | Check | proved |
| T4b. `det (T S_m Tᵀ - μ T S_n Tᵀ) = (det T)² det (S_m - μ S_n)`; roots survive invertible linear re-encoding; swapping inverts nonzero roots; identically singular for any two rank-one groups in any `d ≥ 3` | `det_pencil_congr`, `pencil_root_congr_iff`, `pencil_root_swap_iff`, `rankOne_pencil_det_zero`, `rankOne_pencil_det_zero_three`, `pencil_hypotheses` | Known (generalized eigenvalue congruence); singular-pencil theorem ours | proved (requires two named groups and invertible linear `T`; general rank-one singularity proved for all `d ≥ 3`) |

### Legibility (`Legibility.lean`)

| Statement | Lean | Known or ours | Status |
|---|---|---|---|
| T5. `∑ s i W_iᵀ M⁻¹ W_i = m` for `M = W diag(s) Wᵀ` | `decodability`, `sum_decodability`, `decodability_example` | Known (trace of projection / leverage sum) | proved (`M` invertible; `s` of any sign) |
| T5a. `(∃ x > 0, S x > 1 - κ) ↔ κ ρ_C > (1 - κ) ρ_L`; super-threshold region is the unbounded ray `(x₀, ∞)` with `x₀ = (1 - κ)ρ_Lρ_C / (κρ_C - (1 - κ)ρ_L)`, `S(x) → 1 - κ` as `x → ∞`; strictly increasing on `(0, x*]`, unique strict global maximum at `x* = x₀ + √((x₀ + ρ_L)(x₀ + ρ_C)) > x₀`, and strictly decreasing on `[x*, ∞)` | `survival`, `survival_sub_eq`, `legibilityWindow_iff`, `survival_gt_iff_ray`, `tendsto_survival_atTop`, `survivalPeak`, `survivalPeak_gt_threshold`, `survival_le_peak`, `survival_lt_peak`, `survival_strictMono_before_peak`, `survival_strictAnti_past_peak`, `legibilityWindow_example` | Ours (elementary rational calculus) | proved (`κ < 1` for `legibilityWindow_iff`/`survival_le_peak`/`survival_strictAnti_past_peak`; `κ ≤ 1` for `survivalPeak_gt_threshold`/`survival_lt_peak`/`survival_strictMono_before_peak`, `ρ_L, ρ_C > 0`) |
| T5b, isotropy by rotation. `(1/q) ∑_j (R_j x)(R_j x)ᵀ = (|x|²/2) I` for `q ≥ 3` | `rot`, `sum_cos_sin_double`, `rotationAverage_isotropic` (deprecated alias `rotationAverage_eq`), `rotationAverage_example` | Known (discrete circular design / second-moment isotropy) | proved; hides direction from second-moment observers only (the radius and higher moments still leak) |

### Co-presence and the visibility map (`Coalitions.lean`)

| Statement | Lean | Known or ours | Status |
|---|---|---|---|
| T6. `E D_d(p_t) = (∏_{j<d}(1 - j/m))^t D_d(p₀)`, `D_d` the chance that `d` draws are distinct | `coPresence_refit`, `coPresence_refit_example` | Known (Wright-Fisher factorial moments); restatement ours | proved (from `retrainExpect_orderDiversity` and `refitEigenvalue_eq_prod`; stated for `D_d`, and the identity `D_d = d! e_d` is not formalized) |
| T7. `V_β(l)_i ∝ l i e^{-β l i}`; uniform state is fixed; at the uniform state on `k` structures, each tangent direction `h` (`∑ h = 0`) is multiplied by `1 - β/k`, with `|1 - β/k| < 1 ↔ 0 < β < 2k` (nontrivial tangent directions require `k ≥ 2`) | `visibilityMap`, `visibilityMap_uniform_fixed`, `hasDerivAt_visibilityMap_uniform`, `visibilityMap_multiplier_abs_lt_one_iff`, `visibilityMap_hypotheses` | Ours (directional linearization along tangent lines; for `k ≥ 2`, `β < 0` linearly repels and matches `modeTilt (-β)`) | proved (directional derivative along tangent lines, not Fréchet derivative or nonlinear local stability) |

### Operator-induced norms (`OperatorNorm.lean`, `OperatorNormDynamics.lean`)

| Statement | Lean | Known or ours | Status |
|---|---|---|---|
| Definitions: point mass, uniform vector, fixed set, full-support and globally attracting norms, simplex-invariant variants, attracting sets, closed minimal attracting sets, permutation equivariance, data dependence, frozen-`p` self-consistency | `dirac`, `dirac_isProbabilityVector`, `dirac_inj`, `uniformVec`, `uniformVec_isProbabilityVector`, `uniformVec_pos`, `fixedNorm`, `IsFullSupportAttractingNorm`, `IsGlobalAttractingNorm`, `PreservesSimplex`, `IsSimplexFullSupportAttractingNorm`, `IsSimplexGlobalAttractingNorm`, `IsFullSupportAttractingSet`, `IsClosedMinimalAttractingSet`, `IsPermEquivariant`, `DependsOnData`, `IsSelfConsistent`, `IsAttractingSelfConsistent` | Ours | definitions, proved |
| Existence under named hypotheses: contractive (Banach 1922) including simplex-invariant form (ambient `Y → ℝ` contraction), idempotent, monotone on a complete lattice (Knaster-Tarski), Doeblin lazy Markov smoother (`ℓ¹` contraction), damped pull | `existsUnique_attractingNorm_of_contracting`, `isClosed_isProbabilityVector`, `existsUnique_simplexGlobalAttractingNorm_of_contracting`, `fixedSet_eq_range_of_idempotent`, `fixedSet_nonempty_of_idempotent`, `exists_fixedNorm_of_monotone`, `l1Dist`, `IsColStochastic`, `applyKernel`, `doeblinOp`, `doeblinOp_existsUnique_attractingNorm`, `dampedPull`, `dampedPull_isGlobalAttractingNorm` | Known (Banach 1922; Knaster-Tarski; Doeblin contraction); simplex packaging ours | proved; sanity `existence_hypotheses_sanity`, `doeblinOp_sanity`, `doeblinOp_nontrivial_sanity` |
| Failure without regularity: a threshold-flipping map on `Fin 2` has empty fixed set | `flipThresholdOp`, `exists_empty_fixedNorm` | Ours | proved |
| Fixed sets vs. attracting limits: `tiltOp` preserves `Δ(Y)` and fixes every vertex while full-support iterates converge only to the unique maximizer; `swapOp` fixes `(1/2, 1/2)` without attracting | `tiltOp`, `iterate_tiltOp`, `dirac_mem_fixedNorm_tiltOp`, `tiltOp_preservesSimplex`, `tiltOp_isFullSupportAttractingNorm_dirac`, `tiltOp_isSimplexFullSupportAttractingNorm_dirac`, `fixedNorm_ne_attractingNorm_tiltOp`, `swapOp`, `swapOp_unique_fixed_not_attracting` | Ours | proved |
| Operator-relativity, equivariance, and minimal set attraction: `sampleData = (1/2, 3/10, 1/5)` induces four distinct norms under `copyPull`, `modeTilt`, `uniformPull`, `declaredTilt 2`, and under four formally `S₃`-equivariant and `p`-dependent operators (`copyPull`, `modeTilt 1`, `antiModeTilt 1`, `sampleModeTilt`); equivariant operators transport attracting norms under relabeling (`perm_invariant_cannot_separate` is an elementary relabeling remark); on `tiedData = (2/5, 2/5, 1/5)` the tied face is a closed minimal attracting set ruling out `S ∪ {dirac 2}` | `copyPull`, `modeTilt`, `antiModeTilt`, `sampleModeTilt`, `uniformPull`, `declaredTilt`, `sampleData`, `same_data_four_distinct_norms`, `same_data_four_data_dependent_norms`, `four_data_dependent_ops_equivariant_and_dependent`, `equivariant_attractingNorm_perm`, `perm_invariant_cannot_separate`, `tiedData`, `tiedData_no_attractingNorm`, `tiedData_attractingSet_face`, `tiedData_closedMinimalAttractingSet_face` | Ours (`perm_invariant_cannot_separate` elementary remark) | proved |
| Strong vacuity without restricting the operator class: any nonempty subset `A` of the simplex is the exact self-consistent set of a `0`-contractive family; joint continuity forces closedness (nonemptiness is Brouwer's theorem, not formalized here), and every nonempty closed `A` is realized by a continuous `1/2`-contractive family | `exists_contractive_selfConsistent_set_eq`, `every_probVec_attractingSelfConsistent`, `isClosed_selfConsistent_of_continuous`, `exists_continuous_halfContractive_selfConsistent_set_eq`, `vacuity_sanity` | Ours | proved |
| Non-vacuity under named operators: for `modeTilt β` (`β ≠ 0`), self-consistency holds iff `p` is constant on its support; for `β > 0`, frozen-`p` attracting self-consistency holds iff `p = dirac k`; for `β < 0`, frozen-`p` attracting self-consistency is empty; three-way separation on `Fin 3`; fixed-anchor uniqueness | `isSelfConsistent_modeTilt_iff`, `isAttractingSelfConsistent_modeTilt_iff`, `modeTilt_neg_no_attractingSelfConsistent`, `modeTilt_three_way_separation`, `isSelfConsistent_fixedAnchor_iff` | Ours | proved |
| Frozen-`p` vs. coupled closed-loop dynamics (`OperatorNormDynamics.lean`): separates attractivity from Lyapunov stability; `dampedCoupledModeOp` is globally simplex-preserving, jointly continuous on `Δ(Fin 2) × ℝ²`, frozen-attracting, and strictly 1-step repelling under `coupledStep`; `swapDampedOp` is coupled globally asymptotically stable while failing frozen-`p` attraction; `visibilityMap` equals `coupledStep (modeTilt (-β))` and fixes uniform and vertex states | `coupledStep`, `IsCoupledLocallyAttracting`, `IsCoupledGlobalAttracting`, `IsCoupledLyapunovStable`, `IsCoupledGloballyAsymptoticallyStable`, `dampedCoupledModeOp_frozen_attracting_coupled_repelling`, `dampedCoupledModeOp_simplex_continuous_and_repelling`, `swapDampedOp_coupled_attracting_frozen_nonattracting`, `swapDampedOp_globallyAsymptoticallyStable`, `visibilityMap_eq_modeTilt_coupledStep`, `visibilityMap_fixed_uniform_and_dirac` | Ours | proved |
| Concrete `LeanInterp` bridges (`OperatorNormDynamics.lean`): `ObliqueRecord.readingMap` fixed set equals the band `(B : Set V)`; `tiltOp` is definitionally (`rfl`) `RLForLLM.gibbsPolicy` at `1/β` (temperature correspondence for `β ≠ 0`); `allowedLaw` (single reading) is genuinely idempotent, whereas `readingLaw_isSimplexGlobalAttractingNorm` is a constant one-step readout and iterating multi-reading `readingLaw` is non-idempotent and concentrates on `Y \ ⋃ R` | `readingMap_fixedSet_eq_range`, `readingMap_fixedSet_eq_band`, `tiltOp_eq_gibbsPolicy`, `readingLaw_isSimplexGlobalAttractingNorm`, `allowedLaw_idempotent`, `readingLaw_iter_not_idempotent` | Ours (bridges) | proved |

## Hypotheses added or dropped

* T1d: the one-shot level `θ₀` needs no positivity; the hypothesis was dropped.
* T3c: `Σ` invertible and `1 + k s ≠ 0`, both needed for the inverse to exist.
* T4: the new weights `q` may have any sign; only `p ≥ 0` is used.
* T4a: "top eigenvector" is the hypothesis that no eigenvalue exceeds `λ`. The named version
  `topEigen_closer_iff_of_top` replaces it by `λ = λ₊`.
* T5: "rank `m`" is replaced by invertibility of `M`; positivity of `s` is not needed.
* T5a: `κ ≥ 0` is not needed.

## Open

* `OrthogonalMixtureCharpoly`: T3a for any finite number of groups.

## Not targets

The gaussian channel rate-distortion theorem, the BBP transition, and continuous data processing
stay cited. The water-filling results prove the arithmetic of the optimal code, not that it is
optimal among all channels.

## Shared code and bridges

* `coPresence_refit` restates `SpectralHomogenization.retrain_orderDiversity` for this folder; the
  case `d = 2` is `BehaviorDynamics.retrain_giniSimpson_iterate`.
* `weightedMoment_tilt_mulVec_eq_zero` reads `Bridges.tilt_eq_zero_of_eq_zero` geometrically.
* Related, not bridged: the outside source of T1d plays the role of the uniform mixing in
  `ModelCollapse.smoothed_diversity_persists`.
