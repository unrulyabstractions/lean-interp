# Status: Intrinsic Structure: Spectral Identifiability for Mechanistic Interpretability

Paper: Dhor and Chen, arXiv 2608.10172v1 ("DC" below). No `sorry`, no new axiom, no
`native_decide`. Built on Mathlib only, plus one bridge to `FunctorialDynamics`.

**Status words.** **proved**: a complete Lean proof. **conditional**: a complete Lean proof from a
named `def … : Prop` hypothesis that is listed under "Open". **defined**: a definition.
**counterexample**: a Lean proof that a printed claim fails, on an instance meeting every
hypothesis the paper states. **sanity check**: a concrete instance showing the hypotheses of a
theorem can hold.

**Encoding.**
* Matrices are `Matrix (Fin N) (Fin N) ℂ` with the `ℓ²` operator norm
  (`Matrix.Norms.L2Operator`). Eigenvalues are a tuple `a : Fin N → ℂ` whose multiset is the
  roots of the characteristic polynomial (`IsEigenvalueTuple`). The spectral distance is the
  optimal matching distance `min_π max_k |a_k - b_{π k}|`.
* A finite realisation holds **pointwise** for every state, where DC asks it `μ`-almost everywhere.
  Pointwise is the stronger hypothesis. The deterministic results do not depend on the
  difference.
* Section 6 is proved for the decoupled estimator `Ĉ Ĝ⁻¹` of DC Section 6.4. DC passes to the
  joint EDMDc estimator through a remainder `R_M` (41) absorbed into the constant; that step is
  not formalized.

## Definitions (DC Sections 3 and 4)

| Item | Lean name | File | Status |
|---|---|---|---|
| Controlled depth recurrence, residual layer map (Def 4.1) | `depthLayerMap`, `trajectory` | `Basic.lean` | defined |
| Controlled Koopman operator (Def 4.4), at one control | `koopman`, `koopmanAt` | `Basic.lean` | defined |
| Dictionary span, Koopman-invariant subspace (Def 4.3, 4.5) | `coordinate`, `dictionarySpan`, `KoopmanInvariant` | `Basic.lean` | defined |
| Dictionary richness (Def 3.2, Assumption 1) | `DictionaryRich` | `Basic.lean` | defined |
| Finite Koopman realisation (Def 4.6), read-out (Def 4.7) | `IsKoopmanRealisation`, `readout` | `Basic.lean` | defined |
| The lift is linear in depth: `Ψ(x_ℓ) = A^ℓ Ψ(x₀) + Σ A^{ℓ-1-j} B u_j` | `lift_step`, `lift_trajectory` | `Basic.lean` | proved |
| A nonlinear layer with an exact three-function realisation | `quadraticExample` | `Basic.lean` | sanity check |
| EDMDc estimator, closed form (15) with `γ = 0` (Def 4.8) | `snapshotX`, `snapshotY`, `snapshotU`, `edmdc`, `edmdcA`, `edmdcB` | `Estimator.lean` | defined |
| Empirical Gramians (38) | `empiricalGram`, `empiricalCross` | `Estimator.lean` | defined |
| Spectral identifiability (Def 3.3) | `SpectrallyIdentifiable` | `Identifiability.lean` | defined |
| Eigenvalue tuple, optimal matching distance, its metric properties | `IsEigenvalueTuple`, `matchingDistance`, `matchingDistance_triangle`, `exists_isEigenvalueTuple` | `Matching.lean` | defined, proved |
| Condition number `κ₂(V)`, separation (Assumption 3, (21)), class `A(Δ, κ₀)` (34) | `conditionNumber`, `IsSeparated`, `InSpectralClass` | `Spectrum.lean` | defined |
| Spectral distance of two matrices; triangle inequality | `spectralDistance`, `spectralDistance_eq`, `spectralDistance_triangle` | `Spectrum.lean` | defined, proved |

## Coordinate-freeness and the realisation (DC Section 5)

| Item | Lean name | File | Status |
|---|---|---|---|
| Lemma 5.2: under richness the pointwise matrix `A_u` exists and is unique | `exists_realisesAt`, `exists_unique_realisesAt`, `koopmanInvariant_iff_exists_realisesAt` | `Realisation.lean`, `Averaged.lean` | proved |
| Lemma 5.3: a change of dictionary `Ψ' = T Ψ` gives `A'_u = T A_u T⁻¹`, and `(A, B) ↦ (T A T⁻¹, T B)` | `realisesAt_basisChange`, `isKoopmanRealisation_basisChange`, `averagedMatrix_basisChange` | `Realisation.lean`, `Averaged.lean` | proved |
| Richness is preserved by a change of dictionary; the span is unchanged | `dictionaryRich_basisChange`, `dictionarySpan_basisChange` | `Realisation.lean` | proved |
| Theorem 5.1 (c): the spectrum (and the characteristic polynomial) is invariant under change of coordinates | `charpoly_basisChange`, `spectrum_basisChange` | `Realisation.lean` | proved |
| Theorem 5.1 (c), span level: two dictionaries with the same span give the same characteristic polynomial | `exists_basisChange_of_dictionarySpan_eq`, `charpoly_eq_of_dictionarySpan_eq` | `Realisation.lean` | proved |
| Theorem 5.1 (a): the averaged matrix `A = E_ν[A_u]` represents the averaged Koopman operator, and is unique | `averagedKoopman`, `averagedMatrix`, `averagedMatrix_mulVec`, `averagedMatrix_unique` | `Averaged.lean` | proved |
| Theorem 5.1 (d), Lemma 5.4: a left eigenvector of `A` gives an eigenfunction of the averaged Koopman operator | `averagedKoopman_eigenfunction` | `Averaged.lean` | proved |
| Pointwise Koopman eigenvalue from a determinant condition | `hasEigenvalue_koopmanAt` | `Averaged.lean` | proved |
| Example: a control-dependent realisation, its eigenvalue `1`, the averaged eigenfunction under a fair coin | `quadratic_realisesAt`, `quadraticRich`, `quadratic_hasEigenvalue_one`, `quadratic_averaged_eigenfunction` | `RealisationExamples.lean` | sanity check |

## Identifiability (DC Section 6)

| Item | Lean name | File | Status |
|---|---|---|---|
| Exact recovery: under an exact realisation and a full-row-rank design, EDMDc returns `(A, B)` with no error | `snapshotY_eq`, `edmdc_exact`, `edmdcA_exact`, `decoupled_exact`, sanity `linearExample_exact` | `Estimator.lean` | proved |
| Lemma 6.4 core: `Ĉ Ĝ⁻¹ - A = ΔC Ĝ⁻¹ - A ΔG Ĝ⁻¹` (45), Weyl, `‖Ĝ⁻¹‖ ≤ 2/η`, the bound (46) | `leastSquares_identity`, `IsCoercive.of_norm_sub_le`, `IsCoercive.norm_inv_le`, `leastSquares_stability`, `estimator_error_le` | `Perturbation.lean`, `Identifiability.lean` | proved |
| Bauer–Fike: every eigenvalue of `Â` lies within `κ₂(V) ‖Â - A‖` of an eigenvalue of `A` | `bauerFike`, `bauerFike_eigenvalueTuple` | `Perturbation.lean` | proved |
| Eigenvalues are bounded by the operator norm | `norm_le_of_eigenvalue` | `Perturbation.lean` | proved |
| Theorem 6.1 (i), deterministic core: on the Gramian event, the spectral distance is at most `κ₀ (2/η)(1 + ‖A‖) ε` | `spectralDistance_le_of_close`, `spectralDistance_bound_prob` | `Identifiability.lean` | conditional on `MatchingUnderGap` |
| Theorem 6.1 (i) with the threshold (35) and the rate (36), `c₀ = 16 c₃²`, `c₁ = 2 c₃` | `spectral_identifiability` | `IdentifiabilityRate.lean` | conditional on `MatchingUnderGap` and `GramianEvent` (the conclusion of Lemma 6.3) |
| The threshold (35) implies condition (42) of Lemma 6.4, for `N ≥ 2`, via `Δ ≤ 2 ‖A‖` | `separation_le_two_norm`, `threshold_conditions` | `IdentifiabilityRate.lean` | proved |
| Theorem 6.8 (gap-free) with threshold (54) and rate (56) | `spectralDistance_le_of_close_gapFree`, `spectralDistance_bound_prob_gapFree`, `gapFreeThreshold_condition`, `spectral_identifiability_gapFree` | `Identifiability.lean`, `IdentifiabilityRate.lean` | conditional on `GapFreeMatching` and `GramianEvent` |
| Deterministic hypotheses hold with a non-zero error | `close_hypotheses_nondegenerate` | `IdentifiabilityRate.lean` | sanity check |
| Lemma 6.5 as printed (unique permutation) | `MatchingUnderGapUnique`, `not_matchingUnderGapUnique` | `MatchingCounterexample.lean` | counterexample |
| Lemma 6.5 for an estimate with distinct eigenvalues | `MatchingUnderGapUniqueSimple`, `MatchingUnderGapUnique.toSimple`, `triangle_hypotheses`, `triangle_matching_iff`, `not_matchingUnderGapUniqueSimple` | `MatchingCounterexampleSimple.lean` | counterexample |

## Optimality and robustness (DC Section 7)

| Item | Lean name | File | Status |
|---|---|---|---|
| Le Cam two-point bound with the pointwise minimum of densities | `leCam_two_point`, `leCam_two_point_max` | `Minimax.lean` | proved |
| The two-point family lies in `A(Δ, κ₀)` and is exactly `ε` apart | `twoPointPerturbation`, `twoPoint_mem_class`, `spectralDistance_twoPoint` | `Minimax.lean` | proved |
| Theorem 7.1: risk at least `ε/4`, and `σ / (8 √(g₁ M))` | `minimax_lower_bound`, `minimax_lower_bound_rate`, `quarter_twoPoint_ge_rate` | `Minimax.lean` | conditional on `GaussianTwoPointCloseness` for the data densities at hand (the Gaussian model (57) is not encoded) |
| Hypotheses of Theorem 7.1 hold; Le Cam overlap on a concrete pair | `twoPoint_hypotheses_nondegenerate`, `leCam_overlap_example` | `Minimax.lean` | sanity check |
| Scalar median of means: a median is close when more than half the blocks are; Chebyshev per block; Hoeffding over blocks, `exp(-K/8)` | `abs_sub_le_of_isMedian`, `badBlock_prob_le_quarter`, `median_concentration`, `median_concentration_delta` | `MedianOfMeans.lean` | proved |
| Theorem 7.2: Minsker's bound for both Gramians gives the concentration event; the conclusions of Theorems 6.1 (i) and 6.8 follow | `medianOfMeans_gramianEvent`, `heavyTailed_identifiability`, `heavyTailed_identifiability_gapFree` | `HeavyTailed.lean` | conditional on `MinskerGeometricMedianBound` and `MatchingUnderGap` or `GapFreeMatching` |
| Median and probabilistic hypotheses hold for three skewed coins | `medianOfMeans_nondegenerate`, `median_concentration_hypotheses_nondegenerate` | `MedianOfMeans.lean` | sanity check |

## The dissociation (DC Section 8)

| Item | Lean name | File | Status |
|---|---|---|---|
| Principal and modal directions coincide (one orthonormal basis of common eigenvectors of `Σ` and `A`) | `PrincipalAndModalCoincide` | `Dissociation.lean` | defined |
| Theorem 8.1, general form: coincidence forces `A` normal | `isStarNormal_of_coincide`, `not_coincide_of_not_isStarNormal` | `Dissociation.lean` | proved |
| Theorem 8.1 as printed | `modal_principal_dissociation` | `Dissociation.lean` | proved |
| Coincidence forces `κ₂(V) = 1` for the unitary eigenbasis | `conditionNumber_eq_one_of_coincide` | `Dissociation.lean` | proved |
| Converse: `A` normal and the noise diagonal in its eigenbasis (white noise `Q = I` in particular) give coincidence | `coincide_of_normal_of_noise_diagonal`, `coincide_of_normal_of_white_noise` | `DissociationConverse.lean` | proved |
| Converse fails for correlated noise: `A = diag(1/2, 0)` normal, `Q = [[3,1],[1,3]]`, `Σ = [[4,1],[1,3]]` | `normal_but_not_coincide` | `DissociationExamples.lean` | counterexample (to the converse, which DC does not claim) |
| A non-normal stable `A` meeting every hypothesis of Theorem 8.1 | `nonNormalExample_hypotheses`, `nonNormalExample_not_coincide` | `DissociationExamples.lean` | sanity check |

## Findings

1. **Lemma 6.5 is false as printed.** It claims a *unique* permutation. With `A = diag(0, 1)`,
   `V = I`, `κ₀ = 1`, `Δ = 1` and `Â = (1/2) I`, the hypothesis `‖Â - A‖ ≤ Δ/(2κ₀)` holds with
   equality, and both permutations satisfy (47) (`not_matchingUnderGapUnique`). The proof's step
   "each `λ̂` lies within `Δ/2` of a unique `λ_k`" fails at distance exactly `Δ/2`. Existence of a
   permutation is not refuted; it is the open item `MatchingUnderGap`, which is all Theorem 6.1
   uses. A strict inequality in the hypothesis repairs uniqueness (a paper argument, not
   formalized). In this example `Â` has a repeated eigenvalue. The failure does not need one:
   with `A = diag(0, 1, ω)`, `ω = e^{iπ/3}`, `V = I`, `κ₀ = Δ = 1` and `Â` the diagonal of the
   three edge midpoints `(1/2, (1 + ω)/2, ω/2)`, every hypothesis holds, `‖Â - A‖ = 1/2 = Δ/(2κ₀)`,
   the eigenvalues of `Â` are distinct, and exactly two bijections satisfy (47): the identity and
   the rotation `0 ↦ 1 ↦ 2 ↦ 0` (`triangle_hypotheses`, `triangle_matching_iff`). So Lemma 6.5 is
   false even read as "unique up to repeated eigenvalues of `Â`"
   (`not_matchingUnderGapUniqueSimple`).
2. **A step in the proof of Lemma 6.6 fails at the same boundary.** The proof says `λ̂` lies
   strictly inside the circle of radius `Δ/2` and `‖(zI - Â)⁻¹‖ ≤ 4κ₀/Δ` on it. In the example,
   `z = 1/2` is on the circle and `zI - Â` is singular (`resolvent_singular_on_contour`). The bound
   `4κ₀/Δ` holds for `‖Â - A‖ ≤ Δ/(4κ₀)` by a Neumann series (not formalized). We do not claim
   the conclusion (48) is false; this is a proof gap.
3. **Theorem 8.1 uses one hypothesis.** Only the common orthonormal eigenbasis is used.
   `ρ(A) < 1`, diagonalisability, simple spectrum, `Σ ≻ 0` and the Lyapunov equation (63) are
   unused (`modal_principal_dissociation` takes them as `_`-named arguments). The theorem holds
   for any square matrix and any `Σ`.
4. **The converse of Theorem 8.1 needs a noise condition.** Normal `A` gives coincidence when the
   noise `B G_u B*` is diagonal in the eigenbasis of `A`, in particular for white noise. It fails
   for correlated noise. DC Section 8.3 calls the theorem one-directional and does not claim the
   converse.
5. **The threshold (35) and condition (42).** The proof of Theorem 6.1 applies Lemma 6.4 without
   checking its condition (42). For `N ≥ 2` it follows from (35), because `Δ ≤ 2 ‖A‖`
   (`threshold_conditions`). For `N = 1` the gap condition is vacuous, `Δ` is unconstrained, and
   (35) alone does not give (42). We record this as an observation; we have no Lean
   counterexample.
6. **EDMDc is exact under an exact realisation.** With an exact realisation (Def 4.6) on every
   sample and a full-row-rank design, EDMDc with `γ = 0` returns `(A, B)` with zero error
   (`edmdc_exact`). The `M^{-1/2}` rate of Theorem 6.1 describes control-dependent `A_u` or
   approximate invariance.
7. **Constants in the dictionary.** An affine realisation with `B ≠ 0` and a Koopman-invariant
   span (Def 4.5) needs the constant function in the span. Our control-dependent example uses the
   dictionary `(x₀, x₁, x₀², 1)` for this reason (`quadraticDictionary4`).
8. **The minimax constant.** The bound `(ε/2)(1 - TV)` of (60) is correct through the
   pointwise-minimum form of Le Cam's lemma (`leCam_two_point`).
9. **Numbering.** DC refers to Lemmas 6.4 to 6.7 as "Theorem 6.4" to "Theorem 6.7" in the text,
   and to Lemma 5.3 as "Theorem 5.3". We follow the numbering in the statements.

## Open

Each open item is a named `def … : Prop` with a docstring. No theorem assumes it silently.

| Item | Lean name | Reason |
|---|---|---|
| Lemma 6.3, sub-Gaussian Gramian concentration | `SubGaussianGramianConcentration`; the theorems use its conclusion `GramianEvent` | Mathlib has sub-Gaussian scalars, not the matrix covariance inequality (Vershynin 4.6.1, a covering argument) or matrix Bernstein. |
| Lemma 6.5, existence of the matching | `MatchingUnderGap` | Needs continuity of eigenvalues along `A + s(Â - A)`, which Mathlib lacks. |
| Lemma 6.7, Elsner–Bhatia gap-free matching | `GapFreeMatching` | Same reason. |
| Theorem 7.1, the Gaussian design gives `∫ min(p₀, p₁) ≥ 1/2` | `GaussianTwoPointCloseness` | Stated as an assumption on the given densities; the Gaussian model (57) is not encoded. Proving it for that model needs KL of Gaussians and Pinsker, which Mathlib lacks in this form. |
| Theorem 7.2, Minsker's geometric-median bound (with `C⋆ = 11`) | `MinskerGeometricMedianBound` | Mathlib has neither geometric medians nor Minsker's theorem. The constant `C⋆ = 11` is not checked. |
| Theorem 6.1 (ii), Lemma 6.6: eigenvector identifiability (Davis–Kahan, Riesz projectors) | not stated | Needs contour integrals of resolvents. |
| Corollary 6.11, cluster-level identifiability | not stated | Needs Riesz projectors. |
| Theorem 5.1 (e): agreement with population least squares | not stated | Needs Fubini over `μ ⊗ ν` and the first-order conditions of (31). |
| Passage from `Ĉ Ĝ⁻¹` to the joint EDMDc estimator (remainder `R_M`, (41)) | not stated | DC gives only `O_p(M^{-1/2})`. |
| Remarks 5.7 and 6.12, approximate invariance and bias | not stated | |
| Proposition 8.2, the saturation family and its asymptotics | not stated | |
| Section 9 (interventional completeness, Theorem 9.2, Corollaries 9.3 to 9.6) | not stated | |
| Section 10 (certified reduction, Theorem 10.1, Lemmas 10.2, 10.3, Corollary 10.6) | not stated | |

## Out of scope

The experiments of Sections 11 and 12 on GPT-2 small, Gemma-2-2B and Qwen3-8B-Base (rates,
thresholds, dissociation measurements, SAE comparisons) are empirical and not formalized.

## Shared code and bridges

* `Bridges/FunctorialDynamicsSpectral.lean`: the depth recurrence with fixed controls is a Wang
  `nonAutonomous` system, and a finite Koopman realisation makes `Ψ` a natural transformation to
  the lifted linear recurrence (`koopmanLift`).
* No file in `Common/` was added. The library's `Common` spectra are graph Laplacians and do not
  carry the matching distance used here.
