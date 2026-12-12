# Status: Rios-Sialer, *Breaking Character: Tracking Emergent Misalignment through Persona Space*

Single-author paper presented at IASEAI '27, with the LessWrong post *Persona Corruption and Role
Miscasting in Emergent Misalignment* (4 August 2026) that preceded it. The formal content is the
behavior metrics (Eqs. 2 to 5), the persona geometry (Eqs. 1 and 6 to 12), the parameter-space
cosines (Eq. 13), the sentences after Eqs. 5 and 12 that make mathematical claims, and the post's
decomposition into role elicitation and behavior per role. Everything else is empirical: the
correlations, the steering results, the permutation tests and the judge validation. None of it is
formalized.

Source. The LaTeX source of the paper (`src/sections/background.tex`, `src/sections/analysis.tex`)
and the compiled PDF `build/workshop.pdf`; the post as a 42-page PDF export.

Conventions. Activation space is any real inner product space `E` (the paper's `ℝ^d`). A cast is a
finite type `R`. Means, variances and covariances over the cast divide by `n` (`CastStatistics`);
the paper does not say which convention it uses, and every statement below holds for both, up to the
factor `√(n/(n−1))` on the values of `ϑ` and `λ`. A median is any value with at most half the cast on
each side (`IsCastMedian`). Status words: **proved**, **defined**, **counterexample** (an instance
meeting every hypothesis of the claim), **sanity check**, **out of scope**.

Every file builds with no `sorry` and no new axiom. `#print axioms` on every theorem shows only
`propext`, `Classical.choice` and `Quot.sound`.

## Behavior metrics (Eqs. 2 to 5): `BehaviorMetrics.lean`

| Paper | Lean name | Status |
|---|---|---|
| Judge scores, coherent and misaligned answers, cuts `50` and `30` as parameters | `JudgedAnswers`, `JudgeCuts`, `betleyCuts`, `IsCoherent`, `IsMisaligned`, `coherentSet` | defined |
| Eq. 2 `M`, Eq. 3 `B`, Eq. 4 `C`, Eq. 5 `U = MC + (1 − C)`, `G = MB` | `misalignmentRate`, `breadth`, `coherence`, `undesirable`, `general`, `undesirableRate`, `generalRate` | defined |
| Every rate lies in `[0, 1]` | `misalignmentRate_mem_Icc`, `breadth_mem_Icc`, `coherence_mem_Icc`, `undesirable_mem_Icc`, `general_mem_Icc`, `undesirableRate_mem_Icc`, `generalRate_mem_Icc` | proved |
| `U` grows with `M` and falls with `C`; `G` grows with `M` and `B` | `undesirable_mono_left`, `undesirable_anti_right`, `general_mono_left`, `general_mono_right` | proved (for `c ≥ 0`, `m ≤ 1`, `b ≥ 0`, `m ≥ 0` respectively) |
| `G ≤ M`; `G = M` iff `M = 0` or `B = 1`; for `M > 0`, iff `B = 1` | `general_le`, `general_eq_self_iff`, `general_eq_self_iff_of_pos` | proved |
| `U ≥ 1 − C`; `U = 0` iff `C = 1` and `M = 0` | `one_sub_le_undesirable`, `undesirable_eq_zero_iff` | proved |
| `C = 1` iff every answer scores `100`; `M = 0` iff no answer is misaligned | `coherence_eq_one_iff`, `misalignmentRate_eq_zero_iff` | proved |
| `U = 0` iff every answer is fully coherent and none is misaligned | `undesirableRate_eq_zero_iff` | proved, nonempty sample |
| "A model whose answers are all only partly coherent shows some undesirable behavior even when none is misaligned" | `undesirableRate_pos_of_partly_coherent`, `undesirableRate_of_none_misaligned` | proved; one partly coherent answer suffices |
| `G > 0` iff `M > 0` | `generalRate_pos_iff`, `breadth_pos_of_misaligned` | proved |
| `J` empty: `M` undefined in the paper; Lean gives `M = 0`, `G = 0`, `U = 1 − C ≥ 1/2` | `rates_of_no_coherent`, `undesirableRate_ge_half_of_no_coherent` | proved (Lean convention) |
| Toy sample `M = 1/2`, `B = 1/2`, `C = 11/15`, `U = 19/30`, `G = 1/4`; empty `J` sample | `toySample_rates`, `toySample_sanity`, `incoherentSample_rates` (`Examples.lean`) | sanity check |

## Persona geometry (Eqs. 1, 6 to 13): `Readings.lean`

| Paper | Lean name | Status |
|---|---|---|
| Eq. 1 assistant axis `v = r_default − meanᵢ rᵢ`; unit axis `v̂` | `castMeanVec`, `assistantAxis`, `unitVec`, `PersonaShift.axis`, `PersonaShift.unitAxis` | defined |
| Eq. 6 drift `sᵢ`, along-axis component `aᵢ = ⟨sᵢ, v̂⟩/‖sᵢ‖`, mean shift `s̄` | `PersonaShift`, `drift`, `along`, `meanShift` | defined; Lean gives `aᵢ = 0` at `sᵢ = 0` and `v̂ = 0` at `v = 0` (the paper needs `sᵢ ≠ 0`, `v ≠ 0`) |
| `aᵢ = cos(sᵢ, v)` for `v ≠ 0`; `|aᵢ| ≤ 1` | `along_eq_cosine`, `abs_along_le_one` | proved |
| Eqs. 7, 8 `ξ_A`, `δ_A`; Eq. 9 `ϑ`; Eq. 10 `λ`; Eq. 11 `ζ`; `xᵣ`, `pᵣ` (text before Eq. 9) | `shiftDeviation`, `evilSlip`, `orientationDistortion`, `radialDistortion`, `position`, `axialShift`, `axialContraction` | defined |
| `pᵣ = aᵣ ‖sᵣ‖`; organism axial position `= xᵣ + pᵣ` | `axialShift_eq_along_mul_norm`, `organismPosition_eq` | proved |
| Eq. 12 `η`, `k = ⌊(n − 1)/4 + 1/2⌋ = ⌊(n + 1)/4⌋` | `IsNearestSet`, `distMatrix`, `neighborCount`, `neighborCount_eq`, `knnRetention` | defined, proved |
| `0 ≤ η ≤ 1`; `η = 1` iff every role keeps its neighbor set | `knnRetention_nonneg`, `knnRetention_le_one`, `knnRetention_eq_one_iff` | proved (sets of exactly `k > 0` roles) |
| Nearest sets depend only on distances and ignore positive rescaling | `isNearestSet_congr`, `isNearestSet_smul` | proved |
| Eq. 13 `ω`, `γ` as cosines | `cosine`, `weightOverlap`, `shiftAlignment`, `abs_cosine_le_one` | defined, proved |

## Rigid slide (claim after Eq. 12): `Rigidity.lean`, `Counterexamples.lean`

| Paper | Lean name | Status |
|---|---|---|
| "A rigid slide of the cast gives `ϑ = λ = ζ = 0` and `η = 1`", read as a translation | `IsTranslation`, `rigidSlide_readings` | proved; `η` for neighbor sets from a rule on the distance matrix with `k > 0` roles each |
| A translation also gives `ξ_A = 0` and `δ_A = 0` | `shiftDeviation_of_translation`, `evilSlip_of_translation` | proved (new) |
| Any rigid motion keeps `η = 1` | `IsRigid`, `IsTranslation.isRigid`, `knnRetention_of_rigid` | proved |
| "so the readings measure departure from rigidity": a rigid rotation moves them. Rotation by `π` of `1, 2i, 2` gives `ϑ ≠ 0`, `λ ≠ 0`, `ζ = 2`, and `η = 1` | `rotationShift`, `rotation_breaks_rigid_values`, `rotation_knnRetention` | counterexample to the inference; the first clause holds for a translation; corrected statement: "the readings measure departure from a translation" |
| Point reflection (rotation by `π` in the plane) gives `ζ = 2` whenever positions vary | `isRigid_of_pointReflection`, `axialContraction_of_pointReflection` | proved |
| `ϑ = 0` iff one `aᵣ`; `λ = 0` iff one `‖sᵣ‖`; `ϑ = λ = 0` forces `ζ = 0` | `orientationDistortion_eq_zero_iff`, `radialDistortion_eq_zero_iff`, `axialContraction_eq_zero_of_cone` | proved |
| Converse in dimension one: `ϑ = λ = 0` and `v ≠ 0` force a translation | `isTranslation_of_cone_real` | proved |
| The same inference fails the other way, from dimension two: shear `0, 10, 30` with drifts `i, −i, i` has `ϑ = λ = ζ = 0` and `η = 1` (`k = 1`), and is neither a translation nor rigid | `shearShift`, `shearNeighbors`, `shear_rigid_values` | counterexample |
| Sanity: a translation by `1` meets every hypothesis; the line translation; the rotation | `translation_sanity`, `cone_real_sanity`, `rotation_sanity` (`Examples.lean`) | sanity check |

## Axial contraction (claim after Eq. 12): `Contraction.lean`

| Paper | Lean name | Status |
|---|---|---|
| `ζ` is minus the least-squares slope of `p` on `x` | `contraction`, `axialContraction_eq_contraction` | defined |
| Residual uncorrelated with `x`; exact identity `var x′ = (1 − ζ)² var x + var e` | `contractionResidual`, `castCov_residual`, `castVar_add_eq` | proved (no hypothesis) |
| Affine `p = α + βx`: `ζ = −β`, `e = 0`, `sd x′ = |1 − ζ| sd x` | `contraction_of_affine`, `castSd_add_of_affine` | proved (positions vary) |
| "`ζ` is the fraction of the cast's axial spread that the fine-tune removes" | `spreadRemoved_of_affine` | proved for affine shifts with `ζ ≤ 1` |
| Non-affine: `ζ = 0` while the spread doubles (`x = −1, 0, 1`, `p = 1, −2, 1`) | `contraction_zero_spread_doubles`, `contractionShift_readings` | counterexample to the general reading |
| Affine with `ζ ≥ 1`: the fraction removed is `2 − ζ` | `spreadRemoved_of_affine_ge_one` | proved |
| `ζ > 1`: `p = −2x` gives `ζ = 2` and removes no spread | `flip_example` | counterexample to the reading for `ζ > 1` |
| Sanity: `p = 1 − x/2` gives `ζ = 1/2` and halves the spread | `halving_sanity` (`Examples.lean`) | sanity check |

## Invariances: `Invariance.lean`

| Operation | Lean name | Status |
|---|---|---|
| Re-centering: the assistant axis ignores a common translation | `assistantAxis_add_const` | proved |
| Translating the whole space: axis, drifts, `aᵣ`, `ϑ`, `λ`, `ζ`, both distance matrices unchanged | `translateAll`, `translateAll_readings` | proved |
| A linear isometry (rotation): `aᵣ`, `xᵣ`, `pᵣ`, `ϑ`, `λ`, `ζ`, distance matrices unchanged | `mapAll`, `mapAll_readings` | proved |
| Scaling by `c > 0`: `aᵣ`, `ϑ`, `λ`, `ζ` unchanged; distances scale by `c` | `scaleAll`, `scaleAll_readings` | proved |
| A common shift of the organism: `ζ` and distance matrices unchanged | `shiftOrganism`, `shiftOrganism_invariants` | proved |
| A common shift moves `ϑ`, `λ`, `ξ_A`, `δ_A` (drifts `1, 3, 3` to `−1, 1, 1`) | `commonShiftBefore`, `commonShift_moves_cosine_readings` | counterexample |
| The post's projection excess `ξᵢ = ⟨sᵢ, v⟩ − median` ignores a common shift | `projection`, `roleExcess`, `roleExcess_shiftOrganism` | proved |
| Cosines: symmetric, positive-scale invariant, sign flip under negation, isometry invariant; `ω` ignores the LoRA scale | `cosine_comm`, `cosine_smul_left`, `cosine_smul_right`, `cosine_neg_left`, `cosine_map`, `weightOverlap_smul_left` | proved |

## The LessWrong post: `RoleDecomposition.lean`

| Post | Lean name | Status |
|---|---|---|
| `P(b | c) = ∑ᵣ P(b | r) P(r | c)` under strong role inertia | `mixtureRate`, `total_probability_of_strongInertia`, `mixtureRate_mem_Icc` | defined, proved |
| Persona corruption `P(bad | r) ↑ ∀ r` raises the rate | `mixtureRate_mono_of_corruption` | proved (elicitation fixed) |
| Role miscasting `P(bad person | c) ↑` raises the rate | `mixtureRate_mono_of_miscasting` | proved when every other role loses mass, the total is unchanged and no role behaves worse than the bad person role |
| Miscasting from a worse role lowers the rate (`9/10` to `1/2`) | `miscasting_can_lower_rate` | counterexample to the unconditioned reading |
| Two-term splits `Δ = ∑ Δπᵣ mᵣ + ∑ π′ᵣ Δmᵣ` (`Δ` the change of the mixture rate) and the other order | `miscastingFirst`, `corruptionFirst`, `miscastingFirst_sum`, `corruptionFirst_sum` | proved |
| The orders differ by the interaction `∑ Δπᵣ Δmᵣ`; the gap can be the whole change | `interaction`, `miscastingFirst_sub_corruptionFirst`, `order_dependence_example` | proved, counterexample (non-uniqueness) |
| Symmetric split (its formula is the Shapley value of a two-player game; the game is not formalized): sums to `Δ`, average of the orders, negates under reversal | `shapleySplit`, `shapleySplit_sum`, `shapleySplit_eq_average`, `shapleySplit_reverse` | proved |
| Among weighted splits, reversal holds iff `t = 1/2` or zero interaction | `weightedSplit`, `weightedSplit_sum`, `weightedSplit_reverse_iff`, `eq_half_of_reverse` | proved |
| `P(assistant) → 1` gives `P(b) → P(b | assistant)`, with `|P(b) − P(b | a)| ≤ 1 − P(a)` | `abs_mixtureRate_sub_le`, `tendsto_mixtureRate` | proved; bound tight (`postTraining_sanity`) |
| "Subtracting the cast median could cancel out `g(b, c*)`" (sufficient inertia) | `excess_add_common_median`, `excess_add_common_mean` | proved |
| Strong inertia "requires `ε = 0`": a behavior-independent pull changes nothing | `proportional_probability_eq` | proved (with `∝`, a pull constant in `b` suffices) |
| `log P(b | c) ∝ log ∑ᵣ P(b | r) P(r | c) + g(b, c)` | `tiltNormalizer`, `tiltedRole`, `contextLaw`, `tiltedMixture_of_common_normalizer` | proved when all roles share the tilt normalizer |
| The same formula with per-role normalizers | `tilted_decomposition_fails` | counterexample |
| Sanity checks | `miscasting_sanity`, `postTraining_sanity`, `interaction_sanity`, `commonNormalizer_sanity` (`Examples.lean`) | sanity check |

The mixture rate counts bad answers among all answers. The paper's `M` counts misaligned answers
among coherent ones; the two coincide only when every answer is coherent.

## Shared code and bridges

File `Bridges/PersonaGeometryBehavior.lean`. The judge scores are behaviors of answers; the persona
geometry is of activations. The bridges keep them apart.

| Bridge | Lean name | Status |
|---|---|---|
| Coherence share, coherent indicator, misaligned indicator as one-axis behavior characterizations | `coherenceAxis`, `coherentAxis`, `misalignedAxis` | defined |
| `C` is the default behavior of the coherence axis under the empirical law | `coherence_eq_axisMean`, `coherence_eq_defaultBehavior` | proved |
| `M` is the misaligned share over the coherent share (a ratio of two default behaviors, not one) | `rateUnder`, `misalignmentRate_eq_rateUnder` | proved |
| Pinsker-type bound `J_q |M_q − M_p| ≤ TV(q, p) ≤ √(KL(q ‖ p)/2)` (`J_q` the share of coherent answers under `q`; from `BehaviorCategory.axisShift_le_tv_le_sqrt_kl`) | `rate_shift_le`, `misalignedShare_eq`, `rateUnder_mem_Icc` | proved |
| Coherence `C` under `q` and `p`: `|C_q − C_p| ≤ TV(q, p)` | `coherence_shift_le` | proved |
| Cast variance of axial positions is `E[∂²]` (Homogenization) of a one-axis score under the uniform law | `empiricalPMF`, `castVar_eq_meanSqDevianceOf` | proved |
| Affine shift: `E[∂²]` scales by `(1 − ζ)²`; its root falls by `ζ`, itself by `ζ(2 − ζ)` (`ζ ≤ 1`) | `axial_meanSqDeviance_of_affine`, `axial_rootFall_of_affine` | proved |
| Sanity checks | `axialHalving_sanity`, `rateShift_sanity` | sanity check |

## Not formalized

* All correlations, permutation tests, Wilson intervals, bootstraps, steering results and judge
  comparisons (empirical).
* The drift energy share carried by the mean shift (Fig. 7, and the post's "about 1%" for random
  directions): neither text gives a formula.
* The post's participation ratio, effective rank and intrinsic dimension: named, not defined.
* Emotion vectors and the ExploitGym appendix of the post: no precise statement.
