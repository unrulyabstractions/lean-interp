# Status: Ranjan, Grover and Polyzou, *Position: LLMs Must Use Functor-Based and RAG-Driven Bias Mitigation for Fairness*

arXiv 2603.07368v1 (7 March 2026), 24 pages. A position paper. Its mathematical content is the
theoretical formulation of Section 4 (Eqs. 1 to 8 and the two bullets after Eq. 8) and the
derivation of Appendix D (Eqs. 9 to 45 and Properties 1 to 5). Everything else is prose: the
category-theoretic framing of Sections 2 and 2.1, the RAG pipeline of Sections 2.2 and 5, and the
metrics, datasets and protocols of Appendix E. The paper reports no experiment of its own.

Source. The arXiv PDF, converted with `pdftotext -layout` (`papers/2603.07368v1.txt`, gitignored).

Conventions. Embeddings live in `Fin d → ℝ` (the paper's `ℝ^{d_c}`); `d_u` is the projected
dimension. A projection is a matrix `P : Matrix (Fin d_u) (Fin d_c) ℝ`. The constraint of Eq. 4 is
`P Pᵀ = 1` (`OrthonormalRows`). Squared norms are `x ⬝ᵥ x` (`sqNorm`). Demographic and
occupational concepts are finite families `vD : ιD → ℝ^{d_c}` and `vO : ιO → ℝ^{d_c}`; scatter
sums run over ordered pairs, as in Eqs. 5 and 6. An optimal projection is a feasible `P` whose
objective is at most that of every feasible `Q` (`IsOptimalProjection`). Status words:
**proved**, **defined**, **counterexample** (an instance meeting every hypothesis of the claim),
**sanity check**, **open**, **not formalized**.

Every file builds with no `sorry`, no new axiom and no warning. `#print axioms` on every
declaration shows only `propext`, `Classical.choice` and `Quot.sound`, or none.

## Morphisms and the functor (Section 4, Eqs. 1 to 3): `Morphisms.lean`

| Paper | Lean name | Status |
|---|---|---|
| Eq. 1 logit `v_Xᵀ W_Q W_Kᵀ v_Y` | `attentionLogit` | defined |
| Eq. 1 as printed: `σ` applied to that single number | `literalWeight`, `literalWeight_eq_one` | defined; proved that it is `1` for all inputs (error E1) |
| Eq. 1 read as softmax over target concepts | `attentionWeight`, `sum_attentionWeight`, `attentionWeight_pos` | defined, proved (our reading) |
| Eq. 2, objects to `u_Person`, `u_Profession` | `ConceptKind`, `FairObject`, `objectMap`, `objectMap_demographic` | defined, proved |
| Eq. 3 `F(f) = P f Pᵀ` | `conjugate` | defined (for `f` a `d_c × d_c` matrix) |
| Eq. 3 with `f` a scalar weight: `P f Pᵀ = f I` | `conjugate_scalar` | proved (error E2: `P` has no effect) |
| Eqs. 1 and 3 together, as printed: every `F(f_{XY}) = I` | `literal_conjugate_eq_one` | proved |
| Eq. 3 keeps identities | `conjugate_one` | proved |
| Eq. 3 is not functorial for matrix morphisms | `conjugate_not_multiplicative` | counterexample (`d_c = 2`, `d_u = 1`; error E2) |
| Eq. 3 keeps `g f` when `Pᵀ P f = f` | `conjugate_mul_of_range`, `conjugate_mul_of_range_sanity` | proved, sanity check |

## The objective (Eqs. 4 to 7; Appendix D.1, Eqs. 9 to 17): `Objective.lean`

| Paper | Lean name | Status |
|---|---|---|
| Eq. 4 / Eq. 9 objective and Eq. 10 constraint | `spread`, `objective`, `OrthonormalRows` | defined |
| Eqs. 5, 6, 13, 14 scatter matrices; `C = S_D + λ S_O` | `scatter`, `combinedScatter` | defined |
| Eqs. 11, 12 `‖P(vᵢ − vⱼ)‖² = (vᵢ − vⱼ)ᵀ Pᵀ P (vᵢ − vⱼ)` | `trace_vecMulVec`, `quadForm_vecMulVec` | proved (trace form) |
| Eqs. 15 to 17 (and Eq. 7) objective `= Tr(P C Pᵀ)` | `trace_scatter`, `trace_combinedScatter_eq_objective`, `trace_mul_mul_transpose` | proved |
| After Eq. 17: scatter matrices are symmetric PSD | `scatter_transpose`, `quadForm_scatter`, `quadForm_scatter_nonneg` | proved |
| After Eq. 17: `C` is symmetric PSD | `combinedScatter_transpose`, `quadForm_combinedScatter_nonneg` | proved for `λ ≥ 0` (hypothesis H1); fails for `λ < 0` (`not_psd_of_neg`) |
| Eq. 4 constraint `rank(P) = d_u` | `rank_eq_of_orthonormalRows` | proved: implied by `P Pᵀ = I` |
| Optimal projection | `IsOptimalProjection` | defined |

## The optimal projection (Eq. 8; Appendix D.1, Eqs. 18 to 36): `KyFan.lean`

| Paper | Lean name | Status |
|---|---|---|
| Eq. 18 `C = Φ Λ Φᵀ`, ascending eigenvalues | `SortedEigenbasis`, `SortedEigenbasis.basisMatrix`, `basisMatrix_transpose_mul`, `basisMatrix_mul_transpose` | defined, proved |
| Eq. 18 exists for every symmetric matrix, hence for `C` | `exists_sortedEigenbasis`, `exists_sortedEigenbasis_combined` | proved (Mathlib's spectral theorem, sorted with `Tuple.sort`) |
| Expansion in the eigenbasis (used in Eqs. 25, 39, 42, 44) | `SortedEigenbasis.expand`, `sqNorm_eq_sum`, `quadForm_eq_sum`, `sqNorm_vec` | proved |
| Eqs. 31 to 33 `P* = [φ₁ᵀ; …; φ_{d_u}ᵀ]` | `optimalProjection` | defined |
| Eqs. 34 to 36 `P* P*ᵀ = I` | `orthonormalRows_optimalProjection` | proved |
| Eq. 30 `Tr(P* C P*ᵀ) = λ₁ + ⋯ + λ_{d_u}` | `smallestSum`, `trace_optimalProjection` | defined, proved |
| Eqs. 24 to 29, the optimality step | `weights_spec`, `sum_mul_le_of_weights`, `smallestSum_le_trace` | proved (Ky Fan's minimum; supplies the missing bound `wᵢ ≤ 1`, gap G1) |
| Eq. 8 solves Eq. 4 | `optimalProjection_isOptimal`, `objective_of_isOptimal` | proved |
| Eigenvalues of `C` are nonnegative | `SortedEigenbasis.val_nonneg_of_combined` | proved for `λ ≥ 0` |
| Supporting lemmas | `dotProduct_transpose_mulVec`, `sqNorm_eq_add_residual`, `sqNorm_mulVec_le`, `sqNorm_mulVec_eq_sum`, `sqNorm_row`, `lowIndices`, `lowIndices_eq_map`, `card_lowIndices`, `sum_lowIndices` | proved |

## Properties 1 to 5 (Appendix D.2): `Properties.lean`, `Counterexamples.lean`

| Paper | Lean name | Status |
|---|---|---|
| Section 4 bullet "Demographic Invariance `‖P*(v_{Xi} − v_{Xj})‖ ≈ 0`" and bullet "Occupational Preservation" | `demographicInvariance_fails` | counterexample for every `λ > 0` (error E3) |
| Property 1 "the projected distance is minimized" | `property1_fails` | counterexample (error E4) |
| Property 1, what is true: demographic spread `≤ λ₁ + ⋯ + λ_{d_u}` | `spread_le_smallestSum` | proved (`λ ≥ 0`) |
| Property 2, what optimality gives: `λ` · occupational spread `≤` optimal value | `lam_mul_spread_le_smallestSum` | proved |
| Property 2, the limit `λ → ∞` (`‖u_∥‖ → 0`) | `lam_mul_spread_le_of_collapsing`, `tendsto_spread_occupational`, `collapsing_sanity` | proved under hypothesis H2; sanity check |
| Property 2, split `x = u_∥ + u_⊥`: `P u_⊥ = 0`, `‖P x‖ = ‖u_∥‖` | `mulVec_residual_eq_zero`, `sqNorm_mulVec_eq_sqNorm_parallel` | proved |
| Property 2 conclusion `‖P*(v_{Yk} − v_{Yl})‖ ≈ ‖u_⊥‖` | `property2_conclusion_fails` | counterexample (error E5) |
| Property 3, optimal value grows with `d_u` | `smallestSum_mono` | proved (nonnegative eigenvalues); the "balance" and "gap" sentences are informal, the gap sentence sharpened as open item O2 |
| Property 4, Eq. 41 `‖P* x‖² = ∑_{i ≤ d_u} αᵢ²` | `sqNorm_optimalProjection_mulVec` | proved |
| Property 5, Eqs. 42, 43 `‖v − P*ᵀ P* v‖² = ∑_{i > d_u} βᵢ²` | `projectionError_eq` | proved |
| Property 5, Eqs. 44, 45: error `≤ vᵀ C v / λ_{d_u + 1}` | `projectionError_le`, `property5_corrected_sanity` | proved under hypothesis H3; sanity check (bound attained) |
| Property 5 heading "bounded by the largest excluded eigenvalue", read as error `≤ vᵀ C v / λ_max` | `property5_heading_fails` | counterexample (error E6, one reading of a heading with no formula) |
| Example data | `planeDemographic`, `planeOccupational`, `planeScale`, `firstAxis`, `secondAxis`, `spaceDemographic`, `spaceOccupational`, `spaceEigenbasis`, `space_combinedScatter` | defined, proved |
| Example lemmas | `spread_pair`, `scatter_pair`, `sqNorm_mulVec_one_two`, `orthonormalRows_one_two_iff`, `plane_objective`, `plane_demographic_diff`, `plane_occupational_diff`, `firstAxis_isOptimal`, `plane_optimal_entries`, `one_lt_planeScale` | proved |
| Ky Fan in a concrete case | `kyFan_sanity` | sanity check |

## Errors and gaps in the paper

Each error has a Lean witness that meets every hypothesis the paper states.

* **E1. Eq. 1 is constant as printed.** `σ` is "the softmax normalization" applied to the single
  number `v_Xᵀ W_Q W_Kᵀ v_Y`. The softmax of one number is `1`, so every morphism has weight `1`
  (`literalWeight_eq_one`). The paper does not say over which set the softmax normalizes; over
  the target concepts it is a row-stochastic weight (`attentionWeight`).
* **E2. Eq. 3 is not a functor action.** `f_{XY}` is given by a scalar in Eq. 1, and Eq. 3
  writes `P f_{XY} Pᵀ` with `P` of shape `d_u × d_c`. With `f` a scalar, `P f Pᵀ = f I` for every
  feasible `P`, so the projection changes nothing (`conjugate_scalar`, and with E1 every image is
  `I`, `literal_conjugate_eq_one`). With `f` a `d_c × d_c` matrix composed by multiplication,
  `P (g f) Pᵀ ≠ (P g Pᵀ)(P f Pᵀ)` in general (`conjugate_not_multiplicative`). The paper defines
  neither composition nor identities in `C` or `U`.
* **E3. Demographic invariance and occupational preservation do not follow from Eq. 8.** The
  objective of Eq. 4 adds `λ` times the occupational distances, so it penalizes them; the text
  says it preserves them. In the plane (`d_c = 2`, `d_u = 1`), demographic concepts at `0` and
  `(1, 0)`, occupational concepts at `0` and `(0, 1 + 1/λ)`: for every `λ > 0` every optimal
  projection keeps the demographic distance at `1` and sends the occupational distance to `0`
  (`demographicInvariance_fails`).
* **E4. Property 1 is false.** In the same example the feasible projection `(0 1)` has
  demographic distance `0 < 1` (`property1_fails`). `P*` minimizes the combined trace, not each
  demographic distance; what holds is the upper bound `spread_le_smallestSum`.
* **E5. The conclusion of Property 2 is reversed.** `P*` keeps the part `u_∥` in its row space
  and kills `u_⊥` (`mulVec_residual_eq_zero`, `sqNorm_mulVec_eq_sqNorm_parallel`), so
  `‖P* x‖ = ‖u_∥‖`. The paper's own limit `‖u_∥‖ → 0` therefore sends occupational distances to
  `0` (`tendsto_spread_occupational`). In the plane example `‖P* x‖ = 0` while `‖u_⊥‖ = c > 0`
  (`property2_conclusion_fails`).
* **E6. The heading of Property 5 names the wrong eigenvalue.** The heading gives no formula.
  Its proof uses `λ_{d_u + 1}`, which under the paper's ascending order is the smallest excluded
  eigenvalue, so the heading contradicts its own proof under any reading. The proof's bound is
  true (`projectionError_le`). We test the heading in the reading that puts the largest excluded
  eigenvalue into the proof's formula, error `≤ vᵀ C v / λ_max`. That reading fails:
  `C = diag(0, 2, 8)` from concepts `0, e₂` and `0, 2e₃` with `λ = 1`, `d_u = 1`, `v = e₂` gives
  error `1` and `vᵀ C v / λ_max = 1/4` (`property5_heading_fails`).
* **G1. The optimality step of Appendix D.1 is unproved.** Eqs. 26 to 29 note that the rows of
  `Q` are orthogonal and then assert the optimum. The argument never shows how orthogonality
  rules out a smaller value. Under the row constraints `∑ᵢ q_{ji}² = 1` of Eq. 27 alone the
  minimum is `d_u λ₁`, below the claimed `λ₁ + ⋯ + λ_{d_u}`. The missing fact is that the column
  weights `wᵢ = ∑ⱼ q_{ji}²` are at most `1`, which follows from `Q Qᵀ = I` (`weights_spec`, via
  Bessel's inequality `sqNorm_mulVec_le`). With it, the bathtub lemma
  (`sum_mul_le_of_weights`) gives Ky Fan's minimum (`smallestSum_le_trace`).
* **G2. The proof of Property 1 is not a proof.** It says the smallest eigenvectors minimize the
  quadratic form "with particular emphasis on minimizing the contribution from `S_D`". Nothing in
  `C = S_D + λ S_O` gives `S_D` priority (E3, E4).
* **G3. Property 5's proof treats unit vectors and concludes for all `v`.** The inequality is
  homogeneous, so this is harmless; `projectionError_le` holds for every `v`.
* **Non-mathematical gaps, not formalized.** Appendix C states "Results show our system reduces
  such variance significantly", Appendix E.3 lists an evaluation set "constructed for this paper",
  and Appendix E.4 says "we release a modular benchmarking suite"; the paper contains no result,
  dataset or link. Section 2 attributes a 72% reduction in occupational gender stereotyping by
  "such architectures" to [20, 35], which are Bolukbasi et al. (2016) and Zhao et al. (2018, on
  coreference). Several citations do not match the reference list: [3] (a chapter on prehistoric
  burials) is cited for gender bias in GPT-4; [5] (the MACHIAVELLI benchmark) for racial bias in
  sentiment analysis; [6] (hate speech detection) for coding accuracy of programming assistants;
  [53] (logical information theory) for deactivating model components; [66] (Llama 2) for
  category theory as a formalism; [16] (a RAG survey) for a self-debiasing prompt. Author-year
  labels disagree with the numbered entries in Appendix B: "Jaiswal et al., 2019" is [72]
  (Rajkomar et al.), "Li et al., 2018" is [73] (Bradley, Bryson and Terilla), "Lu et al., 2020"
  is [58] (Lucy and Bamman, 2021), "Xu et al., 2021" is [76] (Sun et al., 2019), "Huang et al.,
  2023" is [77] (Sap et al., 2020). The same arXiv identifier appears with different author lists
  in [2] and [51], in [17] and [69], and in [18] and [84]; [68] repeats [18] exactly.

## Hypotheses added

* **H1.** `λ ≥ 0` wherever `C` must be positive semidefinite (`quadForm_combinedScatter_nonneg`,
  `SortedEigenbasis.val_nonneg_of_combined`, `spread_le_smallestSum`). The paper calls `λ` a
  hyperparameter and never fixes its sign. The counterexamples use `λ > 0`.
* **H2.** For the limit of Property 2: some feasible projection collapses the occupational
  concepts (`spread vO P₀ = 0`). This is the condition under which the `d_u` smallest
  eigenvectors of `C` can lie in the null space of `S_O`, which the paper's limit assumes.
* **H3.** For Property 5: all eigenvalues nonnegative (from H1) and `λ_{d_u + 1} > 0`, so the
  division in the final bound is defined. The paper divides without the condition.
* `d_u ≤ d_c` throughout, implicit in the paper.

## Open items: `Open.lean`

| Item | Lean name | Status |
|---|---|---|
| O1. A feasible `P` makes all demographic concepts indistinguishable iff `rank S_D + d_u ≤ d_c` | `ExactInvarianceRankCriterion` | open |
| O2. Under a gap `λ_{d_u} < λ_{d_u + 1}`, every optimal `P` has `Pᵀ P = P*ᵀ P*` (Property 3's "well-defined invariant subspace") | `OptimalSubspaceUnique` | open |

## Not formalized

* The category-theoretic framing of Sections 2 and 2.1 (colimits of debiasing functors, attention
  heads as natural transformations): no definitions are given.
* The RAG half of the paper (Sections 2.2, 5.2; Appendix C): no mathematical statement.
* The metrics of Appendix E.2 (DPD, OPS, SAR, CRE, URI): described in words, no formulas.
