# Status: Rios-Sialer, *Category-Theoretic Wanderings into Interpretability* (2025), sections 5 to 7

This folder formalizes Sections 5, 6 and 7 of the paper, and the appendix side quest that
Section 6 relies on. Sections 1 to 4 are out of scope. We use from them only the valid
strings of Equation 3.2, the continuation probabilities of Equation 3.7, and the hom of
Equations 4.2 and 4.3, because Equation 6.1 needs them. For the spectral distance of Section 6
we also build a minimal piece of Section 4: Equations 4.5 to 4.8 on a finite set of prompts
(`Spectral`).

Every file builds with no placeholder proofs and no new axioms. No claim is left open.

## How to read this formalization

Start with three files. `Explanation.lean` defines an explanation: four categories and
five functors (Figure 6). `Interpretation.lean` defines an interpretation between two
explanations: transport functors and gap natural transformations (Figure 7). It then
specializes, step by step, to the form Sections 6 and 7 use: `BasicInterpretation`, an
observation transport `𝘐𝕐` with a mechanism gap `φ𝕄 : 𝘐𝕐 ∘ 𝕄_t ⇒ 𝕄_p`.

Then read Section 6 in order: `Metric` (how big a gap is), `Locality`, `Lossiness`,
`Observational`, `Interventional`, `CodiscreteStates`, `Counterfactual`, `Causal`. Section 7 is in
`Composition` and `CircuitTracing`. `SideQuest` is the appendix.

Three conventions help.

* Mathlib writes functor composition left to right. `F ⋙ G` is the paper's `G ∘ F`.
  Every docstring gives the paper's form.
* Distances take values in `[0, ∞]` (`ℝ≥0∞`). Suprema then always exist.
* Every statement cites the paper's numbering. Where the paper is informal, the docstring
  says "our precise reading" and states it.

Status words: **proved** (a theorem or a construction that typechecks), **defined** (a
definition with no claim attached), **stated, open** (a named `Prop`, not proved),
**out of scope** (with the reason), **sanity check** (a small theorem on a toy model or one
that holds by definition; it checks our reading but does not prove the paper's claim in
full).

## Section 5: framing interpretability

| Paper | Lean name | Status |
|---|---|---|
| Understandability `Und_x(𝔼)` | `Understandability` | defined |
| Weather example (Fahrenheit, Celsius) | `Understandability.fahrenheitCelsius` and two `example`s | proved |
| "There is no absolute ordering for understandability" | `Understandability.not_absolute` | proved |
| Eq. 5.1, interpretation improves understandability | `Understandability.IsImprovementFor`, `.trans` | defined; transitivity proved |
| Figure 6, explanation `𝔼 = (𝕄, 𝕏, 𝕐)` with `Δ`, `Σ` | `Explanation` | defined |
| Prediction functor `ℤ = 𝕄 ∘ 𝕏` | `Explanation.prediction` | defined |
| Precision unit `ω` and counit `σ` | `Explanation.PrecisionPair` | defined |
| Resolution unit `σ*` and counit `ω*` | `Explanation.ResolutionPair` | defined |
| Precision pair with triangle identities gives `Δ ⊣ Σ` | `Explanation.PrecisionPair.toAdjunction` | proved |
| Iso units and counits give `𝒴 ≃ 𝒵` | `Explanation.PrecisionPair.toEquivalence` | proved |
| Resolution pair gives `Σ ⊣ Δ` (not stated in the paper) | `Explanation.ResolutionPair.toAdjunction` | proved |
| Eq. 5.2, Infinite Fidelity, `𝒴 ≅ 𝒵` | `Explanation.InfiniteFidelity` (the definition is the isomorphism: `Δ`, `Σ` inverse on the nose), `.equivalence`, `.analysis_bijective` (its consequence on objects) | proved |
| Eq. 5.3, Ideal Prediction | `Explanation.IdealPrediction`, `Explanation.ofMechanism`, `.ofMechanism_idealPrediction`, `.IdealPrediction.eq_ofMechanism` | proved |
| 5.3 is stricter than 5.2 | `Explanation.IdealPrediction.infiniteFidelity` | proved |
| Scope example `𝔼_G`, `𝔼_L` | `ScopeExample.global`, `ScopeExample.local` | defined, with an `example` |
| Shape category `𝒮` | `ShapeObject`, `ShapeArrow`, `Shape` | defined |
| Eqs. 5.4, 5.5, 5.10, 5.11, `diag(𝔼) : 𝒮 → Cat` | `Explanation.diagramOnGenerators`, `Explanation.diagram` | defined |
| `ℤ` is part of the diagram | `Explanation.diagram_map_prediction` | proved |
| Eq. 5.6, two-sided whiskering | `sandwichWhisker`, `sandwichWhisker_app` | defined |
| Figure 7, Eq. 5.7, interpretation and its gaps | `Interpretation` | defined |
| Eq. 5.8, `𝘐ℤ := Δ_p ∘ 𝘐𝕐 ∘ Σ_t` | `Interpretation.inducedPredictionTransport` | defined |
| Eq. 5.9, mechanism interpretation `𝕀𝕄` | `MechanismInterpretation`, `Interpretation.mechanismPart` | defined |
| "`𝕀𝕄` is not fully determined by the other components" | `Interpretation.withMechanismGap`, `MechanismGapExample.mechanismGap_not_determined` | proved (two interpretations that agree on everything except the mechanism gap) |
| Eq. 5.12, interpretation as a transformation of diagrams | `GeneratorTransformation`, `Interpretation.toGeneratorTransformation`, `GeneratorTransformation.toInterpretation`, both round trips `Interpretation.toGeneratorTransformation_toInterpretation` and `GeneratorTransformation.toInterpretation_toGeneratorTransformation`, the bijection `interpretationEquivGeneratorTransformation` | proved on generators |
| Footnote 32, interpretations are oplax transformations | `InterpretationExtendsToOplax` (the statement), `interpretationExtendsToOplax` (its proof), `PathPasting.pathGap`, `PathPasting.toOplaxTrans` (all three of Mathlib's coherence axioms), `PathPasting.toOplaxTrans_naturality_toPath` (at a generating arrow the 2-cell is the gap), `Interpretation.toOplaxTrans` | proved |
| Eq. 5.13 seen through footnote 32: the pasted 2-cell at "evaluation, then mechanism" is `φℤ` | `Interpretation.toOplaxTrans_naturality_prediction`, `MechanismGapExample.oplax_prediction_component` (a non-strict example) | proved |
| Eq. 5.13, canonical `φℤ` by pasting | `Interpretation.predictionGap` | defined |
| Eq. 5.13, the two forms of `φℤ` agree (coherence) | `IdealInterpretation`, `IdealInterpretation.Coherent`, `.coherent_iff_observationGap_eq_predictionGap` | defined under Eq. 5.3 (see scope choices) |
| Eqs. 5.14, 5.15, Identical and Ideal Evaluation | `BasicInterpretation` (built in), `BasicInterpretation.toIdeal` | defined |
| Eq. 5.16, Basic Approximation `φ𝕐 = φ𝕄 ∗ id_𝕏` | `BasicInterpretation.observationGap`, `.toIdeal_coherent`, `IdealInterpretation.coherent_iff_basicApproximation` | proved |
| Eq. 5.17, perfect observational transport | `Interpretation.PerfectTransport`, `.ofPerfectTransport`, `.IsStrict`, `.ofPerfectTransport_predictionGap` | proved |
| Strict implies perfect transport | `Interpretation.IsStrict.perfectTransport` | sanity check: holds by definition; the content of Eq. 5.17 is the next row |
| Eq. 5.17, a strict interpretation is a natural transformation `diag 𝔼_t ⟶ diag 𝔼_p` | `strictTransformation`, `Interpretation.PerfectTransport.toNatTrans`, `.toNatTrans_app_index` | proved |
| "With perfect observational transport, any `‖φ∙‖ = 0`" | `LawvereMetric.gapSize_self`, `.gapSize_eq_zero_of_eq` | proved |

## Section 6: decomposing faithfulness

| Paper | Lean name | Status |
|---|---|---|
| Eq. 6.1, `𝔼_prod` | `TokenString`, `Seqs` (Eq. 3.2), `ContinuationModel` (Eq. 3.7), `ContinuationModel.copresheaf` (Eq. 4.1), `productionMechanism`, `productionExplanation` | defined |
| "one with perfect faithfulness" | `productionExplanation_idealPrediction` | proved |
| "the observations of two models are objects of one category" | `compareModels`, `compareModels_residual` | proved (holds by definition, as in the paper) |
| Eq. 6.2, inherent interpretability | `Understandability.InherentlyInterpretable` | defined (`≪` is a parameter) |
| Understanding as a map `𝔼_verbatim → 𝔼_gist` | `Interpretation` | covered by the general definition |
| Causal-structural versus mechanistic-structural | (prose) | out of scope: a classification, no claim. Proposed reading: a claim is causal-structural when it bounds the residuals of Section 6, which see the mechanism only through edited observations, and mechanistic-structural when it is a property of the mechanism transport `𝕀𝕄` itself, such as being full, faithful or an equivalence. |
| Eq. 6.3, restriction `ι : 𝒦 ↪ ℐ`; one prompt `ι : 1 → ℐ` | `pointAt`, `Explanation.restrict`, `Explanation.ofMechanism_restrict` | defined |
| Eq. 6.4, `𝕀(ι)`, reindexing then interpreting | `Interpretation.restrict`, `Interpretation.restrict_comp` | proved |
| Eq. 6.4, submechanism `(𝕄)_ι` | `reachedInputs`, `submechanism`, `Explanation.localize`, `.localize_prediction` | our reading (see gap 3); proved |
| Eq. 6.5, coherence restricts | `BasicInterpretation.observationGap_restrict` | proved (holds by definition, as in the paper) |
| Restriction cannot raise the residual (implicit in Locality) | `BasicInterpretation.observationalResidual_restrict_le` | proved |
| Sheaf-theoretic gluing of local explanations | none | out of scope: the paper calls it a speculation and gives no definition. Proposed reading: cover the index category by restrictions `ι_k : 𝒦_k ↪ ℐ` that together reach every case; local interpretations that agree on the overlaps glue to a unique global interpretation, whose observational residual is the supremum of the local ones. |
| Eq. 6.6, `𝘲 : 𝒴 → 𝒴 / ker(𝘐𝕐)`, `𝔼_lossy` | `collapse`, `quotientMap`, `lossyMechanism`, `collapseFactor`, `transport_eq_factor_comp_quotientMap`, `collapseFactor_injective` | proved |
| "faithful modulo `𝘐𝕐^lossy`" | `transport_comp_eq_iff` | proved |
| "even if our proxy had exact observations, … could never recover" | `exactProxy_cannot_distinguish` | proved |
| Lawvere metric space | `LawvereMetric`, `LawvereMetric.ofEMetric` | defined |
| Size `‖φ‖ = sup_i d(𝔽 i, 𝔾 i)` | `LawvereMetric.supDist`, `.gapSize`, `.size` | defined |
| Sizes: triangle inequality, restriction, Lipschitz stretch | `LawvereMetric.gapSize_triangle`, `.gapSize_restrict_le`, `.gapSize_comp_le` | proved |
| "Through `-log`, this is the formula of Eq. 4.2" | `internalHom` (Eq. 4.3), `negLog_internalHom`, `logRatioDistance` | proved |
| Eq. 6.7, `r_o = ‖φ𝕐‖` | `BasicInterpretation.observationalResidual`, `.observationalResidual_eq_size`, `.observationalResidual_le_iff` | proved |
| Eq. 6.8, `ε`-observational faithfulness | `BasicInterpretation.IsObservationallyFaithful` | defined |
| Perfect transport gives `r_o = 0` | `BasicInterpretation.observationalResidual_eq_zero_of_perfect` | proved |
| "KL divergence has no triangle inequality" | `klDiv`, `IsProbabilityVector`, `klDiv_not_triangle` | proved, for three probability vectors |
| "Total Variation … can play that role" | `totalVariation` (a `LawvereMetric`) | proved |
| "Jensen-Shannon Distance can play that role" | `JensenShannon.jsDivergence`, `JensenShannon.sqrt_jsDivergence_triangle` (Endres and Schindelin, for nonnegative vectors on a finite set), `JensenShannon.sum_mul_mul_jsDivergence_nonpos` (conditional negative definiteness, the route of the proof), `JensenShannon.jsDivergence_eq_zero_iff`, `jensenShannonDistance` (a `LawvereMetric`), `jensenShannonDistance_symm`, `jensenShannonDistance_eq_zero_iff` | proved |
| The log-ratio distance on `L̂_sem` | `negLog`, `semanticDistance` | defined |
| Section 4 pieces the spectral distance needs: Eqs. 4.5 to 4.8 (similarity, chain closure, classes, direct edges) | `ContinuationData`, `ContinuationData.Similar`, `.equivalence`, `.Class`, `.directEdge`, `.directEdge_pos_iff` | defined (only this minimal piece of Section 4; no hom-objects of Eq. 4.10, no enrichment, no functor `ℚ_ε`) |
| Underlying graph `𝘎(ℚ_ε L_syn)` | `ContinuationData.quotientGraph`, `twoPromptExample_adj` | defined (our precise reading: an edge between distinct classes when the direct edge is positive in either direction) |
| Spectral distance `D_spectral` (Gu, Hua and Liu, reference [78]: Wasserstein distance between normalized-Laplacian spectral measures) | `normalizedLaplacian`, `laplacianSpectrum`, `spectralCDF`, `spectralCDF_monotone`, `wassersteinOne`, `wassersteinOne_symm`, `graphSpectralDistance`, `laplacianSpectrum_top_fin_two`, `laplacianSpectrum_bot_fin_two`, `graphSpectralDistance_top_bot_pos` | defined, with `p = 1`; a Lawvere metric (proved). We define `d_1` by the distribution-function formula `∫ |F_μ - F_ν|`, which equals Gu, Hua and Liu's optimal transport definition on the line; that equality is not proved here |
| `d(h_x^t, h_x^p) = D_spectral(𝘎(ℚ_ε L^t_syn), 𝘎(ℚ_ε L^p_syn))` | `quotientSpectralDistance` | defined, as a `LawvereMetric` on continuation data over a shared finite set of prompts |
| Footnote 41, `D_max` acts like a lossy transport | `LawvereMetric.comap`, `LawvereMetric.comap_supDist`, the `D_max` `example` in `Metric` | proved (`comap_supDist` holds by definition) |
| Eq. 6.9, `r_o(x)`, `r_P(x)`, `ε`-robustness | `BasicInterpretation.pointwiseResidual`, `.perturbationResidual`, `.IsRobustAround` | defined |
| Stable residual gives `r_P = 0`; perfect transport is robust | `BasicInterpretation.perturbationResidual_eq_zero`, `.isRobustAround_of_perfect` | proved |
| States, `𝕄 = 𝕆 ∘ 𝕎` | `StatefulMechanism`, `StatefulMechanism.mechanism` | defined |
| Eq. 6.10, edits on the nose | `StatefulMechanism.edit`, `.edit_mechanism`, `.edit_id`, `.edit_edit` | proved |
| Eq. 6.11, `edit(𝔼)` | `StatefulMechanism.editedExplanation` | defined |
| State alignment `𝘐𝒲`, gaps `φ𝕎`, `φ𝕆` pasting into `φ𝕄` | `StatefulInterpretation`, `StatefulInterpretation.toBasic` | defined |
| Eqs. 6.12 to 6.14, interventional pairing | `InterventionalPairing` | defined |
| Eq. 6.15, intervened interpretation `𝕀^𝑱` | `IntervenedInterpretation` | defined |
| Eqs. 6.16, 6.17, defect `δ𝒲` | `Defect` | defined |
| Eq. 6.18, pasting axiom | `StatefulInterpretation.pastedStateGap`, `.IsPastingOf`, `.intervenedOfDefect`, `.intervenedOfDefect_isPastingOf` | proved (`intervenedOfDefect_isPastingOf` holds by definition) |
| With a codiscrete `𝒲_p`, Eq. 6.18 always holds (see gap 9) | `codiscrete_natTrans_eq`, `StatefulInterpretation.isPastingOf_of_codiscrete`, `StudyArm.isPastingOf_of_codiscrete`, `CounterfactualExample.arm_isPastingOf_and_residual` (an arm with defect residual `1`) | proved |
| Eqs. 6.19, 6.20, defect residual | `defectResidual`, `defectResidual_le_iff` | proved |
| Bound `‖φ𝕎^𝑱 ∘ 𝕏‖ ≤ Lip(𝘑_p) · ‖φ𝕎 ∘ 𝕏‖ + r_δ` | `StatefulInterpretation.stateResidual`, `stateResidual_intervened_le` | proved (see gap 2) |
| Eq. 6.21, perfect interventional transport gives `r_δ = 0` | `defectResidual_eq_zero_of_perfect` | proved |
| Footnote 43, use `𝕎_p` when the proxy runs only on its own states; "that requires a small residual for the state alignment" | `proxyOnlyDefectResidual`, `proxyOnlyDefectResidual_eq_stateResidual`, `proxyOnlyDefectResidual_close` | proved (our precise reading: the proxy-only residual and `r_δ` differ by at most `Lip(𝘑_p)` times a state residual, one in each direction) |
| Eq. 6.22, study arm | `StudyArm`, `StudyArm.residual` | defined |
| Eq. 6.23, interventional study | a family `Arm → StudyArm I` | defined |
| Eq. 6.24, composite arms | `StudyArm.compose` | defined |
| Composite arms: a bound (not in the paper) | `StudyArm.residual_compose_le` | proved |
| Eq. 6.25, `ε`-interventional faithfulness | `IsInterventionallyFaithful`, `maxStatistic`, `meanStatistic`, `isInterventionallyFaithful_max_iff` | proved |
| Eq. 6.26, cross-world transformation | `crossWorldTransformation` | defined |
| Eq. 6.27, measurement `ℳ_i` | `measurement` | defined |
| Eq. 6.28, effect gap `ρ_e(𝑱, i)` | the observational residual of `A.intervened.toBasic` | defined |
| Eqs. 6.29 to 6.31, base, post-edit and cross observations | `StudyArm.baseTarget`, `.baseProxy`, `.postTarget`, `.postProxy`, `.crossBase`, `.crossPost`, `.baseTarget_eq_measurement`, `.postProxy_eq_measurement` | proved |
| Eqs. 6.32, 6.33, effect map and contrast | `contrast` (effect space a seminormed group) | defined |
| Eq. 6.34, effect residual `r_cf` | `StudyArm.effectResidual` | defined |
| Eq. 6.35, perfect counterfactual transport | `StudyArm.PerfectCounterfactual`, `.effectResidual_eq_zero_of_perfect` | proved |
| "It holds when `y_p^× = y_p` and `y_p^{𝑱×} = y_p^𝑱`" | `StudyArm.effectResidual_eq_zero_of_exact` | proved |
| Eq. 6.36, `ε`-counterfactual faithfulness | `IsCounterfactuallyFaithful` | defined |
| Triangle inequality for `r_cf` | `StudyArm.effectResidual_le` | proved |
| Non-stretching effect map: `r_cf(𝑱, i) ≤ r_o(x_i) + ‖ρ_e(𝑱, i)‖`, per case as in the paper | `StudyArm.Nonstretching`, `StudyArm.effectResidual_le_pointwise` | proved (see gap 5) |
| The same with both terms bounded by their suprema | `StudyArm.effectResidual_le_residuals` | proved (a weaker corollary) |
| "observational faithfulness before and after … implies counterfactual faithfulness, tolerances added" (max) | `isCounterfactuallyFaithful_max_of_observational` | proved for the max statistic |
| The same for any monotone subadditive statistic | `IsMonotoneSubadditive`, `maxStatistic_isMonotoneSubadditive`, `meanStatistic_isMonotoneSubadditive`, `isCounterfactuallyFaithful_of_observational` | proved |
| The same for the mean statistic (finitely many arms and cases, at least one arm) | `meanStatistic`, `isCounterfactuallyFaithful_mean_of_observational`, `CounterfactualExample.hypotheses_hold` (a concrete arm where every hypothesis holds and every quantity is positive) | proved; before and after are read as means of the pointwise residuals |
| "The two gaps can cancel" | `cancellation_example` | proved |
| `ε`-causal faithfulness | `IsCausallyFaithful` | defined |
| Perfect causal transport | `isCausallyFaithful_zero_of_perfect` | proved |
| "a mechanism is only observable through its evaluations" | `mechanism_not_determined_by_observations` | proved (our precise reading) |
| "Same causal structure ⇒ not causally identifiable" | `state_not_determined_by_edits` | sanity check: one toy model with a blind readout, not the general claim |
| "Same distributional layer" (citing Zennaro) | none | out of scope: refers to an external framework. Proposed reading: `𝔼_t` and `𝔼_p` share a distributional layer under a study when `𝘐𝕐^𝑱 ∘ edit_t(𝕐_t) = edit_p(𝕐_p)` for every pairing of the study and for the identity pairing. |
| SCMs, factored space models, causal spaces | none | out of scope: pointers to other work. Proposed reading: an acyclic structural causal model gives a `StatefulMechanism` whose states are joint assignments of its variables and whose edits are hard interventions, so every residual of Section 6 applies to it unchanged. |

## Appendix: side quest into mechanistic sameness

| Paper | Lean name | Status |
|---|---|---|
| Bijective on objects gives an isomorphism | `SideQuest.discreteBijection_strictInverses` (isomorphism), `SideQuest.discreteEquivalenceOfBijection` (equivalence) | proved |
| "we have two possible isomorphisms" | `SideQuest.card_discrete_isomorphisms` (bijections), `SideQuest.discreteIsoEquiv` (every isomorphism of discrete categories in `Cat` comes from a unique bijection), `SideQuest.card_discrete_category_isomorphisms` | proved |
| Dropping objects is not a functor | none | out of scope: a functor is total by definition. Proposed reading: an assignment defined on only some objects is a functor out of the full subcategory on those objects, and it extends to `𝒞` only after we choose images for the dropped objects. |
| `r ∘ s = id`, `s ∘ r = id` gives `a ≅ b` | `SideQuest.isoOfInverseArrows` | proved |
| Example 1), fully faithful | `example` in `SideQuest` (identity of the parallel pair) | proved |
| Example 2), full but not faithful | `SideQuest.parallelArrowsCollapse`, `_full`, `_not_faithful` | proved |
| Example i), not full | `SideQuest.separatedArrowsOntoPair`, `SideQuest.not_full_of_endpoints` (every functor with the paper's objects), `SideQuest.separatedArrowsOntoPair_not_full`, `SideQuest.separatedArrowsOntoPair_faithful` | proved |
| Example ii), not full | `SideQuest.separatedArrows`, `SideQuest.separatedArrows_not_full` | proved |
| Functors preserve isomorphisms | `SideQuest.preservesIso` | proved |
| Footnote 53, fully faithful functors reflect them | `SideQuest.reflectsIso` | proved |
| Objectwise isomorphic | `SideQuest.ObjectwiseIsomorphic`, `.objectwiseIsomorphic_of_iso` | proved |
| "we are also lucky" (objectwise need not be natural), with every arrow invertible | `SideQuest.groupoid_objectwiseIsomorphic_not_naturallyIsomorphic` | proved |
| The same, outside the all-invertible setting | `SideQuest.objectwiseIsomorphic_not_naturallyIsomorphic` | proved |
| Triangle identities give an adjunction | `Explanation.PrecisionPair.toAdjunction` (and Mathlib's `Adjunction.mkOfUnitCounit`) | proved |
| Iso unit and counit give an equivalence | `Explanation.PrecisionPair.toEquivalence` (and Mathlib's `Equivalence.mk`) | proved |
| Isomorphism of categories gives equivalence | `SideQuest.equivalenceOfStrictInverses` | proved |
| "Equivalence is weaker than isomorphism" | `SideQuest.equivalent_not_isomorphic` | proved |
| Higher categories, "infinitely many levels" | none | out of scope: no precise claim. Proposed reading: sameness at level `n` is equivalence of `n`-categories, each level is strictly weaker than the one before (equality, isomorphism, equivalence, biequivalence, and so on), and the chain never stabilises. |

## Section 7: interpreting circuit tracing

| Paper | Lean name | Status |
|---|---|---|
| Eq. 7.1, prompts and next-token distributions | `CircuitTracing.NextTokenDistribution`, `CircuitTracing.mechanismExplanation` | defined |
| `𝔼_t`, `𝔼_glob`, `𝔼_local`, `𝔼_w` | `CircuitTracing.Setting`, `.targetExplanation`, `.globalExplanation`, `.localExplanation`, `.globalWeightsExplanation` | defined |
| Eqs. 7.2, 7.3, `ι : 1 → ℐ`, `x_local = 𝕏 ∘ ι` | `pointAt`, `CircuitTracing.Setting.localExplanation_evaluation` | proved |
| `𝔼_att`, the local attribution graph explanation | none | not formalized as an explanation: the paper gives no mechanism `m_att` beyond Eq. 7.13, formalized below. Proposed reading: `𝔼_att = (m_att, x_local, y_local)` on the single prompt, where `m_att` sends the source activations to `∑_s activation(s) · virtualWeight(s)` over the edges kept after super-nodes and pruning. |
| Eq. 7.4, `𝘨 = argmax` | `CircuitTracing.IsArgmax`, `.exists_argmax` | proved |
| "non-injective map with very coarse partitions" | `CircuitTracing.argmax_not_injective` | proved |
| Eq. 7.5, top-1 view, identification up to `ker(𝘨)` | `CircuitTracing.top1View`, `.sameTop1_iff` | proved |
| Figure 9, coarser `𝘨` identifies less | `CircuitTracing.coarser_view_identifies_less`, `coarser_indistinguishable` | proved |
| Eq. 7.6, feature view; injectivity of `ℱ → 𝒴` | `CircuitTracing.FeatureViewIsLossless` | defined (the paper poses a question) |
| Eq. 7.7, freezing attention as an intervention `𝕁_κ` | `StatefulMechanism.edit` with `CircuitTracing.hardIntervention` | defined |
| Eq. 7.8, CLT graph not isomorphic to the target graph | `CircuitTracing.targetWrites`, `.cltWrites`, `.clt_not_isomorphic_to_target` | sanity check: a toy graph of direct writes, built from the paper's sentence; not the real computational graphs |
| Eqs. 7.9, 7.10, hard intervention with target values | `CircuitTracing.hardIntervention`, `.hardIntervention_idempotent`, `.hardIntervention_apply_self` | proved |
| Eq. 7.11, error adjustment, exact on `x_local` | `CircuitTracing.errorAdjusted`, `.errorAdjusted_exact`, `.errorAdjusted_eq_target_iff` | proved at the output level |
| Eq. 7.12, restriction to `m_local` | `Explanation.restrict`, `Interpretation.restrict` | defined (see gap 3) |
| Eq. 7.13, edges are activation times virtual weight | `CircuitTracing.attributionEdge`, `.sum_attributionEdge` | sanity check: holds by definition (`rfl`) once the input is modelled as linear |
| Eq. 7.13, super-nodes keep totals | `CircuitTracing.superNodes_preserve_total` | proved |
| Eq. 7.13, pruning loses exactly the pruned edges | `CircuitTracing.pruning_error` | proved |
| Eq. 7.14, global-weights model, interference | none | out of scope: a qualitative remark. Proposed reading: interference is the observational residual of `𝕀𝕄^{glob→w}`, and the claim is that this residual is positive on every prompt where two features with nonzero virtual weight co-activate differently from how the weights assume. |
| Eq. 7.15, composing interpretations | `MechanismInterpretation.comp`, `.id_comp`, `.comp_id`, `.comp_assoc`; `BasicInterpretation.comp`, `.id_comp`, `.comp_id`, `.comp_assoc`, `.comp_observationGap_restrict` | proved (`comp_observationGap_restrict` holds by definition) |
| Errors accumulate along a chain (not in the paper) | `BasicInterpretation.observationalResidual_comp_le` | proved |
| Figure 10, footnote 49, ablation defect is the effect size | `CircuitTracing.ablation_defect_eq` | sanity check: holds by definition once ablation is modelled as the edit |
| Figure 12, zero-size perturbation has zero defect | `CircuitTracing.zeroPerturbation_defect` | sanity check: the identity edit in both worlds; a direct instance of `gapSize_self` |
| KL versus top-1 orderings across dictionaries; Pearson and Spearman correlations; cosine similarity | none | out of scope: empirical claims about the circuit tracing paper's data. Proposed reading: each correlation is a lossy interpretation from the ablation effect `y_{D_KL}` to the influence score, and the empirical claim is a bound on its residual over the prompts studied, which only data can check. |

## Proposed precise readings

The paper makes no precise claim in the rows below, so they stay out of scope. For each, we
propose one precise reading the author could adopt. None of them is formalized.

* **Causal-structural versus mechanistic-structural (Section 6).** A claim is causal-structural when it bounds the residuals of Section 6, which see the mechanism only through edited observations, and mechanistic-structural when it is a property of the mechanism transport `𝕀𝕄` itself, such as being full, faithful or an equivalence.
* **Sheaf-theoretic gluing (Section 6, Locality).** Cover the index category by restrictions `ι_k : 𝒦_k ↪ ℐ` that together reach every case; local interpretations that agree on the overlaps glue to a unique global interpretation, whose observational residual is the supremum of the local ones.
* **"Same distributional layer" (Section 6, citing Zennaro).** `𝔼_t` and `𝔼_p` share a distributional layer under a study when `𝘐𝕐^𝑱 ∘ edit_t(𝕐_t) = edit_p(𝕐_p)` for every pairing of the study and for the identity pairing.
* **SCMs, factored space models, causal spaces (Section 6).** An acyclic structural causal model gives a `StatefulMechanism` whose states are joint assignments of its variables and whose edits are hard interventions, so every residual of Section 6 applies to it unchanged.
* **Dropping objects is not a functor (appendix).** An assignment defined on only some objects is a functor out of the full subcategory on those objects, and it extends to `𝒞` only after we choose images for the dropped objects.
* **Higher categories, "infinitely many levels" (Section 6 and appendix).** Sameness at level `n` is equivalence of `n`-categories, each level is strictly weaker than the one before (equality, isomorphism, equivalence, biequivalence, and so on), and the chain never stabilises.
* **`𝔼_att`, the local attribution graph (Section 7).** `𝔼_att = (m_att, x_local, y_local)` on the single prompt, where `m_att` sends the source activations to `∑_s activation(s) · virtualWeight(s)` over the edges kept after super-nodes and pruning.
* **Eq. 7.14, interference in the global-weights model (Section 7).** Interference is the observational residual of `𝕀𝕄^{glob→w}`, and the claim is that this residual is positive on every prompt where two features with nonzero virtual weight co-activate differently from how the weights assume.
* **Empirical claims about the circuit tracing paper's data (Section 7).** Each correlation is a lossy interpretation from the ablation effect `y_{D_KL}` to the influence score, and the empirical claim is a bound on its residual over the prompts studied, which only data can check.

## Open

Nothing. Footnote 32, the last open claim, is proved in `Oplax`. The 2-cell at a path of
generating arrows is the pasting of the generator gaps along it. `Paths.lift` sends a composite
path to the composite functor only up to a proved equality, so the proof restates its recursion
as `PathPasting.pathMap`, which agrees with it by definition.

## Gaps and ambiguities found while formalizing

1. **A gap's size ignores the gap.** Section 6 defines `‖φ‖ = sup_i d(𝔽 i, 𝔾 i)` for
   `φ : 𝔽 ⇒ 𝔾`. This depends only on `𝔽` and `𝔾`, never on the components of `φ`. Worse,
   the 2-cell must exist for the size to be read. If `𝒴` is a bare set (a discrete
   category, as Equation 7.1 suggests), a gap `𝘐𝕐 ∘ 𝕐_t ⇒ 𝕐_p` exists only when the two
   observations are equal, so every size is zero. If `𝒴` is the underlying ordinary
   category of the Lawvere metric space, arrows exist only at distance zero, with the same
   result. The framework needs observation categories with arrows between observations
   at positive distance. We use codiscrete categories (one arrow between any two objects)
   in `Production` and `CircuitTracing`. The author may want to say which category
   structure `𝒴` carries.
2. **The bound after Equation 6.19 does not use Equation 6.18.** The inequality
   `‖φ𝕎^𝑱 ∘ 𝕏‖ ≤ Lip(𝘑_p) · ‖φ𝕎 ∘ 𝕏‖ + r_δ` follows from the triangle inequality and the
   Lipschitz bound alone (`stateResidual_intervened_le`). The pasting axiom plays no role,
   for the same reason as gap 1.
3. **`𝕀(ι)` is not an interpretation in the sense of Equation 5.12.** Equation 5.12 fixes
   the index category, while `𝕀(ι)` changes it. The paper says so ("a reindexing followed by
   an interpretation"). Equation 7.15 then composes `𝕀(ι)` with interpretations as if they
   were the same kind of arrow. Also, a mechanism bundle `𝕀𝕄^(ι) : 𝕄_Local → m_local` would
   need an input transport from all prompts to the single local prompt, which exists, but
   its mechanism gap would need an arrow from every prediction to the local one. We read
   Equation 7.15 as "compose the mechanism interpretations, then restrict", and prove that
   restricting commutes with composing (`BasicInterpretation.comp_observationGap_restrict`).
   The submechanism `(𝕄)_ι` of Equation 6.4 is also undefined in the paper; we read it as the
   restriction of `𝕄` to the inputs the local explanation reaches.
4. **Perturbations need addition on inputs.** Equation 6.9 writes `x + ζ` for a prompt `x`.
   Prompts are strings, so this presupposes an embedding. We assume an `Add` structure on
   inputs.
5. **The direction of "does not stretch distances".** The Lawvere metric need not be
   symmetric, and the gaps run from the transported target observation to the proxy
   observation. The effect residual bound needs `‖Ξ(b) - Ξ(a)‖ ≤ d(a, b)` only when `a` is a
   transported target observation and `b` the proxy observation it is compared with. The order
   of the pair matters because `d` need not be symmetric. `StudyArm.Nonstretching` asks for the
   bound at every pair, which is stronger: the norm is symmetric, so it bounds by both `d(a, b)`
   and `d(b, a)`. The theorems hold under this stronger hypothesis; the weaker one is not
   formalized.
6. **KL with zero probabilities.** The paper's KL is the usual one. Mathlib's `log 0 = 0`
   gives the right value when `p(a) = 0`, but not when `q(a) = 0 < p(a)`. Our `klDiv` is meant
   for full-support `q`. In the counterexample `p = (1, 0)` has a zero entry, which is the
   harmless case; `q` and `r`, the second arguments, have full support.
7. **`L̂_sem` is an enriched category.** Equation 6.1 puts an `[0, 1]`-enriched category in
   the place of an ordinary observation category. We use the codiscrete category on its
   objects, with the `-log` distance of Equation 4.2 as the metric (`semanticDistance`).
8. **`≪` in Equation 6.2 is undefined.** We take it as a parameter.
9. **The proxy state category `𝒲_p` must be codiscrete.** This is gap 1 one level down. The
   state gap `φ𝕎 : 𝘐𝒲 ∘ 𝕎_t ⇒ 𝕎_p` and the defect `δ𝒲 : 𝘐𝒲^𝑱 ∘ 𝘑_t ⇒ 𝘑_p ∘ 𝘐𝒲` are 2-cells
   into `𝒲_p`. They are fields of `StatefulInterpretation` and `StudyArm`, so an arm cannot be
   built without them. If `𝒲_p` is discrete, or the underlying ordinary category of its
   Lawvere metric, they exist only where the two routes are at distance zero, and every state
   residual and defect residual is zero (an argument, not formalized here). The paper first
   asked only that `𝒲_p` be a Lawvere metric space. It now asks `𝒲_p` to be codiscrete with a
   Lawvere metric, like `𝒴_p`. Every concrete arm here (`CounterfactualExample.arm` and the
   bridge arms) uses a codiscrete state category, with gaps and defect given by
   `Codiscrete.natTrans`; any function on states is then a functor (`Codiscrete.functorOfFun`),
   so arbitrary edits stay available.
   With a codiscrete `𝒲_p` the pasting axiom 6.18 always holds
   (`StatefulInterpretation.isPastingOf_of_codiscrete`), so it adds no condition. The readout
   gap `φ𝕆` lands in `𝒴_p`, which gap 1 already makes codiscrete. The target's state category
   needs nothing.

## Confirmations and scope choices

* **The side quest's luck is needed.** The appendix says "we are also lucky" when an
  objectwise isomorphism turns out to be natural. We confirm that the luck is needed, even
  in the appendix's setting where every arrow is invertible: in the group `ℤ/2` as a
  one-object category, the identity and trivial functors are objectwise but not naturally
  isomorphic (`SideQuest.groupoid_objectwiseIsomorphic_not_naturallyIsomorphic`).
* **Coherence is formalized under Equation 5.3.** The paper states coherence (Equation
  5.13) under its assumptions, Equation 5.2 and `ℤ = Δ ∘ 𝕐`. The first form `Δ_p ∘ φ𝕐` has
  the type of `φℤ` only after rewriting with those equations. We chose the ideal setting of
  Equation 5.3, where the rewriting is definitional (`IdealInterpretation.Coherent`). Sections
  6 and 7 use only that setting.

## Concrete examples

* Weather forecasts and two readers (`Understandability`).
* Squaring on `ℝ`, globally and at one point (`ScopeExample`).
* Multiplication by `1` and by `2` on `(ℕ, ·)` as two mechanism gaps (`MechanismGapExample`).
* Three distributions on two outcomes that break KL's triangle inequality (`klDiv_not_triangle`).
* Two distributions that `D_max` cannot tell apart (`Metric`, footnote 41).
* Two mechanisms with the same observations; two state functors that no edit can separate
  (`Causal`).
* The parallel pair, the walking arrow, an idempotent monoid, the group `ℤ/2` and the
  codiscrete category on two objects (`SideQuest`).
* `(0.6, 0.4)` and `(0.7, 0.3)` under top-1 (`CircuitTracing`).

## Shared code and bridges

* `LawvereMetric` is now an abbreviation of the shared `LeanInterp.LawvereMetric`
  (`LeanInterp/Common/LawvereMetric.lean`). `ofEMetric`, `comap`, `IsLipschitz`, `supDist` and
  its lemmas, `internalHom`, `negLog_internalHom` and `logRatioDistance` keep their names as
  aliases. `negLog` (Production) is the shared `LeanInterp.negLog` on `[0, 1]`.
* `klDiv`, `IsProbabilityVector` and `klDiv_not_triangle` are aliases of
  `LeanInterp/Common/Information.lean`. `totalVariation` is built on
  `LeanInterp.totalVariationDist`. `JensenShannon.jsDivergence` and its basic lemmas are
  aliases of `LeanInterp.jsDivergence`.
* New: `totalVariation_isSymmetric_isSeparated` and `jensenShannonEMetricSpace`. Total variation
  and the Jensen-Shannon distance are genuine extended metrics (Mathlib `EMetricSpace`).
* Bridges to Bradley and Vigneaux (`LeanInterp/Bridges/TextMagnitudeWanderings.lean`, listed in
  `LeanInterp/Bridges/STATUS.md`): a language model is a mechanism into Eq. 7.1's
  observations; the semantic distance of Section 6 is the text metric `-ln π(y | x)`, reversed;
  top-1 (Eq. 7.4) is nearest-neighbour search in that metric.
* Bridges to Geiger et al. and Zhu et al. (`LeanInterp/Bridges/WanderingsGeiger*.lean`,
  `WanderingsZhu*.lean`, listed in `LeanInterp/Bridges/STATUS.md`): exact transformations are
  strict interpretations; IIA is `1` iff the interchange study has zero defect; the approximate
  abstraction score is `1` minus the mean statistic of Eq. 6.25; Geiger's ablation bit is the
  Figure 10 defect; Zhu's well-defined macro models are `0`-interventionally faithful; auditing
  and editing are observational and counterfactual faithfulness.
* `normalizedLaplacian` is now an `abbrev` of the shared `WeightedGraph.normalizedLaplacian` of
  `LeanInterp/Common/GraphLaplacian.lean`, applied to the graph with weights `0` and `1`
  (`normalizedLaplacian_eq` gives the old formula). From the shared code: the spectrum has one
  eigenvalue per vertex (`card_laplacianSpectrum`), every eigenvalue lies in `[0, 2]`
  (`mem_Icc_of_mem_laplacianSpectrum`), and the spectral distance between non-empty graphs is at
  most `2` (`graphSpectralDistance_le_two`, via `wassersteinOne_dist_le`).
* Bridges to D'Acunto, Di Lorenzo and Barbarossa are listed in `LeanInterp/Bridges/STATUS.md`
  (`Bridges/WanderingsNetworks*.lean`).
* `Bridges/LLMWanderings*.lean` (rows in `LeanInterp/Bridges/STATUS.md`): a transformer is a mechanism
  whose observations are next-token distributions; top-1, a layer-sum form of Eq. 7.13 (with an
  assumed factorization) and ablation (Fig. 10) are instantiated.

## Bridge to Lorenz and Tull

`LeanInterp/Bridges/CompositionalWanderings` connects this formalization with Lorenz and
Tull's *Causal and Compositional Abstraction* (`LeanInterp/CompositionalAbstraction`). Its
`STATUS.md` (`LeanInterp/Bridges/STATUS.md`) lists every claim. In short:

* Every L-T downward or upward abstraction gives an interpretation (Figure 7) whose transports
  are L-T's maps `τ`. It is strict (Equation 5.17) exactly when the abstraction is exact.
* The size `‖φ𝕐‖` of its observation gap is a consistency defect. Size zero means exact
  abstraction when the metric separates points, and not otherwise.
* The bridge respects composition (Equation 7.15 against L-T's Proposition 17), and defects add
  up along a chain.
* An explanation is an L-T model of the shape signature in `Cat`. A strict interpretation with
  epic transports is an L-T downward abstraction and a component-level abstraction.
* Among the differences: transports need not be epic here, the apex is fixed
  here, the shape is fixed here, and the oplax 2-cells of footnote 32 have no L-T counterpart.
