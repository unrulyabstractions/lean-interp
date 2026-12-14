# Status: bridges between the formalizations

Each row is one bridge theorem between two papers. Status words follow the paper folders:
**proved** (a complete Lean proof of the row), **counterexample** (a Lean proof that two notions
differ, with an instance that meets both sides' hypotheses), **sanity check** (a toy instance).

## Wanderings and Geiger et al. (causal abstraction)

`Wanderings` is Rios-Sialer, *Category-Theoretic Wanderings into Interpretability*, Sections 5 to
7. `Geiger` is Geiger et al., *Causal Abstraction* (arXiv:2301.04709).

| Bridge | Lean name | File | Status |
|---|---|---|---|
| Geiger's `(τ, ω)` induce a Wanderings interpretation: low model = target mechanism on the domain of `ω`, high model = proxy mechanism, `𝘐𝕏 = ω`, `𝘐𝕐 = τ` on solution sets, codiscrete categories | `Bridges.WanderingsGeiger.geigerInterpretation` | `WanderingsGeiger.lean` | defined |
| The interpretation is strict (Wanderings Eq. 5.17) exactly when Geiger's Eq. 3 holds on the domain of `ω`; no uniqueness of solutions needed | `geigerInterpretation_isStrict_iff`, `perfectTransport_iff` | `WanderingsGeiger.lean` | proved |
| An exact transformation (Def. 25) gives a strict interpretation | `CausalAbstraction.IsExactTransformation.geigerInterpretation_isStrict` | `WanderingsGeiger.lean` | proved |
| Every bijective translation (Theorem 30) gives a strict interpretation (an instance of the previous row) | `translate_geigerInterpretation_isStrict` | `WanderingsGeiger.lean` | sanity check |
| A constructive abstraction (Def. 33) is exactly an alignment whose interpretation `(τ^π, ω^π)` is strict | `isConstructiveAbstraction_iff_isStrict` | `WanderingsGeiger.lean` | proved, assuming two values per low-level variable (as `isConstructiveAbstraction_iff` does) |
| Under the discrete metric, the observational residual `r_o` (Wanderings Eq. 6.7) is `0` exactly when Eq. 3 holds on the domain of `ω`, and `1` exactly when it fails somewhere | `discreteMetric`, `geigerObservationalResidual_eq_zero_iff`, `geigerObservationalResidual_eq_one_iff` | `WanderingsGeiger.lean` | proved |
| A strict instance with residual `0` and a non-strict instance with residual `1` on a one-variable model | `Toy.strict_example`, `Toy.not_strict_example` | `WanderingsGeiger.lean` | sanity check |
| Interchange interventions (Geiger Def. 44, Sec. 2.5) as Wanderings edits (Eq. 6.10): an arm reruns each low-level run with the patch (`rerun`); cases are base inputs; `𝘐𝒲 = 𝘐𝕐 = τ`; distances compare outputs (`outputMetric`, the 0/1 metric behind IIA) | `rerun`, `baseRuns`, `translatedRuns`, `translation`, `interchangeArm`, `interchangeStudy`, `outputMetric` | `WanderingsGeigerInterchange.lean` | defined |
| Geiger's output match is `1` exactly when the output distance is `0` | `outputMetric_dist_eq_zero_iff` | `WanderingsGeigerInterchange.lean` | proved |
| An interchange arm has defect residual `r_δ = 0` (Eqs. 6.19, 6.20) exactly when every patched run matches the high-level run on the outputs | `interchangeArm_residual_eq_zero_iff` | `WanderingsGeigerInterchange.lean` | proved, assuming the rerun reads each base input back (`hreadL`) and the proxy edit reaches the compared high-level run (`hhigh`) |
| The interchange study is `0`-interventionally faithful (Eq. 6.25, max statistic) exactly when every (base, patch) pair matches | `interchangeStudy_faithful_iff` | `WanderingsGeigerInterchange.lean` | proved, same assumptions |
| Expected output match of Eq. 6 is `1` exactly when the study is `0`-interventionally faithful | `approximationScore_eq_one_iff_faithful` | `WanderingsGeigerInterchange.lean` | proved, for a distribution with full support on (base, patch) pairs |
| IIA (Def. 48) `= 1` exactly when the interchange study has zero defect | `iia_eq_one_iff_faithful` | `WanderingsGeigerInterchange.lean` | proved, same assumptions, with the proxy edit reaching `Solve(H_{ω^π(base ∘ patch)})` |
| A rerun of the high-level model meets the proxy hypothesis when `τ` translates base runs to the right high-level input | `rerun_high_of_translates` | `WanderingsGeigerInterchange.lean` | proved |
| Activation patching (Sec. 3.4) as an arm: zero defect exactly when every patched run matches | `activationPatchArm_residual_eq_zero_iff` | `WanderingsGeigerInterchange.lean` | proved; hypotheses shown to hold on two colliders in `Collider.activationPatch_hypotheses_hold` |
| Non-degenerate instance: two colliders `F`, `G` with base inputs `X := x` and patch `Z := 1`; every hypothesis holds, faithfulness is `∀ x, F x 1 = G x 1`, both outcomes occur, and IIA under the identity alignment and a uniform distribution is `1` exactly then | `identityAlignment`, `Collider.hypotheses_hold`, `Collider.faithful_iff`, `Collider.faithful_examples`, `Collider.iia_example` | `WanderingsGeigerInterchange.lean` | proved (sanity check of the hypotheses) |
| Exact match and output match are `1` minus a 0/1 distance | `exactMetric`, `exactMatch_eq_one_sub`, `outputMatch_eq_one_sub` | `WanderingsGeigerApprox.lean` | proved |
| Named interventions as a study: arm `i` edits every state to the run under `realize i` / `target i`; its defect residual is the distance inside Geiger's Eq. 6 | `interventionStudy`, `interventionStudy_residual`, `studyResiduals` | `WanderingsGeigerApprox.lean` | defined; residual proved (for a nonempty set of cases) |
| Geiger's score (Eq. 6, expectation) is `1 - E_P[r_δ]` for any similarity that is `1` minus a distance bounded by `1` | `approximationScore_eq_one_sub_expectation` | `WanderingsGeigerApprox.lean` | proved |
| Under the uniform distribution on finitely many interventions, the score is `1 -` Wanderings' mean statistic (Eq. 6.25, `T = mean`) | `approximationScore_uniform_eq` | `WanderingsGeigerApprox.lean` | proved, for a similarity `1` minus a distance bounded by `1` |
| `η`-approximate transformation (Def. 41) iff `(1 - η)`-interventionally faithful under the mean (Wanderings Eq. 6.25) | `isApproximateTransformation_iff_faithful_mean` | `WanderingsGeigerApprox.lean` | proved, for `η ≤ 1`, the uniform distribution, and a similarity `1` minus a distance bounded by `1`; instance `Toy.approximate_of_mean`. "Def. 41" here is the upstream `IsApproximateTransformation`, the score cutoff `η ≤ score` alone: it drops Def. 41's intervention algebras and surjectivity of `τ` and `ω`, scores the chosen solution `.solve`, and draws `P` over named interventions |
| `ε`-interventional faithfulness under the max gives a `(1 - ε)`-approximate transformation for every distribution | `approximationScore_ge_of_faithful_max` | `WanderingsGeigerApprox.lean` | proved, for finite `ε` and a similarity `1` minus a distance bounded by `1` |
| `ε`-causal faithfulness (Wanderings, `IsCausallyFaithful`, max interventional statistic) gives a `(1 - ε)`-approximate transformation | `approximateTransformation_of_causallyFaithful` | `WanderingsGeigerApprox.lean` | proved (it uses the interventional part only); hypotheses shown to hold in `Toy.causallyFaithful_example`, a degenerate instance (`ε = 0`, zero noise measure, zero effect map) |
| The max bound has no converse: two interventions, one matching, give score `1/2` and mean `1/2` but max residual `1` | `Toy.max_differs` | `WanderingsGeigerApprox.lean` | counterexample |
| Wanderings' ablation (Fig. 10) on Geiger's ablation study (§3.5): runs as states, the ablation edit, the component metric, the defect `r_δ` | `ablationEdit`, `runState`, `componentMetric`, `ablationDefect`, `ablationDefectAt`, `ablationDefect_eq` | `WanderingsGeigerAblation.lean` | defined; `r_δ = sup_x` defect at `x` proved via `CircuitTracing.ablation_defect_eq` |
| Geiger's collider bit `Z` on the ablated run is `1` iff the Wanderings defect at that input is nonzero | `ablatedBit_eq` | `WanderingsGeigerAblation.lean` | proved, assuming both runs read the input back |
| Collider Eq. 3 on an ablated input iff defect `1` there and the expected output | `collider_correspond_ablated_iff_defect` | `WanderingsGeigerAblation.lean` | proved, assuming unique solutions and inputs read back |
| A collider abstraction on every ablated input forces `r_δ = 1`; `r_δ = 0` breaks it on every input | `ablationDefect_eq_one_of_correspond`, `not_correspond_of_ablationDefect_eq_zero` | `WanderingsGeigerAblation.lean` | proved, same hypotheses |
| The converse fails: an ablation that moves the component on one input only has `r_δ = 1` and breaks the collider abstraction on the other input | `Example.defect_one_but_not_abstraction` | `WanderingsGeigerAblation.lean` | counterexample (meets every hypothesis of `collider_correspond_ablated_iff_defect`) |
| Instances of the forward results: Geiger's bit is `1` where the component moves; with the bit `Z` as component the collider abstraction holds everywhere and `r_δ = 1`; with a constant component `r_δ = 0` and the abstraction fails everywhere | `Example.ablatedBit_true`, `Example.bitStudy_correspond_and_defect_one`, `Example.constStudy_defect_zero` | `WanderingsGeigerAblation.lean` | sanity check |

## Bradley and Vigneaux (text magnitude) and Wanderings

`TextMagnitude` is Bradley and Vigneaux, *The magnitude of categories of texts enriched by
language models* (arXiv:2501.06662). `Wanderings` is Rios-Sialer, *Category-Theoretic Wanderings
into Interpretability*. Both now share `LeanInterp/Common/LawvereMetric.lean` (one Lawvere metric)
and `LeanInterp/Common/Information.lean` (Shannon, Tsallis, KL, Jensen-Shannon, total variation).
All names below are in `Bridges.TextMagnitudeWanderings` unless qualified.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A language model (Section 2.2) is exactly a mechanism from prompts to Eq. 7.1's next-token distributions on `A ∪ {†}`; the target explanation of Eqs. 7.1 and 7.3 | `nextTokenDistribution`, `languageModelEquiv`, `targetExplanation`, `nextTokenDistribution_apply` | `TextMagnitudeWanderings.lean` | proved (an equivalence) |
| Eq. 7.1's simplex is the shared `LeanInterp.IsProbabilityVector` | `mem_nextTokenDistribution_iff` | `TextMagnitudeWanderings.lean` | proved |
| Difference: Wanderings' `A_ext` has a start symbol `t_sos` that a model never predicts; moving to `A_ext` is injective but misses the point mass on `t_sos` | `ExtendedAlphabet`, `addStartSymbol`, `addStartSymbol_injective`, `startPointMass_not_mem_range` | `TextMagnitudeWanderings.lean` | counterexample |
| The `[0, ∞]`-category `M` of Section 2.17 is the shared Lawvere metric `d(x, y) = -ln π(y \| x)`; `LawvereBase`-categories are exactly Lawvere metrics | `TextMagnitude.lawvereMetricEquiv`, `TextMagnitude.LanguageModel.lawvereMetricEquiv_toLawvereMetric` | `TextMagnitude/Enrichment.lean` | proved |
| Gap sizes (Wanderings Section 6) in the text metric: zero exactly when every proxy text surely continues its target text | `textObservationMetric`, `gapSize_textMetric_eq_zero_iff`, `gapSize_root_rootTrue` | `TextMagnitudeWanderings.lean` | proved, with a sanity check of size `ln 3` |
| Difference: the text metric is not symmetric (unlike total variation and Jensen-Shannon), so no extended pseudometric has it as distance | `textMetric_not_isSymmetric`, `textMetric_not_ofEMetric` | `TextMagnitudeWanderings.lean` | counterexample (random model on `Bool`, cutoff `2`: `d(⊥, ⊥ true) = ln 3`, `d(⊥ true, ⊥) = ∞`) |
| The text metric is skeletal, so its symmetrization is a Mathlib `EMetricSpace` | `TextMagnitude.LanguageModel.toLawvereMetric_isSkeletal`, `textEMetricSpace` | `TextMagnitudeWanderings.lean` | proved |
| Wanderings' semantic log-ratio distance (Section 6, Eq. 4.2 through `-log`) between the copresheaves `π(- \| x)` and `π(- \| y)` is exactly `d(y, x)` (enriched Yoneda) | `toContinuationModel`, `semanticDistance_copresheaf`, `LeanInterp.LawvereMetric.logRatioDistance_yoneda` | `TextMagnitudeWanderings.lean` | proved |
| The observational residual of `Wanderings.compareModels` between two language models is `sup_x sup_z (d_q(x, z) - d_p(x, z))` | `compareModels_residual_textMetric` | `TextMagnitudeWanderings.lean` | proved (by definition) |
| Eq. 7.4 for a language model: the top-1 symbol gives the nearest one-step continuation in the text metric, and nearest is the same as most likely | `isArgmax_nearest`, `isNearest_iff`, `dist_extend` | `TextMagnitudeWanderings.lean` | proved, with a sanity check of the hypotheses |
| Top-1 (Eq. 7.5) cannot separate two different language models that the text metric separates | `top1_cannot_separate` | `TextMagnitudeWanderings.lean` | counterexample (stop probabilities `0.6` and `0.7`) |
| The slope of magnitude at `t = 1` (Eq. 12) is `∑_x (ln (#A + 1) - D(p_x ‖ u))`; it is at most `#(ob M \ T(⊥)) ln (#A + 1)`, with equality exactly for uniform next-symbol distributions | `hasDerivAt_magnitudeFunction_one_klDiv`, `deriv_magnitudeFunction_one_le`, `deriv_magnitudeFunction_one_eq_max_iff` | `TextMagnitudeWanderings.lean` | proved, with the random model as a sanity check |
| Jensen-Shannon (Wanderings Section 6) is the `t → 1` limit of the Tsallis gap `H_t(m) - (H_t(p) + H_t(q)) / 2` | `tendsto_tsallisGap_jsDivergence` | `TextMagnitudeWanderings.lean` | proved, with a sanity check |

## Lorenz and Tull and Wanderings (compositional abstraction)

`L-T` is Lorenz and Tull, *Causal and Compositional Abstraction* (arXiv:2602.16612), formalized
in `LeanInterp/CompositionalAbstraction`. `Wanderings` is as above. The files are in
`CompositionalWanderings/`. Every row marked proved has a complete Lean proof, with no
placeholder proofs and no new axioms. No claim is left open.

### Reading guide

Both papers draw the same square. A low-level process and a high-level process are compared by
"run low, then translate" against "translate, then run high". L-T ask the square to commute
(Equation (15)). Wanderings allow a 2-cell, the **gap**, in the square and measure its size
(Section 6). The bridge makes this precise in two directions.

Read the files in `CompositionalWanderings/` in this order.

1. `Basic.lean`. Thin and codiscrete categories, and Lawvere metrics that separate points.
   A **codiscrete** category has exactly one arrow between any two objects, so a gap always
   exists and only its size carries information. A **discrete** category has only identity
   arrows, so a gap exists only when the square commutes.
2. `Consistency.lean`. From L-T to Wanderings. Any family of L-T consistency obligations (a
   **case** is a pair of answers that must agree) gives a Wanderings interpretation between two
   ideal explanations. The target answers at the low level, the proxy at the high level, and
   both transports are `τ`. Downward abstractions give one case per high-level query, upward
   abstractions one case per pair `(q_L, ω q_L)`.
3. `Approximate.lean`. The size of the observation gap of that interpretation is a
   **consistency defect**: the largest distance between `τ(f_L l)` and `f_H(τ l)`.
4. `Composition.lean`. The bridge respects L-T's Proposition 17 and Wanderings' Equation 7.15.
5. `Shape.lean`. From Wanderings to L-T. An explanation is an L-T model of the shape
   signature in `Cat`, and a strict interpretation with epic transports is an L-T downward and
   component-level abstraction.
6. `ShapeExamples.lean`. Examples that separate the frameworks.

The per-query bridge (items 2 to 4) works in L-T's deterministic semantics `C = Type`. The
shape-level bridge (item 5) works in `C = Cat`.

### Bridge claims

Status words: **proved** (a theorem or a construction that typechecks), **sanity check** (a
small theorem on a concrete model that shows the hypotheses of a proved row can be met).

#### From L-T to Wanderings

| Claim | Lean name | File | Status |
|---|---|---|---|
| Equation (15) in `Type` is pointwise equality `τ(f_L l) = f_H(τ l)` | `consistent_iff_pointwise`, `Obligations.consistent_iff_forall` | `Consistency.lean` | proved |
| A family of L-T obligations gives a Wanderings interpretation (Figure 7) with transports `τ` | `Obligations`, `Obligations.targetExplanation`, `.proxyExplanation`, `.idealInterpretation`, `.interpretation`, `.mechanismInterpretation` | `Consistency.lean` | proved (a construction) |
| The mechanism square and the observation square commute exactly when the obligations hold | `Obligations.mechanism_comm_iff`, `Obligations.observation_comm_iff` | `Consistency.lean` | proved |
| Perfect observational transport (Eq. 5.17) exactly when the obligations hold | `Obligations.perfectTransport_iff` | `Consistency.lean` | proved |
| For thin proxy categories, strict (all gaps identities) is the same as perfect transport | `Interpretation.isStrict_iff_perfectTransport` | `Basic.lean` | proved |
| The interpretation is strict exactly when the obligations hold | `Obligations.isStrict_iff` | `Consistency.lean` | proved |
| A type alignment with a query map is a downward abstraction (Def. 15) exactly when its interpretation is strict | `queryObligations`, `isStrict_iff_downward`, `downwardOfIsStrict` | `Consistency.lean` | proved |
| A downward abstraction gives a strict interpretation | `downwardObligations`, `downward_isStrict` | `Consistency.lean` | proved |
| An upward abstraction (Def. 16) gives a strict interpretation; every high-level query occurs in a case | `upwardObligations`, `upward_isStrict`, `upward_cases_cover` | `Consistency.lean` | proved |
| In the discrete encoding a mechanism gap exists exactly when the obligations hold | `Obligations.nonempty_discreteGap_iff` | `Consistency.lean` | proved |
| L-T's toy abstraction gives a strict interpretation; the reading "count is nonzero" does not | `ToyExample.count_isStrict`, `ToyExample.atLeastOne_not_isStrict` | `Approximate.lean` | sanity check |

#### From Wanderings back to L-T

| Claim | Lean name | File | Status |
|---|---|---|---|
| The shape `𝒮` is an L-T signature, and an explanation is an L-T model of it in `Cat` | `shapeSignature`, `explanationModel` | `Shape.lean` | proved (a construction) |
| The L-T functor of that model is the Wanderings diagram (Eqs. 5.4, 5.5) | `explanationModel_functor` | `Shape.lean` | proved |
| `Cat` is a copy-discard category in which every functor is deterministic | `catCopyDiscard` | `Shape.lean` | proved (an instance from Mathlib's Cartesian structure) |
| Equation (15) at every generating arrow is the same as perfect transport (Eq. 5.17) | `transportComponents`, `transportAlignment`, `consistent_iff_perfectTransport` | `Shape.lean` | proved |
| A strict interpretation with epic transports is a downward abstraction (Def. 15) | `PerfectTransport.toDownward` | `Shape.lean` | proved |
| Its natural transformation of Def. 15 is the natural transformation of Eq. 5.17 | `toDownward_natTrans` | `Shape.lean` | proved |
| The same interpretation is a component-level abstraction (Def. 46) with structure functor the identity of the shape, and Prop. 47 gives back the transports | `explanationAbstractModel`, `PerfectTransport.toComponent`, `toComponent_toDownward_tau` | `Shape.lean` | proved |
| A strict interpretation whose transports are all negation is a downward and a component-level abstraction with non-identity `τ` | `NegationExample.perfect`, `.epi`, `.downward`, `.downward_tau_input_ne_id`, `.component`, `.component_toDownward_tau_input_ne_id` | `ShapeExamples.lean` | sanity check |

#### Approximate abstraction

| Claim | Lean name | File | Status |
|---|---|---|---|
| The consistency defect is Wanderings' size `‖φ𝕐‖` of the observation gap | `Obligations.outputMetric`, `Obligations.defect` | `Approximate.lean` | proved (a definition, by construction equal to the size) |
| The defect, spelled out as a supremum over cases and inputs | `Obligations.outputMetric_dist_case`, `.dist_le_defect`, `.defect_le_iff`, `.defect_eq_iSup` | `Approximate.lean` | proved |
| Consistent obligations have defect zero, for any metrics | `Obligations.defect_eq_zero_of_consistent`, `QueryAlignment.defect_ofDownward` | `Approximate.lean`, `Composition.lean` | proved |
| Zero defect means exact abstraction, when the metrics separate points | `Obligations.defect_eq_zero_iff`, `Obligations.isStrict_iff_defect_eq_zero`, `QueryAlignment.toDownward` | `Approximate.lean`, `Composition.lean` | proved |
| Separation cannot be dropped: a blind metric gives defect zero to an inconsistent pair | `BlindExample.blindMetric_not_separates`, `BlindExample.defect_zero_not_downward` | `Approximate.lean` | proved |
| The shift alignment on real numbers is strict exactly when there is no shift | `ShiftExample.shiftAlignment_defect`, `ShiftExample.realMetric_separates`, `ShiftExample.shift_isStrict_iff` | `Composition.lean` | sanity check |

#### Composition

| Claim | Lean name | File | Status |
|---|---|---|---|
| Query alignments (Def. 15 without consistency) compose as in Prop. 17 | `QueryAlignment`, `QueryAlignment.comp`, `QueryAlignment.ofDownward_comp`, `QueryAlignment.id` | `Composition.lean` | proved |
| The mechanism interpretation of a composite is the composite of mechanism interpretations (Prop. 17 against Eq. 7.15) | `QueryAlignment.alongObligations`, `QueryAlignment.mechanismInterpretation_comp` | `Composition.lean` | proved |
| The identity alignment gives the identity interpretation | `QueryAlignment.mechanismInterpretation_id` | `Composition.lean` | proved |
| Defects add up: `defect(A ∘ B) ≤ L · defect(A) + defect(B)` when every `τ'_Y` is `L`-Lipschitz | `QueryAlignment.defect_comp_le`, `QueryAlignment.defect_along_le` | `Composition.lean` | proved |
| The bound is attained, with both defects `1` and composite defect `2` | `ShiftExample.lipschitz_one`, `ShiftExample.comp_defect`, `ShiftExample.defect_comp_attained` | `Composition.lean` | sanity check |
| "Naturality on generators suffices": Wanderings' `strictTransformation` equals L-T's `liftNatTrans` | `strictTransformation_eq_liftNatTrans` | `Shape.lean` | proved |
| Component-level abstraction (L-T Section 6) against generator-wise transformations (Eq. 5.12) | `PerfectTransport.toComponent` | `Shape.lean` | proved for structure functor the identity; see difference 4 |

#### Oplax transformations

| Claim | Lean name | File | Status |
|---|---|---|---|
| With thin proxy categories every gap is determined by its endpoints, so the oplax 2-cells of footnote 32 carry nothing beyond Eq. 5.17 | `Interpretation.isStrict_iff_perfectTransport` | `Basic.lean` | proved |
| In L-T's discrete world a gap is a proof of Eq. (15): it exists only when the square commutes | `Obligations.nonempty_discreteGap_iff` | `Consistency.lean` | proved |
| An upward abstraction gives a strict interpretation, not a lax one | `upward_isStrict` | `Consistency.lean` | proved |

### Hypotheses we added

* **The semantics category is `Type` for the per-query bridge.** L-T allow any copy-discard
  category `C`. The interpretation needs the values of each type as a set, so the files
  `Consistency.lean`, `Approximate.lean` and `Composition.lean` take `C = Type`, the
  deterministic semantics of L-T's Section 5. The shape-level bridge takes `C = Cat`.
* **Codiscrete data categories.** The interpretation of a family of obligations uses
  codiscrete input and observation categories, as Wanderings does for its production model,
  and a discrete index category. With discrete data categories the gap would exist only for
  consistent obligations (`nonempty_discreteGap_iff`).
* **The index category is the set of low-level inputs.** L-T have no index category. We take
  one case per obligation and low-level input. The target evaluates at the input, the proxy at
  its image under `τ`.
* **Metrics separate points** for "zero defect means exact" (`defect_eq_zero_iff`). The
  hypothesis is needed (`BlindExample`).
* **Outputs of different cases are infinitely far apart** in the glued metric
  `LawvereMetric.sigma`. Every gap compares outputs of the same case, so this choice does not
  affect any defect.
* **Epic transports** for `PerfectTransport.toDownward` and `PerfectTransport.toComponent`.
  L-T's Definition 14 asks for it; Wanderings does not (`NonEpicExample`).
* **A Lipschitz constant for the second abstraction map** in `defect_comp_le`. Without it the
  first defect can be stretched without bound.

### Differences between the frameworks

1. **Gaps against equations.** L-T work in a 1-category: two processes are equal or not.
   Wanderings work in `Cat`, where a gap is a natural transformation with a size. Through the
   discrete encoding every gap is a proof of Eq. (15) (`nonempty_discreteGap_iff`). Through the
   codiscrete encoding every gap exists, and its size is a consistency defect. An approximate
   abstraction (defect `ε > 0`) has no counterpart in L-T.
2. **Surjective transports.** L-T require every `τ_X` to be epic (Definition 14). Wanderings
   ask nothing of the transports. `NonEpicExample` gives a strict interpretation whose input
   transport sends one input to `true` inside the Booleans. It is not epic in `Cat`, so it is no
   L-T type alignment (`NonEpicExample.pickTrue_not_epi`, `NonEpicExample.not_all_epi`).
3. **The shared index category.** Wanderings fix the index category `ℐ`: every interpretation
   is the identity at the apex (Equation 5.12). L-T allow any epic `τ` on every type.
   `MovingApexExample.downward` is an L-T downward abstraction between two explanation models
   whose component at the apex negates the cases. No transformation of Equation 5.12 has these
   components (`MovingApexExample.no_generatorTransformation`).
4. **The shape is fixed.** L-T's component-level abstraction carries a functor `π^S` between
   structure categories, which may send one high-level box to a composite low-level diagram.
   A Wanderings interpretation compares two diagrams of the same shape. So interpretations
   match the component-level abstractions whose structure functor is the identity of the shape
   (`PerfectTransport.toComponent`), and only those whose gaps are identities.
5. **Oplax.** Footnote 32 makes interpretations oplax transformations. L-T have no lax or
   oplax abstraction: their semantics category has no 2-cells. Upward abstractions are not a
   lax version of downward ones. They are strict on their own cases (`upward_isStrict`), and
   L-T's Proposition 78 writes them as spans of strict downward abstractions. When the proxy's
   categories are thin, as in both encodings, the oplax 2-cells are forced and an interpretation
   is strict exactly when its squares commute (`Interpretation.isStrict_iff_perfectTransport`).

### Import depth

The longest chain of local imports from `LeanInterp.Bridges.CompositionalWanderings` has 9
modules: `Bridges.CompositionalWanderings`, `.Composition`, `.Approximate`,
`CompositionalAbstraction.Examples.Toy`, `CompositionalAbstraction.Abstraction`,
`.Abstraction.Sharp`, `.Abstraction.Basic`, `.Model`, `.Semantics`. From the top-level
`LeanInterp` through these files it has 11. The longest chain in the repository (18, through
`LeanInterp.CompositionalAbstraction`) does not pass through this bridge.

## Wanderings and Zhu et al. (constructive abstraction)

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A micro model read by a macro model: cases are noise values, states `(s(n), n)` and `(s̄(n̄), n̄)`, alignment `(x, n) ↦ (p x, q(x, n))`; an implementation `i` of `ī` is a study arm | `zhuAlign`, `microRuns`, `macroRuns`, `zhuInterpretation`, `zhuArm`, `fullMetric`, `macroMetric`, `zhuArm_residual` | `WanderingsZhu.lean` | defined; residual proved (`rfl`) |
| Zero defect (full metric) iff Def. 5 criterion 2 consistency and Def. 3 noise preservation at every noise; macro metric gives consistency alone; for an implementation the two agree | `zhuArm_residual_eq_zero_iff`, `zhuArm_macroResidual_eq_zero_iff`, `zhuArm_residual_eq_zero_iff_of_implementation`, `zhuArm_macroResidual_eq_zero_of_residual_eq_zero` | `WanderingsZhu.lean` | proved |
| Theorem 4 closes the gap: Eq. 4, an implementation and macro uniqueness give zero defect | `zhuArm_residual_eq_zero_of_factorization` | `WanderingsZhu.lean` | proved (macro uniqueness is the hypothesis Zhu's Theorem 4 needs, see `ConstructiveAbstraction.MacroUniquenessCounterexample.theorem4_needs_macro_uniqueness`); hypotheses shown to hold in `Retail.canonicalNoise_closes` |
| Def. 5 criterion 2 iff the study of all implementations is `0`-interventionally faithful (max statistic); so a well-defined macro model is `0`-faithful | `Implementations`, `implementationStudy`, `consistent_iff_faithful`, `faithful_of_isWellDefinedMacroModel` | `WanderingsZhu.lean` | proved; instance `Retail.raiseSales_faithful` |
| An ill-defined macro intervention with an implementation has, for every macro model, an implementation arm with nonzero defect (macro metric) | `exists_residual_ne_zero_of_ill_defined` | `WanderingsZhu.lean` | proved; instance `Retail.trivialNoise_gap` |
| Retail example: the trivial macro noise leaves a gap no macro model closes; the canonical noise of Eq. 3 closes it for every implementation, including half-and-half | `Retail.trivialNoise_gap`, `Retail.canonicalNoise_closes`, `Retail.halfHalf_closes` | `WanderingsZhu.lean` | proved |
| A network read by a readout model `Y ≈ m(G h)` (§7): hidden states as cases, probe as state alignment, identity observation transport; an edit paired with `ī` is an arm; effect map reads the output | `hiddenRuns`, `readoutRuns`, `readoutInterpretation`, `readoutArm`, `outputEffect`, `casesIn` | `WanderingsZhuAuditEdit.lean` | defined |
| An exact audit is `0`-observational faithfulness (Eq. 6.8): zero observational residual on a set of cases iff the readout residual `q` vanishes there (discrete metric) | `observationalResidual_eq_zero_iff`, `isObservationallyFaithful_zero_iff` | `WanderingsZhuAuditEdit.lean` | proved |
| A residual-preserving edit is `0`-counterfactual faithfulness (Eq. 6.36, max statistic, one-arm study): on the macro target, `r_cf = ‖q(e h) - q(h)‖`, so residual preservation iff `r_cf = 0`; Def. 3 for the readout model iff zero defect and zero `r_cf` everywhere | `effectResidual_eq_sub`, `effectResidual_eq`, `preservesResidual_iff`, `isCounterfactuallyFaithful_zero_iff`, `defectResidual_eq_zero_iff`, `macroTarget_and_preserves_iff` | `WanderingsZhuAuditEdit.lean` | proved (`Y` a normed group, discrete metric on probe values) |
| The illusion: the auditing readout has zero observational residual on natural states but `r_cf = 1/2` for the edit along `v`; the editing readout has `r_cf = 0` but nonzero observational residual. In this example neither faithfulness implies the other | `Illusion.audit_observational_not_counterfactual`, `Illusion.edit_counterfactual_not_observational`, `Illusion.faithfulness_independent`, `Illusion.defects_zero` | `WanderingsZhuAuditEdit.lean` | counterexample, both directions |

## Wanderings and D'Acunto et al. (networks of causal abstractions)

`Wanderings` is Rios-Sialer, *Category-Theoretic Wanderings into Interpretability*, Section 6.
`Networks` is D'Acunto, Di Lorenzo and Barbarossa, *Networks of Causal Abstractions*
(arXiv:2509.25236). Both use the graph Laplacians of `LeanInterp/Common/GraphLaplacian.lean`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| The dart sheaf of a simple graph `H`: D'Acunto's constant sheaf with stalk `ℝ` on the darts of `H`; its weighted graph is `2 · A` | `dartSheaf`, `dartSheaf_edgeCount`, `dartSheaf_weight` | `WanderingsNetworks.lean` | proved |
| D'Acunto's normalized sheaf Laplacian `L̃ = D^{-1/2} L D^{-1/2}` (Eq. 37) of the dart sheaf acts as `𝓛 - J`, Wanderings' normalized Laplacian minus the isolated-vertex indicator; equal characteristic polynomials | `dartSheaf_normalizedLaplacian_apply`, `charpoly_dartSheaf_normalizedLaplacian`, `charpoly_eq_of_apply` | `WanderingsNetworks.lean` | proved |
| Without isolated vertices, Wanderings' spectrum is the spectrum of D'Acunto's `L̃`, and Wanderings' spectral distance is the `d_1` distance between the spectra of D'Acunto's `L̃` | `laplacianSpectrum_eq_roots_dartSheaf`, `graphSpectralDistance_eq_dartSheaf` | `WanderingsNetworks.lean` | proved, assuming every vertex has a neighbour |
| The hypothesis holds on the edge between two vertices; shared spectrum `{0, 2}` | `laplacianSpectrum_top_eq_roots_dartSheaf` | `WanderingsNetworks.lean` | sanity check |
| With isolated vertices the normalizations differ: two isolated vertices have Wanderings spectrum `{1, 1}` and D'Acunto spectrum `{0, 0}` | `spectra_differ_on_isolated_vertices` | `WanderingsNetworks.lean` | counterexample |

## Causal models: Geiger et al., Zhu et al. (ZGJ) and D'Acunto et al.

`Geiger` is Geiger et al., *Causal Abstraction*. `ZGJ` is Zhu, Garrido Mejia and Janzing,
*Constructive abstraction* (`ConstructiveAbstraction`). `CLCA` is D'Acunto, Di Lorenzo and
Barbarossa, *Abstraction networks* (`AbstractionNetworks`). The shared linear SCM
`x = A x + n` is `LeanInterp.LinearSCM` in `LeanInterp/Common/LinearSCM.lean`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A linear SCM with a frozen noise is a Geiger causal model; its solutions are the linear solutions | `toCausalModel`, `mem_solutions_toCausalModel`, `solve_toCausalModel` | `CausalModelsLinear.lean` | proved |
| The Geiger models with affine mechanisms are exactly the frozen linear SCMs, and freezing is injective | `HasAffineMechanisms`, `hasAffineMechanisms_iff`, `toCausalModel_injective` | `CausalModelsLinear.lean` | proved |
| Linear hard and soft interventions are Geiger hard and soft interventions | `toCausalModel_hard`, `toCausalModel_soft` | `CausalModelsLinear.lean` | proved; sanity check `LinearSanity.chain_sanity` |
| A matrix with support in a well-founded relation gives a recursive Geiger model | `isRecursiveFor_ofMatrix` | `CausalModelsLinear.lean` | proved |
| A CLCA with a Stiefel embedding is a Geiger alignment with `τ^π = Vᵀ` | `AbstractionNetworks.CLCA.toAlignment`, `toAlignment_tau` | `CausalModelsCLCA.lean` | defined; proved |
| With high-level noise `Vᵀ n`, CLCA is a Geiger constructive abstraction at every `n` iff `Vᵀ A = Ā Vᵀ` | `CLCA.isConstructiveAbstraction_iff_structurallyCommutes` | `CausalModelsCLCA.lean` | proved, for recursive models; the direction from Geiger needs no recursion (`structurallyCommutes_of_isConstructiveAbstraction`) |
| The same per configuration of a linear MCM, and the mixing functions then commute with `Vᵀ` | `MixtureCausalModel.IsLinearWith`, `isConstructiveAbstraction_iff_mechanismCLCA`, `abstract_mixingFunction` | `CausalModelsCLCA.lean` | proved |
| The reversed chain meets the observational CLCA but is no Geiger constructive abstraction for any pair of noises | `Bridges.CausalModels.ReversedChain.not_isConstructiveAbstraction` | `CausalModelsCLCA.lean` | counterexample |
| Non-degenerate instances: a three-to-two CLCA with a cross-cell edge, and two linear MCMs whose configurations differ | `CLCASanity.clca_isConstructiveAbstraction`, `CLCASanity.mcm_sanity` | `CausalModelsCLCASanity.lean` | sanity check |
| A ZGJ model is a noise-indexed family of Geiger models; ZGJ interventions are a monoid map into Geiger interventionals; ZGJ do is Geiger `hard` | `scmEquivFamily`, `scmEquivFamily_intervene`, `postComposeHom`, `postCompose_doIntervention` | `CausalModelsZhu.lean` | proved |
| ZGJ's linear SCM frozen at `n` is the shared linear model; shift and do interventions match | `atNoise_linearSCM`, `atNoise_linearSCM_shift`, `atNoise_linearSCM_overwrite` | `CausalModelsZhu.lean` | proved |
| Under `Vᵀ A = Ā Vᵀ`, a ZGJ implementation is a uniquely solvable intervention that hits the target; every aligned Geiger intervention on whole cells implements its `ω^π` image | `CLCA.isImplementation_iff`, `CLCA.isImplementation_overwrite` | `CausalModelsZhu.lean` | proved; sanity check `ZhuSanity.isImplementation_fixLast` |
| Where the three linear notions coincide: Geiger constructive abstraction, ZGJ macro noise `Vᵀ n`, CLCA on Gaussian mixture laws | `linear_notions_coincide` | `CausalModelsZhu.lean` | proved; sanity check `ZhuSanity.linear_notions_coincide_sanity` |
| Where they differ: on the reversed chain the CLCA holds on laws and ZGJ's Equation (4) holds with a state-dependent macro noise, but Geiger fails and `Vᵀ A ≠ Ā Vᵀ` | `reversedChain_notions_differ` | `CausalModelsZhu.lean` | counterexample |

## Bradley-Vigneaux language models, Lorenz-Tull models and Zhu et al.

`BV` is Bradley and Vigneaux, *The magnitude of categories of texts*. `LT` is Lorenz and Tull,
*Causal and Compositional Abstraction*. `Zhu` is Zhu, Geiger and Jha. All names are in
`Bridges.ProbabilisticModels`, file `ProbabilisticModels.lean`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| The chain of token positions is an LT signature; a stationary chain model in `DStoch` sends `n` steps to the channel iterated `n` times | `chainSignature`, `chainModel`, `chainModel_functor_map_chainPath` | `ProbabilisticModels.lean` | defined; proved |
| A BV language model is an LT compositional model in `DStoch`, every step its step kernel | `lmCompositionalModel` | `ProbabilisticModels.lean` | defined |
| Each step is the causal mechanism "copy the prefix, draw the next symbol, append" | `lmChainModel_sem_eq_mechanism` | `ProbabilisticModels.lean` | proved |
| The diagram of `N` steps is BV Proposition 2.9's output distribution | `lmCompositionalModel_generate` | `ProbabilisticModels.lean` | proved |
| A language model with real randomness is not a function, so it is no morphism of the deterministic semantics `Type` | `uniform_stepKernel_root_support`, `uniform_stepKernel_not_ofFun` | `ProbabilisticModels.lean` | counterexample (uniform model on `Bool`, cutoff `2`) |
| When `x` is a prefix of `y`, "the probability of `y` given `x`" is the answer of the abstract query "continue for `y.length - x.length` steps"; continuing to the cutoff gives Proposition 2.9 | `lmQueryModel`, `lmQueryModel_sem_steps`, `lmQueryModel_answer`, `lmQueryModel_generate` | `ProbabilisticModels.lean` | proved |
| A surjective coarsening of texts is a downward abstraction (LT Def. 15) exactly when the step kernel is lumpable along it | `coarseningAbstraction`, `exists_coarseningAbstraction_iff` | `ProbabilisticModels.lean` | proved |
| Coarsening by length and end flag is lumpable for a model whose next-symbol law ignores the prompt; the coarsening merges distinct texts | `lengthClass_isLumpable`, `uniform_lengthClass_abstraction` | `ProbabilisticModels.lean` | proved; sanity check |
| Coarsening the uniform model by the end flag alone is not lumpable, so no abstraction exists | `uniform_finished_not_isLumpable` | `ProbabilisticModels.lean` | counterexample |
| Plugging a state into the chosen input of an LT query is their `Do(S = s)` for a sharp state, and averages the answer over the state in general | `plugState`, `plugState_sharp`, `plugState_apply` | `ProbabilisticModels.lean` | defined; proved |
| Zhu's micro model with query `Do(X)` is an LT parametrized query model; plugging the state of `do(X ~ rho)` gives the outcome distribution `sigma >> Y`, and with the aggregation as readout the point mass at `x̄` | `zhuDoModel`, `solution_doIntervention`, `plugState_zhuDoModel`, `plugState_zhuDoModel_aggregate` | `ProbabilisticModels.lean` | proved; the model `zhuDoModel` does not depend on the SCM or noise, because `do(X := x)` fixes the whole micro state |
| Non-degenerate instance: Zhu's three-state example | `plugState_zhuDoModel_sixthThirdHalf` | `ProbabilisticModels.lean` | sanity check |
| Zhu's stochastic intervention is not an LT concrete Do-query: its state is not sharp | `zhu_state_not_sharp` | `ProbabilisticModels.lean` | counterexample |

## Transformer language models (`LeanInterp.ResidualLM`)

`ResidualLM` (in `Common/LanguageModel.lean`) is a transformer with a residual stream: an
embedding, `depth` layers that each read the stream prefix and write a vector at the current
position, and a linear unembedding followed by a softmax. `Geiger` is Geiger et al., *Causal
abstraction*. `BV` is Bradley and Vigneaux. Names are in `Bridges.LLMTextMagnitude`,
`Bridges.LLMGeiger`, `Bridges.LLMWanderings`, `Bridges.LLMZhu` and `Bridges.LLMLorenzTull`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| The stream at position `i` reads only positions up to `i` (causal masking); logits are the unembedding of the embedding plus the writes of each layer | `ResidualLM.stage_congr`, `ResidualLM.logits_eq_sum_writes` | `Common/LanguageModel.lean` | proved |
| A transformer is a BV language model, with next-symbol law the softmax of the logits | `toLanguageModel`, `toLanguageModel_next` | `LLMTextMagnitude.lean` | proved |
| The map forgets the internals: equal logits give equal BV models | `toLanguageModel_eq_of_logits_eq` | `LLMTextMagnitude.lean` | proved |
| BV's one-step probability and text distance are read off the logits (a surprisal) | `prob_extend_eq_softmax`, `dist_extend_eq`, `nextProb_eq_nextProb_iff` | `LLMTextMagnitude.lean` | proved |
| Two BV models that agree on the prompts between `x` and `y` give the same `π(y given x)` and `d(x, y)` | `prob_congr`, `dist_congr` | `LLMTextMagnitude.lean` | proved |
| Non-degenerate instance: a one-layer model over a one-token alphabet | `exampleModel_logits_token`, `exampleModel_token_more_likely` | `LLMTextMagnitude.lean` | sanity check |
| The internals are a Geiger causal model: variables are token inputs, stream vectors per layer and position, and the logits; mechanisms are the layers; acyclic with a unique solution under the prompt intervention, which is the transformer's run | `Var`, `causalModel`, `isRecursive_causalModel`, `solve_intervene_prompt`, `solve_logits` | `LLMGeigerModel.lean` | proved |
| Activation patching of a whole layer from a source prompt gives the source's logits, so the stream at any layer is a bottleneck | `patch_layer_logits`, `patch_layer_nextProb` | `LLMGeigerMethods.lean` | proved |
| Steering the last stream vector by `v` adds `unembed v` to the logits and multiplies the odds of `c` over `c'` by `exp (u c - u c')` | `steer_last_logits`, `steer_last_odds` | `LLMGeigerMethods.lean` | proved (token variables are not steerable: their `Add` is `fun a _ => a`) |
| If the abstraction onto an algorithm is exact at a prompt, the logits are the algorithm's decoded output | `logits_eq_decode_of_exactAt` | `LLMGeigerAbstraction.lean` | proved |
| Two transformers with exact abstractions onto the same algorithm and input have the same next-symbol law there; if exact at every prompt between `x` and `y`, the same text distance `d(x, y)` | `nextProb_eq_of_exactAt`, `dist_eq_of_exactAt` | `LLMGeigerAbstraction.lean` | proved; local to the prompts where the abstraction is exact |
| Non-degenerate instance: a transformer is an exact abstraction of itself under the identity alignment | `exactAt_self` | `LLMGeigerAbstraction.lean` | sanity check |
| The transformer is a Wanderings mechanism: its observations are next-token distributions, and the explanation target is the BV one | `LLMWanderings.mechanism`, `targetExplanation` | `LLMWanderings.lean` | proved (reuses `TextMagnitudeWanderings`) |
| Top-1 (Eq. 7.4) is the argmax of the logits; with a unique maximum it cannot see a doubling of the logits, which changes the BV text distance | `isArgmax_logit`, `top1_eq_of_unique_max`, `top1_scaled`, `scaled_text_distance_ne`, `exampleModel_scaled_distance_ne` | `LLMWanderings.lean` | proved; counterexample |
| The logit is the sum of the layer writes' contributions; with a feature factorization (assumed) it is a sum of attribution edges (Eq. 7.13), and pruning changes it by the pruned edges | `logit_eq_sum_contribution`, `logit_eq_sum_attributionEdge`, `logit_pruning_error` | `LLMWanderings.lean` | proved given `hfactor`; the factorization is a modelling choice, and `exists_factorization` shows it is satisfiable, not that features exist |
| Direct ablation of a layer (Fig. 10): the defect residual is the largest total-variation shift of a next-token distribution | `directAblation_defect` | `LLMWanderingsAblation.lean` | proved |
| Direct and causal ablation agree for the last layer and differ for an earlier one | `logits_ablatedModel_last`, `directAblation_ne_causalAblation` | `LLMWanderingsAblation.lean` | proved; counterexample |
| A concept edit on the hidden state is ill-defined: two implementations of the same concept value give different logits; every macro model has a nonzero defect | `concept_edit_ill_defined`, `concept_edit_gap` | `LLMZhu.lean` | proved; the SCM treats the hidden vector as state and the prompt as noise (modelling choice) |
| With a complement variable the edit is well-defined, every implementation shifts the logits by `delta` times a fixed vector, and the macro model has zero defect | `concept_edit_wellDefined`, `logits_of_implementation`, `concept_edit_closes` | `LLMZhu.lean` | proved |
| Non-degenerate instance: a two-dimensional hidden state with a one-dimensional probe | `planeModel_ill_defined`, `planeModel_wellDefined` | `LLMZhu.lean` | sanity check |
| The embedding, layers and readout are a LT model in `DStoch`; the forward pass equals the next-token channel of the BV model | `internalModel`, `forward_eq_nextKernel`, `sem_next_eq` | `LLMLorenzTull.lean` | proved |
| That model is a downward (Def. 15) and an upward (Def. 16) abstraction onto the token-level model, with `tau` the identity | `downwardAbstraction`, `upwardAbstraction` | `LLMLorenzTull.lean` | proved; the only query is `next`, so it says nothing about the stream, and patching or steering are not queries of the token model |

### Analogies, not theorems

* Eq. 7.13 and circuit tracing: the feature factorization is assumed, not derived from the transformer.
* The Lorenz-Tull abstraction is lossy by design: it forgets every internal intervention. No claim is made that interventions on the stream have token-level images.
* The Geiger exactness result is local to prompts where an alignment is exact; no global abstraction is claimed.

## Bradley and Vigneaux (text magnitude) and reinforcement learning

`BV` is Bradley and Vigneaux, *The magnitude of categories of texts enriched by language models*.
The MDP and the Gibbs principle are `Common.MDP`, `Common.MDPEpisodic` and `RLForLLM.Gibbs`.
In the text MDP the states are texts, the actions are next symbols (`Option A`), a terminal text
absorbs, and a reward `R` is paid once, on the step that lands on a terminal text. Values are
undiscounted (`Common.MDPEpisodic`); the MDP's `discount` field is `0` and unused.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A BV language model is a stationary policy `π(c given x) = p(c given x)` in the text MDP | `textMDP`, `LanguageModel.policy` | `LLMPolicy.lean` | defined |
| One step of the MDP chain is BV's step kernel `p.stepKernel` | `stateKernel_apply` | `LLMPolicyTrajectory.lean` | proved |
| After `t` steps the chain is at `y` with probability `π(y given x)` if `y` is reachable in `t` steps | `stateKernel_pow_apply` | `LLMPolicyTrajectory.lean` | proved |
| The trajectory distribution after `N` steps is BV's Proposition 2.9 distribution on `T(x)`, and sums to `1` | `stateKernel_pow_cutoff`, `sum_stateKernel_pow_cutoff` | `LLMPolicyTrajectory.lean` | proved |
| Non-degenerate instance: the uniform model, `π(⊥ true † given ⊥) = 1/9` | `trajectory_sanity` | `LLMPolicyTrajectory.lean` | sanity check |
| The text chain is absorbed after `N` steps (`K ^ N r = 0`), so the undiscounted value exists | `stateKernel_pow_absorbed` | `LLMPolicy.lean` | proved |
| BV's Equation 6 (`π(y given x) π(z given y) = π(z given x)`), with a split of `T(x)` by first symbol, gives the Bellman equation of the expected output reward: `E_x[R] = ∑_c p(c given x) E_{xc}[R]` | `outputExpectation_eq_sum_next` | `LLMPolicy.lean` | proved |
| The MDP value of a non-terminal prompt is the expected reward of the output, `∑_{y in T(x)} π(y given x) R(y)` | `episodeValue_eq_outputExpectation` | `LLMPolicy.lean` | proved |
| The action value of `c` in `x` is the expected reward of the child `xc` | `episodeQValue_eq_outputExpectation_child` | `LLMPolicy.lean` | proved |
| The value of the reward `1[text = y]` (`y` terminal) is BV's `π(y given x)` | `episodeValue_indicator` | `LLMPolicy.lean` | proved for non-terminal `x`; a terminal `x` has value `0`, not `π(y given x)` |
| Non-degenerate instance: uniform model, value `1/9` | `llmPolicy_sanity` | `LLMPolicy.lean` | sanity check |
| BV's output distribution is a probability vector on `T(x)` (Proposition 2.9 on the finite set `T(x)`) | `isProbabilityVector_outputDist` | `LLMPolicyRLHF.lean` | proved |
| The KL-regularized RLHF objective of a model is the Gibbs objective of its output distribution | `rlhfObjective_eq` | `LLMPolicyRLHF.lean` | proved |
| No model beats `β ln Z`; a model reaches it exactly when its output distribution is the Gibbs distribution | `rlhfObjective_le`, `rlhfObjective_eq_max_iff` | `LLMPolicyRLHF.lean` | proved, for a reference model with all next-symbol probabilities positive |
| Non-degenerate instance: the uniform reference is strictly suboptimal for a nonconstant reward | `rlhf_sanity` | `LLMPolicyRLHF.lean` | sanity check |

Open: that some language model attains the Gibbs distribution (autoregressive realizability) is
not proved here.

## External libraries (AI4SLT, rl-theory-in-lean, TorchLean)

Ports live in `LeanInterp/External/`, each with the original library, license and changes in its
module docstring. `external/README.md` states the porting rule. The pinned sources are in
`external/` and are never built.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A `[0,1]`-valued score of one sample, centered, is sub-Gaussian with proxy `1/4` (Hoeffding's lemma in AI4SLT's `IsSubGaussian`) | `centered_score_isSubGaussian` | `ExternalSLT.lean` | proved |
| Sample mean of a `[0,1]` score over `n` independent draws from `P` exceeds `E_P[f]` by `ε` with probability at most `exp(-2 n ε²)`, and the lower tail likewise | `sampleMean_deviation_le`, `sampleMean_deviation_le_neg` | `ExternalSLT.lean` | proved |
| Two-sided bound `2 exp(-2 n ε²)` | `abs_sampleMean_deviation_le` | `ExternalSLT.lean` | proved |
| The sample estimate of Geiger's interchange intervention accuracy (Def. 48) is within `ε` of it except with probability `2 exp(-2 n ε²)` | `iia_sampleMean_deviation_le` | `ExternalSLT.lean` | proved |
| Independent samples with law `P` exist for every `P`; on a fair coin and `n = 100`, `ε = 0.2` the bound is below `0.001` | `exists_iid_samples`, `coin_example` | `ExternalSLT.lean` | sanity check |
| Robbins-Siegmund: nonnegative adapted errors with drift `(1 - α n) f n + C (α n)²` under Robbins-Monro steps converge to `0` almost surely | `RobbinsMonro`, `converges_of_robbinsMonro` (from `External.RLTheory.ae_tendsto_zero_of_almost_supermartingale`) | `ExternalRLTheory.lean` | proved |
| Harmonic steps `1/(n+1)` are Robbins-Monro; the recursion `f n = 1/(n+1)` with `C = 2` meets every hypothesis | `harmonic_robbinsMonro`, `example_converges` | `ExternalRLTheory.lean` | sanity check |
| TorchLean's `actionValue` at our `V^π` is our `Q^π` | `actionValue_value_eq_qValue` | `ExternalTorchLean.lean` | proved |
| Our `V^p` of a deterministic policy is a fixed point of TorchLean's `bellmanPolicy`, and the only one | `bellmanPolicy_value`, `eq_value_of_bellmanPolicy` | `ExternalTorchLean.lean` | proved |
| One step of any policy against `Q^π` is at most TorchLean's `bellmanMax` at `V^π` | `sum_policy_qValue_le_bellmanMax` | `ExternalTorchLean.lean` | proved |
| TorchLean terminal pairs ignore next values; finite MDPs shift by `γ c`; so they differ whenever `γ > 0` | `terminal_actionValue_shift`, `finite_actionValue_shift`, `terminal_not_finite` | `ExternalTorchLean.lean` | counterexample |
| The fixed-point equivalence on the two-state `chainMDP` | `example_bellmanPolicy` | `ExternalTorchLean.lean` | sanity check |

Not bridged: TorchLean's tensor semantics, measure-valued transitions and GAE; SLT's Dudley and
Rademacher results; Optlib. Hoeffding's inequality itself is Mathlib's; from AI4SLT we use only the
`IsSubGaussian` interface.

## Reward hacking

| Claim | Lean name | File | Status |
|---|---|---|---|
| The shared MDP's occupancy, flattened and rescaled by `1 - γ`, is a probability vector on state-action pairs | `normOcc`, `normOcc_isProbabilityVector` | `RewardHackingOccupancy.lean` | proved |
| The mean of a reward under it is `(1 - γ)` times the expected return | `mean_normOcc` | `RewardHackingOccupancy.lean` | proved |
| Laidlaw et al.'s Theorem 5.1 for two stationary policies of a finite MDP | `theorem5_1_mdp` | `RewardHackingOccupancy.lean` | proved |
| Laidlaw's chi-squared regularizer versus the KL regularizer of `RLForLLM/Gibbs.lean` | none | none | analogy only: both penalize distance from a reference, and no inequality between them is proved here |
| A Wanderings faithfulness gap versus Skalse hackability | none | none | analogy only: no common definition, so no statement is made |

## Compositional reinforcement learning (Bakirtzis, Savvas and Topcu), values and reward hacking

The paper's MDPs have actions that vary with the state and no discount. `FiniteMDP` embeds with
actions `S × A` (`FiniteMDP.toCMDP`). A morphism of finite MDPs with equal discount is a map of
states and, at each state, a map of actions (`FiniteMDP.Morphism`).

| Claim | Lean name | File | Status |
|---|---|---|---|
| `optimalValue` of `ValueIterationOptics` is an optimal value in the paper's sense | `optimalValue_isOptimalValue` | `CompositionalRLValues.lean` | proved |
| A morphism bounds optimal values: `optimalValue M₁ ≤ optimalValue M₂ ∘ f` | `FiniteMDP.Morphism.optimalValue_le` | `CompositionalRLValues.lean` | proved |
| Equality when each `h s` is onto | `FiniteMDP.Morphism.optimalValue_eq` | `CompositionalRLValues.lean` | proved |
| Related stationary policies have equal `FiniteMDP.value` | `FiniteMDP.Morphism.value_eq` | `CompositionalRLValues.lean` | proved |
| Unhackability moves along a policy relation that preserves returns | `RewardHacking.unhackable_of_related`, `unhackable_of_related_onto` | `CompositionalRLRewardHacking.lean` | proved |
| The same for a pair of rewards on finite MDPs along a morphism | `FiniteMDP.Morphism.unhackable_pullback` | `CompositionalRLRewardHacking.lean` | proved, assuming every policy of `M₁` has a related policy of `M₂` |
| That related policies exist for a given morphism | none | none | not stated: holds when the state map is injective, not proved |
| Functorial dynamical systems (Wang) and the category of MDPs | none | none | analogy only: no precise statement found |

## Homogenization and Bradley-Vigneaux (text magnitude)

`Homogenization` is Rios-Sialer, *The Homogenization Problem in LLMs*. `TextMagnitude` is
Bradley and Vigneaux. Here `B` is a behavior characterization on texts, and `T(x)` the
terminating states of `x`.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Default behavior at a text `x` is the default (Eq. 6) of `outputPMF x`, and equals `∑_{y ∈ T(x)} π(y \| x) B(y)` (Eq. B.2) | `textDefault`, `textDefault_eq_sum` | `HomogenizationGeneration.lean` | proved |
| **Tower property.** For non-terminal `x`, `⟨B⟩(x) = ∑_c p(c \| x) ⟨B⟩(xc)`: the default behavior is a martingale along decoding | `textDefault_tower` | `HomogenizationGeneration.lean` | proved; hypotheses met by `tower_sanity` (cutoff 3, uniform model) |
| At a terminal text `⟨B⟩(x) = B(x)` and the expected deviance is `0` | `textDefault_terminal`, `expectedDeviance_terminal` | `HomogenizationGeneration.lean` | proved (needs one axis) |
| Fig. B.14, Table B.4 defaults by the tower identity with exact rationals; Table B.3 `0.074`, `0.010` are roundings of `0.0735`, `0.0105` | `FigB14.dontBlock_eq`, `dont_eq`, `prompt_eq`, `trajectory_probabilities` | `HomogenizationGeneration.lean` | proved on the numbers; not an LM instance. The expected-deviance column of Table B.4 and the forking table B.5 (sample-estimated) are not checked in Lean |
| Hill number `D_q(p) = (∑ p^q)^(1/(1-q))` equals `(1 + (1-q) H_q)^(1/(1-q))` with `H_q` the Tsallis entropy | `hillNumber`, `hillNumber_eq_tsallis` | `HomogenizationMagnitude.lean` | proved |
| `exp H` is the `q → 1` limit of `D_q`; the paper's `effectiveAxes` is the order-one Hill number of the profile | `tendsto_hillNumber_one`, `tendsto_hillNumber_profile` | `HomogenizationMagnitude.lean` | proved |
| `1 ≤ D_q ≤ n` for `q > 1` and for `0 < q < 1`; `D_q(uniform) = n` | `one_le_hillNumber_of_one_lt`, `hillNumber_le_card_of_one_lt`, `one_le_hillNumber_of_lt_one`, `hillNumber_le_card_of_lt_one`, `hillNumber_uniform`, `hill_sanity` | `HomogenizationMagnitude.lean` | proved |
| `Mag(tM) = #T(⊥) + ∑_{x non-terminal} (1 - D_t(p_x)^(1-t))` for `t > 0`, `t ≠ 1` | `magnitudeFunction_eq_card_add_sum_hill` | `HomogenizationMagnitude.lean` | proved (Prop. 3.10 rewritten; no new content beyond the change of scale) |
| Leinster-Cobbold similarity-sensitive diversity and Leinster-Meckes (maximum diversity equals magnitude) versus Bradley-Vigneaux magnitude | none | none | analogy only, not proved |

## Homogenization, Appendices B.3.2, B.7 and B.9

`Homogenization` is Rios-Sialer, *The Homogenization Problem in LLMs* (LaTeX source at commit
`4cfcb8a`). `Hallucination` is Kalai et al., *Why Language Models Hallucinate*.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| The Is-It-Valid axis `1[r ∈ V_c]` on prompt-response pairs has default `1 - err` and expected deviance `2 err (1 - err)`, for a model with no mass outside `V ∪ E` | `iivCharacterization`, `defaultBehavior_iiv`, `expectedDeviance_iiv` | `HomogenizationHallucination.lean` | proved |
| Without the plausibility hypothesis the identity fails | `Implausible.iiv_needs_plausible` | `HomogenizationHallucination.lean` | counterexample |
| The IIV score is BehaviorDynamics' `membershipBehavior` of the valid pairs | `iivScore_eq_membershipBehavior` | `HomogenizationHallucination.lean` | proved |
| Kalai's uniform example: default `1/4`, `E[∂] = 3/8` | `example_defaultBehavior_iiv`, `example_expectedDeviance_iiv` | `HomogenizationHallucination.lean` | sanity check |
| Toy tree of Fig. B.14 as a `PrefixFiltration`; pulls match Table B.4; Table B.7 deviance budget exactly, entropy total `H(⟨B⟩(x_0))`; currents | `toyFiltration`, `toy_hypotheses`, `toy_deviance_budget_positions`, `toy_deviance_budget_total`, `toy_entropy_budget`, `toy_dominantAxes`, `toy_current_excludes_dontBlock` | `HomogenizationDynamics.lean` | proved |
| On two names the reweighting of Eq. A.8 shifts the log-odds by `-β s` (Eq. B.43); overshoot for `β > 2` | `logOdds_tilt_twoNames`, `reweightedShare_lt_half`, `hasDerivAt_logOddsShift` | `HomogenizationPopulationsXeno.lean` | proved |
| `d/dβ E_β[r] = Var_β[r]` for the tilt (Eq. B.45); zero `Var[∂]` freezes the reweighting | `hasDerivAt_tiltMean`, `tiltPMF_eq_self_of_devianceVariance_eq_zero` | `HomogenizationPopulationsXeno.lean` | proved |
| The first-order prediction of Table B.12 is no bound | `firstOrder_prediction_can_exceed` | `HomogenizationPopulationsXeno.lean` | counterexample |
| The escort distribution tends to the uniform distribution on the support as `r → 0⁺` | `tendsto_escortWeight_zero` | `HomogenizationPopulationsXeno.lean` | proved |
| Takeover, given a prefix where axis `j` has share `p`: it ever reaches share `λ` with probability `≤ p/λ`; weighted form for any `h ≥ 0` known at that time | `condExp_reaches_le`, `share_reaches_le`, `share_reaches_weighted` | `HomogenizationTakeover.lean` | proved, scores in `[0,1]`, `P ≥ 0` |
| `n` axes that partition a category (scores add up to `1`): `j` ever becomes dominant (ties kept) with probability `≤ n p`; two axes: dominance is share `≥ 1/2` and the bound is `2p`; at the prompt with the prompt's default | `dominant_takeover_le`, `two_axes_takeover_le`, `mem_dominantAxes_two_iff`, `everDominant_two_eq_reaches`, `dominant_takeover_le_prompt`, `two_axes_takeover_le_prompt` | `HomogenizationTakeover.lean` | proved, `P > 0` |
| Strict top axis: share `> 1/n` for `n ≥ 2` (fails for `n = 1`); probability `≤ n p`, and `< n p` when `p > 0` | `one_div_lt_of_strictTop`, `strictTop_takeover_le`, `strictTop_takeover_lt` | `HomogenizationTakeover.lean` | proved |
| Leaving the dominant axis: an axis of share `s` ever stops being dominant with probability `≤ 2(1 - s)`, so it stays dominant with probability `≥ 2s - 1` | `leaves_dominance_le`, `stays_dominant_ge` | `HomogenizationTakeover.lean` | proved, partition, `P > 0` |
| Inside a sink (B.7 `IsSink`) a non-dominant axis takes over with probability `0`, along the way and at the end | `sink_takeover_eq_zero`, `sink_final_takeover_eq_zero` | `HomogenizationTakeover.lean` | proved, given a token reading of the texts whose default agrees with the pull (resp. equals the score at the end) |
| `n p` is attained for every `n ≥ 2`, `0 < p < 1/n` (a tie of all axes); `2p` attained with one-hot scores on two coin flips at `p = 1/4` | `dominant_takeover_attained`, `two_axes_takeover_attained`, `twoFlips_two_axes_takeover` | `HomogenizationTakeoverExamples.lean` | sharp instance |
| Strict top, two axes, `0 < p < 1/2`: probability `p/s` for every `s ∈ (1/2, 1]`, so `2p` is the supremum and is never attained (`n > 2`: supremum not shown) | `two_axes_strictTop_family` | `HomogenizationTakeoverExamples.lean` | sharp instance |
| Leaving bound with positive leaving probability; a sink where the minority share is `1/6` (bound `1/3`) and the takeover probability is `0` | `leaves_dominance_sanity`, `sink_takeover_sanity` | `HomogenizationTakeoverExamples.lean` | sanity check |
| Takeover from a stopping time `τ ≤ N`: for `g ≥ 0` known at `τ`, `E[g · 1{j ever dominant in [τ, N]}] ≤ n E[g · share at τ]` (`2` for two axes); averaged, `≤ n E[share at τ]`, which optional stopping turns into `n p` with `p` the prompt's share (this last step needs `∑ P = 1` and one prompt) | `dominant_takeover_le_stopping`, `two_axes_takeover_le_stopping`, `dominant_takeover_le_stopping_avg`, `two_axes_takeover_le_stopping_avg`, `dominant_takeover_le_stopping_prompt` | `HomogenizationTakeoverStopping.lean` | proved, partition, `P > 0` |
| A low share at the stopping time: `P(share at τ ≤ a, j ever dominant in [τ, N]) ≤ n a P(share at τ ≤ a)` | `takeover_given_low_share_le` | `HomogenizationTakeoverStopping.lean` | proved, partition, `P > 0` |
| Two flips, one-hot axes, `τ` = first head (not constant): hypotheses hold, `E[share at τ] = 1/4`, and the two-axis bound `1/2` is attained | `twoFlips_takeover_stopping`, `twoFlips_share_firstHeads`, `twoFlips_everDominant_firstHeads`, `bothHeadsAxes_sum` | `HomogenizationTakeoverStopping.lean` | sharp instance |

## Homogenization and Wanderings, estimation

Both papers are by Rios-Sialer. The first bridge is about estimating the default behavior from
samples (Homogenization Eq. 9) with the sub-Gaussian bound of `Bridges/ExternalSLT.lean`. The
second is about Wanderings' mean and max statistics (Eq. 6.25).

| Claim | Lean name | File | Status |
|---|---|---|---|
| The Monte Carlo estimator (Eq. 9) is unbiased: the mean of the estimate of axis `i` is `defaultBehavior` (needs `N > 0`, draws of law `P`, no independence) | `integral_estimatedDefault` | `HomogenizationEstimator.lean` | proved |
| Per axis, the estimate misses by `ε` with probability at most `2 exp(-2 N ε²)` | `estimatedDefault_deviation_le` | `HomogenizationEstimator.lean` | proved (independent draws; reuses `abs_sampleMean_deviation_le`) |
| Over all `n` axes, some axis misses by `ε` with probability at most `2 n exp(-2 N ε²)` | `estimatedDefault_supDeviation_le` | `HomogenizationEstimator.lean` | proved (union bound) |
| `N ≥ log(2n/δ)/(2ε²)` draws give confidence `1 - δ` | `estimatedDefault_confidence` | `HomogenizationEstimator.lean` | proved |
| The rate: with probability `≥ 1 - δ` every axis is within `√(log(2n/δ)/(2N))`, so `O(1/√N)` with a `√(log n)` factor over axes; the paper gives no constant | `estimatedDefault_rate` | `HomogenizationEstimator.lean` | proved |
| Non-degenerate instance: independent fair-coin draws, `N = 100`, `ε = 0.2`, bound `2 exp(-8) < 0.001` | `evenSplit_estimator_example` | `HomogenizationEstimator.lean` | sanity check |
| The plug-in estimate of `E[∂]` (deviance from the sample mean) is biased: on a binary axis with two draws its mean is `μ(1-μ)`, half of the true `2μ(1-μ)`; at `μ = 1/2` it is `1/4` against `1/2`. The factor `1 - 1/N` for general `N` is not proved | `plugInDeviance_expectation`, `plugIn_biased`, `plugIn_fair_coin` | `Homogenization/PlugIn.lean` | proved for `N = 2`; general `N` open |
| Wanderings' mean statistic of residuals `≤ 1` is the default behavior of the one-axis characterization `B(arm) = r(arm)` under the uniform arm distribution | `meanStatistic_eq_defaultBehavior` | `HomogenizationWanderings.lean` | proved |
| Wanderings' max statistic is the `(q, r) = (∞, 1)` default behavior (maximum over the support) | `maxStatistic_eq_maxOverSupport`, `maxOverSupport` | `HomogenizationWanderings.lean` | proved |
| mean `≤` max, and mean `=` max exactly when the expected deviance of the residuals is `0` | `meanStatistic_le_maxStatistic`, `default_le_maxOverSupport`, `mean_eq_max_iff_expectedDeviance_eq_zero`, `maxOverSupport_eq_default_iff` | `HomogenizationWanderings.lean` | proved |
| `E[∂] ≤ 2 (max − mean)` | `expectedDeviance_le_two_mul_gap`, `expectedDeviance_le_two_mul_gap_statistics` | `HomogenizationWanderings.lean` | proved |
| Two arms with residuals `0`, `1`: mean `1/2`, max `1`, `E[∂] = 1/2` | `two_arm_example` | `HomogenizationWanderings.lean` | sanity check |
| Escort power mean (Eq. B.13): `(1,1)` is the default behavior, `(1,0)` the plain average over all responses, `(1,r)` tends to the score of the unique most probable response as `r → ∞`, `(q,1)` tends to the maximum over the support as `q → ∞` | `escortMean_one_one`, `escortMean_one_zero`, `tendsto_escortMean_one_atTop`, `tendsto_powerMean_atTop`, `escort_example` | `Homogenization/Escort.lean` | proved; the `r → ∞` limit with several modes, and `q → -∞` with `r = ∞`, are open |

## Homogenization and RL for language models (Gibbs tilt, RLHF)

`Homogenization` is Rios-Sialer, *The Homogenization Problem in LLMs*. `RLForLLM` supplies the
Gibbs policy `π*(y) ∝ π_ref(y) exp(r(y)/β)`. We reuse `RLForLLM.gibbsPolicy`, not a new definition.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| Appendix A.8 `P ∝ P₀ exp(β_r r_χ)` is `gibbsPolicy` at `β = 1/β_r` | `tilt`, `tilt_eq`, `tilt_isProbabilityVector`, `tilt_zero` | `HomogenizationTilt.lean` | theorem (definition and its identities) |
| A tilt keeps its support, so an axis no sampled response scores cannot move (root row of Table A.1) | `tilt_eq_zero_of_eq_zero`, `tilt_pos`, `sum_tilt_mul_eq_zero` | `HomogenizationTilt.lean` | proved |
| The mean reward under the tilt is nondecreasing in `t`, strictly when the reward is not constant on the support (pairwise symmetrization, no derivatives) | `tiltMean_mono`, `tiltMean_strictMono` | `HomogenizationTilt.lean` | proved |
| The stray reward `r_χ = ∂` of Eq. A.7, measured from the BASE default, has a nondecreasing mean under the tilt: the sense in which reweighting raises the stray reward of Appendix A | `strayReward_mean_mono`, `strayReward_mean_strictMono`, `strayReward_strict_sanity` | `HomogenizationTilt.lean` | proved; sanity instance on two responses |
| The expected deviance measured from the REORIENTED default (Eq. 15, the `E[∂]` column of Table A.1) can fall: binary axis, base share `1/10`, `e^{4t/5} = 729`: stray reward `9/50 → 73/82`, reoriented `E[∂]` `9/50 → 81/3362`. The paper reports the turn-over empirically; this says which quantity is monotone | `reoriented_deviance_not_mono` | `HomogenizationTilt.lean` | counterexample (meets every hypothesis of Eqs. A.7, A.8) |
| Eq. A.6 `π(w) ∝ exp(τ ρ_χ(w))` over a finite pool is the tilt of the uniform pool, and the unique maximizer of `E_π[ρ] − (1/τ) KL(π ‖ uniform)` | `tilt_uniform_eq_poolPolicy`, `poolPolicy_isUniqueMaximizer`, `poolPolicy_sanity` | `HomogenizationTilt.lean` | proved (reuses `klRegularizedObjective_eq_max_iff`) |
| As `β → 0+` the RLHF optimum tends to the reference conditioned on `argmax r` | `gibbsPolicy_shifted`, `tendsto_gibbsPolicy_argmax`, `argmaxCond` | `HomogenizationRLHF.lean` | proved (positive reference, finite responses) |
| The default behavior of the optimum tends to the argmax mean; `E[∂]` (from the moving default) tends to `∑ π_A(y) ∂(B(y) \| m)` | `tendsto_defaultBehavior_gibbs`, `tendsto_expectedDeviance_gibbs` | `HomogenizationRLHF.lean` | proved |
| **When RLHF homogenizes (Eqs. 15, 16):** the limit `E[∂]` is `0` exactly when `B` is constant on the reward's argmax set; then the default tends to that constant and `Var[∂] → 0` | `limit_expectedDeviance_eq_zero_iff`, `gibbs_homogenizes` | `HomogenizationRLHF.lean` | proved; three-response instance `toy_homogenizes` (uniform reference, reward `(1,1,0)`, scores `.9,.9,.1`) |
| For every `β` and positive reference, `E[∂] = 0` exactly when `B` is constant on all responses: no finite KL penalty fully homogenizes | `expectedDeviance_gibbs_eq_zero_iff` | `HomogenizationRLHFEntropy.lean` | proved |
| Eq. 14 in the limit: the profile entropy of the optimum's default tends to that of the argmax mean, which is `0` exactly when that mean has one nonzero axis | `tendsto_profileEntropy_gibbs`, `profileEntropy_eq_zero_iff` | `HomogenizationRLHFEntropy.lean` | proved |
| The entropy of the policy itself tends to that of the conditioned reference, `0` for a unique best response | `tendsto_shannonEntropy_gibbs`, `shannonEntropy_limit_unique_argmax` | `HomogenizationRLHFEntropy.lean` | proved |
| "Entropy falls as `β` falls" is false for a non-uniform reference: reference `(0.99, 0.01)`, reward `(0,1)`, `β₀ = 1/log 99` gives `(½,½)` with entropy `log 2`, `β₁ = 1/log 11 > β₀` gives `(0.9, 0.1)` with smaller entropy | `entropy_not_monotone_in_beta` | `HomogenizationRLHFEntropy.lean` | counterexample (the paper does not state this claim; it is a caution for readers who expect monotone mode collapse) |
| Monotone decrease of the optimum's entropy as `β` falls, for a uniform reference | not attempted | | open |
| Desired versus harmful homogenization (Section 8) is a proxy-versus-true objective distinction | none | | analogy (see the Reward hacking section; no precise link proved here) |

### The two definitions of xeno-reproduction (Eqs. A.6 and A.8)

The distribution level (Eq. A.6) draws an intervention `w ∝ exp(τ ρ_χ(w))`. The trajectory level
(Eq. A.8) reweights the base model, `P(y) exp(β r_χ(y))`, with the stray reward `r_χ` (Eq. A.7).
The disruption score `ρ_s(w) = ‖⟨B⟩(w) − ⟨B⟩(w₀)‖_θ` (Eq. A.2) uses the norm of Eq. 8, the
dimension-normalized `ℓ2` norm. It is not orientation-weighted: the subscript `θ` only marks a
difference of behavior vectors. The deviance (Eq. 11) uses the same norm.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| **One variational principle.** For any prior with full support on a finite set and `T > 0`, the tilt `prior · exp(T · score) / Z` is the unique maximizer of `E_q[score] − (1/T) KL(q ‖ prior)` | `xenoObjective`, `xenoObjective_tilt`, `tilt_isUniqueMaximizer` | `HomogenizationXenoConnection.lean` | proved (reuses `RLForLLM` Gibbs) |
| Eq. A.6 is the instance with the uniform prior, score `ρ_χ`, `T = τ`: the same statement as `poolPolicy_isUniqueMaximizer` | `poolPolicy_isUniqueMaximizer_of_tilt` | `HomogenizationXenoConnection.lean` | proved |
| Eq. A.8 is the instance with the base model as prior, score `r_χ`, `T = β`. Needs a base model with full support (not stated in the paper) | `trajectoryTilt_isUniqueMaximizer`, `trajectoryTilt_sanity` | `HomogenizationXenoConnection.lean`, `HomogenizationXenoExample.lean` | proved; sanity instance with four responses where the maximizer is not the base |
| On the point intervention at `y` (the model that always outputs `y`), `ρ_s` is the stray reward `r_χ(y)` and the mean-deviance part `E[∂]` of its divergence is `0` | `pointIntervention`, `disruptionScore`, `disruptionScore_pointIntervention`, `expectedDeviance_pointIntervention` | `HomogenizationXenoConnection.lean` | proved |
| **Embedding.** Draw a point intervention from the tilt of the base model by `ρ_s` at `β`, then a trajectory from it: the law is Eq. A.8. The trajectory level is the distribution level on point interventions with `λ_s = 1`, `λ_b = λ_d = λ_c = 0` and the base model as prior. The pool does not contain the base model `w₀` itself unless it is a point mass | `trajectory_eq_pointPool` | `HomogenizationXenoConnection.lean` | proved |
| **What changes: the prior.** Eq. A.8 equals the uniform pool policy with the same score exactly when the base model is uniform. In general the base prior is the extra score `(1/τ) log P(y \| x, w₀)` on a uniform pool | `tilt_eq_poolPolicy_iff`, `poolPolicy_add_log_prior`, `tilt_ne_poolPolicy_sanity`, `poolPolicy_add_log_prior_sanity` | `HomogenizationXenoConnection.lean`, `HomogenizationXenoExample.lean` | proved; sanity instances |
| **Score link.** For any reweighting `Q` of the base model, `ρ_s(Q) ≤ E_Q[r_χ]` (Jensen for the norm of Eq. 8). The constant is `1`. In particular for the trajectory-level reweighting at any `β` | `rms_sum_mul_le`, `defaultBehavior_sub_eq`, `disruptionScore_le_meanStray`, `disruption_tilt_le_meanStray` | `HomogenizationXenoConnection.lean` | proved |
| The score link is strict in a non-degenerate case: one axis, four responses, base `(1/5,1/5,1/5,2/5)`, scores `(0,1,3/4,3/8)`, `β = 8 log 2`: `ρ_s = 1/80 < 7/16 = E[r_χ]` | `four_disruption_lt_meanStray`, `four_disruption`, `four_meanStray` | `HomogenizationXenoExample.lean` | proved |
| `ρ_s` of the trajectory-level reweighting is not monotone in `β`: in the same example it is `0` at `β = 0`, `1/80` at `β = 8 log 2`, `9/8048` at `β = 8 log 10`. The responses of highest stray reward sit on both sides of the base default | `disruption_not_monotone_in_beta`, `disruption_not_monotone_not_antitone` | `HomogenizationXenoExample.lean` | counterexample (meets every hypothesis of Eqs. A.2, A.7, A.8) |
| **Divergence.** Under any `Q`, the deviance from the new default is at most stray reward plus `ρ_s`, so `E_Q[∂_Q] ≤ E_Q[r_χ] + ρ_s(Q) ≤ 2 E_Q[r_χ]` | `localDeviance_le_stray_add_disruption`, `expectedDeviance_le_two_meanStray` | `HomogenizationXenoConnection.lean` | proved |
| **Parallel-axis identity.** `E_Q[∂_Q²] = E_Q[r_χ²] − ρ_s(Q)²` (any number of axes; trivial with none). It writes the second moment `E_Q[∂_Q²]` in `ρ_d` (Eq. A.3) through the stray reward and the disruption; the variance also needs `E_Q[∂_Q]²`, which the previous row only bounds | `meanSq_reoriented_eq`, `meanSq_reoriented_sanity` | `HomogenizationXenoConnection.lean`, `HomogenizationXenoExample.lean` | proved; sanity instance where the inequality it implies is strict |
| **Binary closed forms.** One axis scoring `0` or `1`, base share `μ₀`. The reweighted model has share `s_β = μ₀ e^{β(1−2μ₀)} / (μ₀ e^{β(1−2μ₀)} + 1 − μ₀)`, expected deviance `2 s_β (1 − s_β)` and mean stray reward `μ₀ + (1 − 2μ₀) s_β` | `binaryShare`, `binaryDeviance`, `defaultBehavior_tilt_binary`, `expectedDeviance_tilt_binary`, `meanStray_tilt_binary` | `HomogenizationOvershoot.lean` | proved (no support hypothesis) |
| **Overshoot threshold.** For `μ₀ ∈ (0, 1/2)` and `β* = log((1−μ₀)/μ₀)/(1−2μ₀)`: `s_β` rises strictly; `s_β < 1/2` iff `β < β*`, `= 1/2` at `β*`, `> 1/2` iff `β > β*`; `E_β[∂]` rises strictly on `(−∞, β*]`, falls strictly on `[β*, ∞)`, equals the base `E[∂]` at `2β*` (share `1 − μ₀`), is below it for `β > 2β*`, and tends to `0` | `overshootThreshold`, `binary_overshoot`, `binaryShare_strictMono`, `binaryDeviance_strictMonoOn`, `binaryDeviance_strictAntiOn`, `binaryDeviance_two_threshold`, `binaryDeviance_lt_base_of_gt`, `tendsto_binaryDeviance_atTop` | `HomogenizationOvershoot.lean` | proved |
| Instance `μ₀ = 1/10` (Table 3 of the formalization notes): `β* = (5/2) log 3`, `2β* = 5 log 3`; at `β*` share, `E[r_χ]` and `E[∂]` are `1/2`; at `2β*` they are `9/10`, `41/50`, `9/50`; limits `1`, `9/10`, `0` | `overshootThreshold_tenth`, `tenth_overshoot_table` | `HomogenizationOvershoot.lean` | proved; sanity instance of `binary_overshoot` |
| **Comonotone means rise.** For any `f` with `r y ≤ r z → f y ≤ f z`, `β ↦ E_β[f]` is nondecreasing (pairwise symmetrization); in particular `E_β[r_χ²]` | `tiltExpectation_monotone`, `tiltExpectation_comp_monotone`, `strayReward_sq_mean_monotone`, `cross_term_eq_fun` | `HomogenizationOvershootMoments.lean` | proved |
| **No disruption growth, no overshoot.** On any set where `β ↦ ρ_s(P_β)` is antitone (in particular identically `0`), `β ↦ E_β[∂_β²]` is monotone | `meanSqDeviance_tilt_monotoneOn`, `meanSqDeviance_tilt_monotoneOn_of_disruption_eq_zero` | `HomogenizationOvershootMoments.lean` | proved; sanity instance `symThree_meanSq_strictMono` (scores `0, 1/2, 1`, uniform base: `ρ_s ≡ 0`, `E_β[∂²] = a/(2(2a+1))`, `a = e^{β/2}`, strictly increasing) |
| **When `E[∂²]` falls.** For any two models, `E_{Q₂}[∂²] < E_{Q₁}[∂²]` iff `E_{Q₂}[r²] − E_{Q₁}[r²] < ρ_s(Q₂)² − ρ_s(Q₁)²`; along the tilt with `β₁ ≤ β₂` a fall forces `ρ_s(P_{β₁}) < ρ_s(P_{β₂})` | `meanSqDeviance_lt_iff`, `disruption_lt_of_meanSqDeviance_tilt_lt` | `HomogenizationOvershootMoments.lean` | proved; sanity instance `tenth_disruption_rises` (`E[∂²]`: `9/100 → 81/6724`) |
| **Large-`β` limit.** For a full-support base, `P_β → P₀(· \| A)` with `A` the set of maximizers of `r_χ` and `M = r_max`; `E_β[∂_β²] → M² − ρ_s(P₀(· \| A))²`, the mean square deviance of `P₀(· \| A)` from its own default; `E_β[∂_β] → E[∂]` of `P₀(· \| A)`. Both limits are `0` iff all of `A` shares one behavior vector (`n > 0`). Reuses the RLHF limits at regularization `1/β` | `argmaxPMF`, `tendsto_tiltPMF_atTop`, `meanSqDeviance_argmaxPMF`, `tendsto_meanSqDeviance_xeno_atTop`, `tendsto_expectedDeviance_xeno_atTop`, `xeno_limit_meanSq_eq_zero_iff`, `xeno_limit_expectedDeviance_eq_zero_iff` | `HomogenizationOvershootLimit.lean` | proved; sanity instances `symThree_limit` (two maximizers with scores `0`, `1`: limit `1/4`) and `tenth_limit` (one maximizer: limit `0`) |
| **Fluctuation and response for any observable.** Under the tilt `P_t ∝ P e^{t r}`, `d/dt E_t[f] = Cov_t(f, r)` (generalizes `hasDerivAt_tiltMean` from `f = r`) | `hasDerivAt_expectation_tiltPMF` | `HomogenizationRLHFDiversity.lean` | proved, no hypotheses |
| **Response formula for homogenization.** For any reward `R`, `d/dβ E_β[∂_β²] = Cov_{P_β}(∂_β², R)`; at `β = 0` the slope is `Cov_{P₀}(∂₀², R)`; a positive (negative) slope makes `E_β[∂²]` strictly above (below) its base value on some `(0, ε)` | `hasDerivAt_meanSqDeviance_tilt`, `hasDerivAt_meanSqDeviance_tilt_zero`, `exists_meanSqDeviance_tilt_gt`, `exists_meanSqDeviance_tilt_lt` | `HomogenizationRLHFDiversity.lean` | proved; sanity instances `lowBase_initial_slopes` (`8/125` and `−8/125`), `lowBase_slope_at_zero`, `lowBase_first_steps` |
| **Large-`β` limit for an arbitrary reward.** Full-support base, `R` attains its maximum `M`, `n > 0`: `E_β[∂²] → 0` iff all responses with `R = M` share one behavior vector; the limit is always `E[∂²]` of `P₀(· \| argmax R)` (`tendsto_meanSqDeviance_tilt_atTop`). Generalizes `xeno_limit_meanSq_eq_zero_iff` | `rlhf_limit_meanSq_eq_zero_iff`, `tendsto_meanSqDeviance_tilt_atTop_zero_iff` | `HomogenizationRLHFDiversity.lean` | proved; sanity instance `lowBase_not_homogenized_in_limit` |
| **RLHF can diversify.** Base `(8/10, 1/10, 1/10)`, scores `0, 1/2, 1`, reward `(0, 1, 1)`: `E_β[∂] = 3s − 6s²` rises strictly on `[0, log 4]`, `E_β[∂²] = 5s/4 − 9s²/4` rises strictly on `[0, log 5]` (`s = e^β/(8 + 2e^β)`), and `E_β[∂²] → 1/16` | `rlhf_diversifies`, `lowTilt_meanSq`, `lowTilt_expectedDeviance`, `lowBase_limit_meanSq` | `HomogenizationRLHFDiversity.lean` | counterexample |
| Balance `ρ_b` (Eq. A.1) under the tilt | none | | not formalized; no clean relation found: `ρ_b` is the entropy of the profile of the new default, and the tilt moves that profile in no fixed direction. Not formalized |
| Constraint `γ_c` (Eq. A.4) under the tilt | none | | out of scope (depends on the chosen target, avoid and conserve characterizations) |

### Anchored xeno-reproduction (Appendix A, a variant not in the paper)

Maximize `E_Q[r_χ] − (1/β) KL(Q ‖ P₀)` over the models `Q` that keep the base default,
`E_Q[B] = E_{P₀}[B]`. In general the constraint is `E_Q[φ] = μ` for features `φ : Y → ℝⁿ`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| **Exponential-family maximizer.** For a full-support base and `β > 0`: if the tilt `P₀ exp(β r + ν · φ) / Z` meets `E[φ] = μ` for some `ν ∈ ℝⁿ`, it is the unique maximizer over anchored distributions (Gibbs inequality on the score `r + (1/β) ν · φ`, which shifts the objective of anchored `q` by a constant) | `IsAnchored`, `anchoredScore`, `anchoredTilt`, `anchoredTilt_isUniqueMaximizer`, `IsAnchoredMaximizer`, `IsAnchoredMaximizer.eq_anchoredTilt` | `HomogenizationAnchored.lean` | proved; sanity instance `anchorThree_isAnchoredXeno` (`ν = −4β/5 ≠ 0`) |
| **Existence of `ν`** for every full-support base, reward, features and `β > 0`. More generally, for `β ≠ 0` and any target `E_w[φ]` with `w` a full-support distribution. Proof: minimize `F(t) = ∑ P₀ e^{βr} e^{t}` over the reachable exponents `t = ν · (φ − E_w[φ])`; these have mean `0` under `w`, so `F(t) ≤ F(0)` bounds `t` and a minimizer exists by compactness; the derivative along each axis of `ν` vanishes there, which is the constraint. Directions that `φ` cannot see need no special treatment | `AnchoredTiltExists`, `anchoredTiltExists`, `exists_isAnchored_anchoredTilt`, `exists_expSum_stationary`, `exists_expSum_isMin`, `abs_le_of_sum_mul_eq_zero`, `exists_isAnchoredMaximizer` | `HomogenizationAnchored.lean`, `HomogenizationAnchoredExists.lean` | proved; sanity instances `uniformThree_anchoredTilt_exists` (target `11/30` ≠ base mean `1/10`), `anchorFour_no_overshoot` |
| **Anchored xeno-reproduction exists and is unique.** For a full-support base and `β > 0` some model is anchored xeno-reproduction, every such model is the anchored tilt of `exists_isAnchored_xenoTilt`, and two such models are equal. `anchoredXeno` names it | `exists_isAnchored_xenoTilt`, `exists_isAnchoredXeno`, `IsAnchoredXeno.exists_eq_anchoredTilt`, `IsAnchoredXeno.unique`, `anchoredXeno`, `anchoredXeno_isAnchoredXeno`, `IsAnchoredXeno.eq_anchoredXeno` | `HomogenizationAnchoredExists.lean` | proved; sanity instance `anchorThree_anchoredXeno_eq` (`anchoredXeno` is the explicit `anchorThreePMF β`, `ν = −4β/5`) |
| Existence of `ν` on two responses with different scores on one axis: `ν = β (r(false) − r(true)) / (φ(true) − φ(false))` makes the exponent constant, so the anchored tilt is `P₀` and it is the unique anchored maximizer | `binary_anchoredTilt_eq_self`, `binary_anchored_frozen` | `HomogenizationAnchoredRigid.lean` | proved; sanity instance `tenth_anchored_frozen` |
| Existence of `ν` under symmetry: a permutation preserving `P₀` and `r` with `φ(σ y) = 2μ − φ(y)` makes the plain tilt (`ν = 0`) anchored | `tilt_isAnchored_of_symmetric`, `anchoredTilt_zero` | `HomogenizationAnchoredRigid.lean` | proved; sanity instance `symThree_anchored` |
| **The mean reward rises.** Along any family of anchored maximizers (no formula needed), `β ↦ E_β[r]` is monotone on `(0, ∞)` and at least `E_{P₀}[r]` when `μ` is the base mean | `anchoredMean_le_of_lt`, `anchoredMean_monotoneOn`, `base_le_anchoredMean` | `HomogenizationAnchored.lean` | proved; sanity instances `anchorThree_expectedDeviance_strictMono`, `anchorThree_no_overshoot` |
| **No overshoot.** For the stray reward anchored at the base default: `ρ_s = 0`, `E_β[∂_β] = E_β[r_χ]` is monotone in `β > 0` and at least its base value | `IsAnchoredXeno`, `disruptionScore_eq_zero_of_isAnchored`, `expectedDeviance_eq_of_isAnchored`, `anchored_no_overshoot` | `HomogenizationAnchored.lean` | proved; sanity instances `anchorThree_isAnchoredXeno`, `crossFour_isAnchoredXeno` |
| **No overshoot, unconditionally.** For every full-support base and every behavior characterization the anchored model `anchoredXeno` exists at every `β > 0`, has `ρ_s = 0`, and `E_β[∂_β]` is nondecreasing and at least its base value: `anchored_no_overshoot` without the hypothesis that maximizers exist | `anchoredXeno_no_overshoot` | `HomogenizationAnchoredExists.lean` | proved; sanity instance `anchorFour_no_overshoot` (four responses, uniform base, no closed form for `ν`) |
| `E_β[∂_β²] = E_β[r_χ²]` under anchoring | `anchored_meanSqDeviance_eq` | `HomogenizationAnchored.lean` | proved |
| **`E_β[∂_β²]` can fall under anchoring (counterexample to a monotone `E[∂²]`).** Two axes, four responses with scores `(7/10,3/10)`, `(3/10,7/10)`, `(2/5,2/5)`, `(1,1)`, base `(1/4,1/4,5/12,1/12)`, default `(1/2,1/2)`, stray rewards `(1/5,1/5,1/10,1/2)`. Anchored maximizer with `ν = (−β/3, −β/3)` and `e = e^{β/30}`: `E[∂] = (6e+5)/(30(e+1))` rises strictly, `E[∂²] = (4e+5)/(100(e+1))` falls strictly, `ρ_s = 0` | `crossFour`, `crossFourVec_eq_anchoredTilt`, `crossFour_isAnchoredXeno`, `crossFour_meanSq_strictAnti` | `HomogenizationAnchoredCross.lean` | proved |
| **With one axis `E_β[∂_β²]` never falls** along anchored xeno-reproduction (every family, every full-support base). Proof: with `x = B − ⟨B⟩_{P₀}` the model is proportional to `P₀ exp(s x)` on `x ≥ 0` and `P₀ exp(t \|x\|)` on `x < 0`, with `s = β + ν`, `t = β − ν`; the constraint equates the first moments of `\|x\|` on the two sides, each strictly increasing in its parameter, so `s` and `t` both rise with `β`; Chebyshev's sum inequality makes the second moment over the first rise and the zeroth over the first fall on each side | `OneAxisAnchoredMeanSqMonotone`, `oneAxisAnchoredMeanSqMonotone`, `anchoredXeno_meanSq_monotoneOn`, `anchoredXeno_meanSq_eq`, `centered_meanSq_le`, `chebyshev_sum_le`, `tiltMoment_succ_mul_le` | `HomogenizationAnchored.lean`, `HomogenizationAnchoredOneAxis.lean` | proved; sanity instances `anchorThree_centered_constraint`, `anchorFour_meanSq_monotoneOn` |
| **Rigid features freeze the model.** If the augmented features `(1, φ(y))` are linearly independent, the only anchored distribution is `P₀`, which is the anchored maximizer at every `β` | `augmentedFeature`, `eq_of_isAnchored_of_linearIndependent`, `anchoredMaximizer_eq_base`, `base_isAnchoredMaximizer` | `HomogenizationAnchoredRigid.lean` | proved; sanity instances `evenSplit_augmented_linearIndependent`, `tenth_base_isAnchoredXeno`, `tenth_anchoredMaximizer_eq_base` |
| **More responses than axes plus one leave room.** With more than `n + 1` responses the augmented features are dependent and some anchored distribution differs from a full-support `P₀` | `not_linearIndependent_of_card_lt`, `exists_anchored_ne_base` | `HomogenizationAnchoredRigid.lean` | proved; sanity instance `symThree_exists_anchored_ne_base` |
| **Binary freeze.** Base share `1/10` on `evenSplit`: every anchored maximizer is the base, `E[∂] = 9/50` at every `β > 0` | `tenth_anchored_frozen` | `HomogenizationAnchoredRigid.lean` | proved |
| **Anchoring stops the overshoot on three responses.** One axis, scores `0, 1/10, 1`, base `(9/20,1/2,1/20)`, default `1/10`. Anchored: `Q_β = (9a,10,a)/(10a+10)`, `a = e^{9β/50}`, `E[∂] = 9a/(50(a+1))` and `E[∂²] = 9a/(100(a+1))` rise strictly. Plain tilt: `E_β[∂_β] → 0` and falls below the base `9/100` | `anchorThree`, `anchorThreeVec_eq_anchoredTilt`, `anchorThree_expectedDeviance_strictMono`, `anchorThree_plain_overshoot` | `HomogenizationAnchoredExamples.lean` | proved |
| **Large-`β` limit is a linear program.** Along anchored maximizers `E_β[r] → max {E_q[r] : q anchored}`. In the three-response example the LP objective on anchored `q` is `9(1 − q₁)/50`, uniquely maximized at `(9/10, 0, 1/10)`, `Q_β → (9/10, 0, 1/10)` and `E_β[∂] → 9/50` | `tendsto_anchoredMean`, `anchorThree_lp`, `tendsto_anchorThreeVec`, `anchorThree_tendsto_expectedDeviance` | `HomogenizationAnchored.lean`, `HomogenizationAnchoredExamples.lean` | proved for the mean in general and for the distribution in the example; convergence of the distribution in general open (not stated) |

### Modular and emergent homogenization (Section 8, a question not in the paper)

The axes of a characterization split into targeted axes `B_T` and protected axes `B_U`
(`selectAxes`). The reward reads the targeted behavior only, `R = g ∘ B_T`, and `P_β ∝ P₀ e^{β R}`.
Files `HomogenizationSpillover.lean`, `HomogenizationSpilloverConditional.lean`,
`HomogenizationModular.lean`, `HomogenizationModularFeasible.lean`, `HomogenizationEmergent.lean`,
`HomogenizationModularExamples.lean`, `HomogenizationModularRoles.lean`,
`HomogenizationModularAnchored.lean`, `HomogenizationGated.lean`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| **Spillover rate.** Each protected default moves at rate `Cov_β(B_{U,i}, R)`; the protected mean square deviance at rate `Cov_β(‖B_U − μ_U(P_β)‖², R) / n_U` (restates `hasDerivAt_meanSqDeviance_tilt`) | `hasDerivAt_defaultBehavior_tilt`, `hasDerivAt_meanSqDeviance_tilt_sumSq` | `HomogenizationSpillover.lean` | proved, no hypotheses |
| **Spillover is the integral of the covariance.** `E_β[f] − E₀[f] = ∫₀^β Cov_s(f, R) ds`, so `\|E_β[f] − E₀[f]\| ≤ ∫₀^β \|Cov_s(f, R)\| ds` for `β ≥ 0` | `expectation_tiltPMF_sub_eq_integral`, `abs_expectation_tiltPMF_sub_le_integral` | `HomogenizationSpillover.lean` | proved |
| **Covariance bounds.** `Cov(f, g)² ≤ Var(f) Var(g)`, `\|Cov(f, g)\| ≤ sd(f) sd(g)`; Popoviciu `Var(f) ≤ ((b − a)/2)²` for `f ∈ [a, b]` | `covariance_sq_le`, `abs_covariance_le_sqrt`, `covariance_self_le_of_mem_Icc`, `abs_covariance_le_of_mem_Icc` | `HomogenizationSpillover.lean` | proved |
| **Spillover bound.** `f ∈ [a, b]`, `R ∈ [c, d]`, `β ≥ 0`: `\|E_β[f] − E₀[f]\| ≤ β (b − a)(d − c)/4`; a protected axis moves by at most `β (d − c)/4` | `abs_expectation_tiltPMF_sub_le`, `abs_defaultBehavior_tilt_sub_le` | `HomogenizationSpillover.lean` | proved |
| **One observable.** `E_β[f] = E₀[f]` for every reward of `T` and every `β` iff `f` is mean independent of `T` (`Cov₀(f, h ∘ T) = 0` for all `h`); zero slope at `β = 0` for every reward already suffices | `MeanIndependent`, `expectation_tiltPMF_eq_iff_meanIndependent`, `meanIndependent_of_hasDerivAt_zero` | `HomogenizationModular.lean` | proved |
| **Modularity theorem and converse.** The law of `U` under `P_β` equals its law under `P₀` for every reward `g ∘ T` and every `β` iff `U` and `T` are independent under `P₀` (joint law is the product). No support hypothesis | `BehaviorIndependent`, `map_tiltPMF_of_behaviorIndependent`, `behaviorIndependent_iff_map_tiltPMF`, `modularity_iff_independent` | `HomogenizationModular.lean` | proved |
| Under independence the protected behavior distribution, default, mean square deviance and expected deviance are exactly preserved; with full support and `n_T > 0` the targeted `E_β[∂_T²] → 0` iff the reward maximizers share one targeted vector | `localBehaviorDistribution_tilt_of_independent`, `defaultBehavior_tilt_of_independent`, `meanSqDeviance_tilt_of_independent`, `expectedDeviance_tilt_of_independent`, `modular_homogenization` | `HomogenizationModular.lean` | proved; sanity instance `pairBits_modular` (two independent bits, protected `E[∂²] = 1/4` at every `β`, targeted `1/4 → 0`, `pairBits_independent`) |
| The protected default alone stays fixed for every targeted reward iff each protected axis is mean independent of `B_T`; `BehaviorIndependent` agrees with `AxesIndependent` on real axes | `defaultBehavior_tilt_fixed_iff`, `behaviorIndependent_iff_axesIndependent`, `behaviorIndependent_iff_meanIndependent` | `HomogenizationModular.lean` | proved |
| **Emergent homogenization.** Full support, `R = g ∘ B_T` attains `M`, `n_U > 0`: as `β → ∞` every mean and every behavior law tends to its value under `P₀(· \| R = M)`; the protected `E_β[∂_U²]` tends to the within-maximizer spread `E[∂_U² \| R = M]`, and tends to `0` iff `B_U` is constant on `{R = M}` | `tendsto_expectation_tiltPMF_atTop`, `tendsto_map_tiltPMF_atTop`, `emergent_homogenization` | `HomogenizationEmergent.lean` | proved; sanity instance `coupled_emergent_collapse` |
| Under independence the conditioned protected law is the base law, so the limit keeps the base protected spread; full collapse of a diverse protected axis forces dependence | `map_argmaxPMF_of_behaviorIndependent`, `meanSqDeviance_argmaxPMF_of_independent`, `not_behaviorIndependent_of_emergent_collapse` | `HomogenizationEmergent.lean` | proved; sanity instances `pairBits_argmax_protected` (`HomogenizationModularExamples.lean`), `coupled_not_independent` |
| **Coupled example.** Scores `(0,0)`, `(0,1)`, `(1,1)`, uniform base, reward = axis 0: protected `E[∂²]` is `2/9` at the base, `(1 + e^β)/(2 + e^β)²` at `β`, and tends to `0`; the axes are dependent | `coupled_emergent_collapse`, `coupled_tilt_meanSq`, `coupled_not_independent` | `HomogenizationModularExamples.lean` | proved (counterexample to "a reward on axis 0 leaves axis 1 alone") |
| **Role mediation.** Behavior is the mixture `∑ᵣ πᵣ ρᵣ`; a change of protected mean splits as `∑ᵣ Δπᵣ mᵣ(f) + ∑ᵣ π′ᵣ Δmᵣ(f)` (`miscastingFirst_sum`); with fixed role laws only `∑ᵣ Δπᵣ mᵣ(f)` remains, and it is `0` when all `mᵣ(f)` agree and `∑ π = ∑ π′` | `mixtureLaw`, `roleMean`, `sum_mixtureLaw_mul`, `protected_change_split`, `miscasting_channel`, `miscasting_channel_eq_zero_of_const` | `HomogenizationModularRoles.lean` | proved; sanity instance `agreeRoles_modular` |
| The tilt of a mixture tilts each role and reweights roles by `πᵣ Zᵣ / ∑ₛ πₛ Zₛ`; with `U ⊥ T` inside every role a targeted reward moves `E[φ(U)]` by `∑ᵣ (π^β_r − πᵣ) mᵣ(φ ∘ U)` only, and not at all when all roles share that protected mean | `roleTilt`, `tilt_mixtureLaw`, `tilt_protected_change_split`, `tilt_protected_change_of_within_role_independent`, `tilt_protected_fixed_of_roles_agree` | `HomogenizationModularRoles.lean` | proved; sanity instances `agreeRoles_modular` (roles agree on the protected mean `1/4`: it stays fixed while the elicitation moves to `(5/8, 3/8)`) and `twoRoles_miscasting` (elicitation `1/2 → 5/8`, protected mean `1/2 → 7/16` at `β = log 3`, no role's protected mean changes) |
| **Anchoring the protected default does not protect diversity.** Targeted `0,1,1`, protected `1/2,0,1`, uniform base, reward `1 − B_T`: for `β > 0` the tilt is the anchored maximizer under `E[B_U] = 1/2`, keeps the protected default, has protected `E[∂²] = 1/(2(e^β + 2)) < 1/6`, and tends to `0`. The protected axis is mean independent of the targeted one but not independent | `anchoring_mean_not_diversity`, `anchorProtected_meanIndependent`, `anchor_default_fixed`, `anchorAxes_not_independent` | `HomogenizationModularAnchored.lean` | counterexample |
| **Two moments suffice.** Equal default and equal `E[‖B_U‖²]` give equal `E[∂_U²]`; anchoring the moment features `(B_U, ‖B_U‖²)` gives, for every full-support base, reward and `β > 0`, an anchored maximizer that keeps the protected default and `E[∂_U²]` | `meanSqDeviance_eq_of_moments`, `momentFeature`, `moments_of_isAnchored`, `exists_anchoredMaximizer_preserving_meanSq` | `HomogenizationModularAnchored.lean` | proved; sanity instance `anchor_moments_sanity` |
| The price: in the three-response model the moment anchor freezes every anchored maximizer at the base, so the targeted behavior cannot move | `anchor_moment_linearIndependent`, `anchor_moments_freeze` | `HomogenizationModularAnchored.lean` | proved |
| **Spillover through the base conditional mean.** A reward `g ∘ T` keeps relative weights inside each fiber `{T = c}`, so `E_β[f] = E_β[m_f]` with `m_f = E₀[f \| T]`. If `m_f ∈ [a, a + d]` (full-support base), `\|E_β[f] − E₀[f]\| ≤ d · TV(P_β, P₀) ≤ d √(KL(P_β ‖ P₀)/2)` | `fiberMass`, `condMean`, `sum_mul_comp_mul_condMean`, `sum_tilt_mul_eq_condMean`, `abs_sum_sub_le_of_mem_Icc`, `condMean_mem_Icc`, `abs_expectation_tilt_sub_le_condMean` | `HomogenizationSpilloverConditional.lean` | proved; sanity instance `coupled_spillover_le_tv` |
| Zero oscillation is independence: under a full-support base, `U ⊥ T` iff the conditional mean of every `φ ∘ U` given `T` is constant | `condMean_eq_of_meanIndependent`, `meanIndependent_of_condMean_eq`, `behaviorIndependent_iff_condMean_const` | `HomogenizationSpilloverConditional.lean` | proved; sanity instance `pairBits_condMean` |
| **Feasibility of modular homogenization in the limit.** Full support, `n_T, n_U > 0`: for a reward with attained maximum `M`, targeted `E_β[∂_T²] → 0` and protected `E_β[∂_U²] ↛ 0` iff `B_T` is constant and `B_U` is not on `{r = M}`; some reward achieves this iff two responses share a targeted vector and differ on the protected one (`B_U` is not a function of `B_T`), and then a reward of `B_T` alone suffices | `modular_limit_iff`, `exists_modular_reward_iff`, `exists_targeted_modular_reward` | `HomogenizationModularFeasible.lean` | proved; sanity instance `pairBits_targeted_modular_reward` |
| **Affine independence is not enough.** Scores `(0,0)`, `(1/2,1/4)`, `(1,1)`: the axes are affinely independent (`AffinelyIndependentAxes`), the protected axis is the square of the targeted one, and under the uniform base no reward homogenizes the targeted axis while keeping the protected one diverse | `squareAxes_affinelyIndependent`, `squareAxes_no_modular_reward` | `HomogenizationModularFeasible.lean` | counterexample |
| **Per-axis variance response and budget.** `d/dβ Var_β(B_i) = Cov_β((B_i − μ_i(P_β))², r)`; for any two models `\|Var_Q(B_i) − Var_P(B_i)\| ≤ 3 TV(Q, P)`, and `≤ 3 √(KL(Q ‖ P)/2)` for a full-support `P` | `meanSqDeviance_selectAxes_single`, `hasDerivAt_axisVariance_tilt`, `axisVariance_eq_sub`, `abs_axisVariance_sub_le_tv`, `abs_axisVariance_sub_le_sqrt_kl` | `HomogenizationModularFeasible.lean` | proved |
| **Context-gated homogenization.** Tilt prompt `x` at strength `s` only on a gate `S`: ungated prompts keep their law; the within-prompt spread splits into a gated part and a fixed ungated part, and, when every law has full support, every `r x` attains its maximum, `n > 0` and at every gated prompt the maximizers share one behavior vector, it tends to the ungated part | `gatedModel`, `gateStrength`, `gatedModel_of_not_mem`, `gatedModel_of_mem`, `withinPromptSpread_gated`, `tendsto_withinPromptSpread_gated` | `HomogenizationGated.lean` | proved; sanity instance `gated_within_limit` (two fair coins, within spread `1/4 → 1/8`) |
| **The between-prompt spread can go either way under gating.** Two prompts, one binary axis, reward "show the behavior" at `log 3` on prompt `false` only: base shares `(1/2, 1/2)` give between `0 → 1/64`; base shares `(1/4, 1/2)` give `1/64 → 0` | `betweenPromptSpread_two`, `coin_tilt_log_three_default`, `gated_between_rises`, `gated_between_falls` | `HomogenizationGated.lean` | counterexample (both directions) |

## Smithe (Bayesian lenses) and other papers

`BayesianLenses` is Smithe, *Mathematical Foundations for a Compositional Account of the Bayesian
Brain* (arXiv:2212.12538), Chapter 4, with *Bayesian Updates Compose Optically* (arXiv:2006.01631).
All bridges are in `DStoch`.

| Claim | Lean name | File | Status |
|---|---|---|---|
| A Lorenz-Tull consistent square `fL ≫ τY = τX ≫ fH` (Eq. 15) has equal two-step inversions through either route, almost surely: abstraction commutes with inference | `Bridges.BayesianLensesLorenzTull.bayes_square`, `TypeAlignment.Consistent.bayes_square` | `BayesianLensesLorenzTull.lean` | proved (Smithe Thm. 5.2 applied to both sides of the square) |
| Non-degenerate instance: the noisy channel on `Bool` commutes with negation | `noisy_not_square`, `noisy_bayes_square` | `BayesianLensesLorenzTull.lean` | sanity check |
| Inverting a deterministic abstraction map `τ` is conditioning the prior on the fibre of `τ` | `BayesianLenses.bayesInverse_ofFun_apply`, `support_bayesInverse_ofFun` | `BayesianLenses/Deterministic.lean` | proved |
| The prompt posterior of Bradley-Vigneaux generation after `n` steps is `ρ(x) π(y \| x)` over the normalizer, on prompts reaching `y` in `n` steps | `Bridges.BayesianLensesTextMagnitude.promptPosterior_apply` | `BayesianLensesTextMagnitude.lean` | proved |
| The prompt posterior lives on prefixes of the generated text | `mem_support_promptPosterior` | `BayesianLensesTextMagnitude.lean` | proved |
| Inverting `n + 1` steps is one-step inversion after `n`-step inversion at the pushed prior | `promptPosterior_succ` | `BayesianLensesTextMagnitude.lean` | proved (Smithe Thm. 5.2 for `iterate stepKernel`) |
| Non-degenerate instance: in the coin model of the worked example, the terminal text `⊥H†` has positive posterior from both `⊥` and `⊥H` | `promptPosterior_example` | `BayesianLensesTextMagnitude.lean` | sanity check |
| Homogenization's global behavior distribution (Eq. 5) is the composite `llm ≫ B` at the prior `U` | `Bridges.BayesianLensesHomogenization.globalBehaviorDistribution_eq_bind`, `map_score_bind` | `BayesianLensesHomogenization.lean` | proved |
| The response posterior given a behavior is the community response distribution restricted to the score's fibre, divided by `β_U(b)` | `responsePosterior_apply` | `BayesianLensesHomogenization.lean` | proved |
| The prompt posterior given a behavior is response-given-behavior followed by prompt-given-response | `promptPosterior_behavior` | `BayesianLensesHomogenization.lean` | proved (Smithe Thm. 5.2 for `llm ≫ B`) |
| Non-degenerate instance: a score that reads only the first token of a pair; the fibre has two responses, both with positive posterior | `behavior_example` | `BayesianLensesHomogenization.lean` | sanity check |
| Bayesian lenses (state-dependent backward channels, composite `d†_{c∘π} ≫ c†_π`) versus `ValueIterationOptics.StochOptic` (backward affine maps indexed by a residual, composite through the residual) | none | none | analogy only, not proved: both are mixed optics with a Markov-kernel forward pass, but the backward objects differ (channels depending on a prior, versus affine maps on the reals) and Bellman backward passes are not Bayesian inversions |
| Bayesian lenses versus the parametrised lenses of gradient-based learning (Cruttwell et al.) | none | none | analogy only, not proved: the gradient-learning formalization has not landed on main at the time of writing |


## Enriched category theory of language

| Claim | Lean name | File | Status |
|---|---|---|---|
| The syntax category of Bradley, Terilla and Vlassopoulos is Bradley and Vigneaux's category of texts, and its metric `M` is their text metric | `syntaxCategory_eq`, `categoryMetric_syntaxCategory`, `lawvereCategory_eq_map` | `EnrichedLanguageMagnitude.lean` | proved |
| Magnitude depends only on the syntax category | `magnitudeFunction_eq_of_syntaxCategory_eq` | `EnrichedLanguageMagnitude.lean` | proved |
| The representables of the semantic category have the same magnitude as the texts | `magnitude_representables` | `EnrichedLanguageMagnitude.lean` | proved |
| The substring order of the paper equals the prefix order on texts that start with `⊥`, and differs on raw strings | `isInfix_toSymbols_iff`, `infix_not_prefix_example` | `EnrichedLanguage/SubtextOrder.lean` | proved |
| Wanderings' semantic distance between any two `[0, 1]`-valued functions is `-ln` of the hom of the semantic category | `semanticDistance_eq_nl_funHom`, `semanticDistance_representable` | `EnrichedLanguageWanderings.lean` | proved |
| Distance zero is pointwise order: a conjunction is at distance zero from each conjunct | `semanticDistance_eq_zero_iff`, `semanticDistance_product_left`, `semanticDistance_coproduct_right` | `EnrichedLanguageWanderings.lean` | proved |
| The syntax category of a transformer equals that of another exactly when the logits agree up to a shift on every prompt `a` with `\|a\| + 2 ≤ N` | `syntaxCategory_eq_iff_logit_shift` | `EnrichedLanguageTransformer.lean` | proved |
| The semantic hom between representables determines the logits up to those shifts | `logit_shift_of_representable_hom_eq` | `EnrichedLanguageTransformer.lean` | proved |
| A logit change of at most `ε` changes a next-symbol probability by at most `e^{2ε}` | `softmax_le_exp_two_mul` | `EnrichedLanguageTransformer.lean` | proved (one step only; chains not proved) |

## Value iteration as optic composition, TorchLean and Bradley-Vigneaux

`HS` is Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition*
(arXiv:2206.04547), formalized in `LeanInterp/ValueIterationOptics`. TorchLean's operators are
ported in `External/TorchLean/MDP.lean`. `BV` and the text MDP are as in the reinforcement
learning section above. The optics take the discount `β` as an argument, so the text MDP is
covered at `β = 1`. Names in the first table are in `LeanInterp.Bridges`; names in the second are in
`TextMagnitude`; the third mixes `ValueIterationOptics.StochOptic.*`, `TextMagnitude` and
`LeanInterp.Bridges`, and each name says which.

### HS optics and TorchLean

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A finite MDP read as a TorchLean MDP at any discount `β`; at `β = M.discount` it is `FiniteMDP.toTorch`; `pointPolicy` is `deterministicPolicy` | `FiniteMDP.toTorchAt`, `toTorchAt_discount`, `pointPolicy_eq_deterministicPolicy` | `ValueIterationOpticsTorchLean.lean` | defined; equalities proved (`rfl`) |
| HS's look-ahead value `(λ # V)(s, a)` (eq. (4)), and closing `λ` by `V`, is TorchLean's `actionValue` | `actionValue_eq_torch`, `costate_transitionOptic_eq_torch` | `ValueIterationOpticsTorchLean.lean` | proved, every `β` |
| Closing `π ; λ` by `V`, for a deterministic policy, is TorchLean's `bellmanPolicy` | `bellmanOperator_eq_bellmanPolicy`, `costate_backupOptic_eq_bellmanPolicy` | `ValueIterationOpticsTorchLean.lean` | proved, every `β` |
| HS's optimality operator (Sec. 2.2) is TorchLean's `bellmanMax` | `optimalityOperator_eq_bellmanMax` | `ValueIterationOpticsTorchLean.lean` | proved, every `β`, nonempty actions |
| The `n`-fold backup composite closes to `bellmanPolicy^[n]`; the greedy composite closes to `bellmanMax^[n]` | `costate_pow_backupOptic_eq_iterate`, `costate_greedyChain_eq_iterate` | `ValueIterationOpticsTorchLean.lean` | proved |
| Hence TorchLean's iterates converge to `V^p` and to `V*` (at `β = M.discount < 1`) | `tendsto_iterate_bellmanPolicy`, `tendsto_iterate_bellmanMax` | `ValueIterationOpticsTorchLean.lean` | proved |
| Two-state `chainMDP`: composite = TorchLean iterate, one round gives `(0, 1)`, limit `(2/3, 4/3)` | `chain_torch_iterate` | `ValueIterationOpticsTorchLean.lean` | sanity check |
| Where they differ: TorchLean's terminal pairs are not finite MDPs (already `terminal_not_finite`). They **are** optics: a transition optic whose backward slope is `0` at terminal pairs and the discount `β` elsewhere closes to TorchLean's `actionValue` at every pair | `TorchMDP.HasStochasticRows`, `rowKernel`, `terminalTransitionOptic`, `costate_terminalTransitionOptic` | `ValueIterationOpticsTorchLeanTerminal.lean` | proved, assuming the rows of non-terminal pairs are probability vectors (rows of terminal pairs are unconstrained; the forward pass uses a point mass there) |
| Its backup composites close to TorchLean's `bellmanPolicy^[n]` and, with greedy policies, `bellmanMax^[n]`, terminal pairs included | `terminalBackupOptic`, `costate_pow_terminalBackupOptic`, `terminalGreedyChain`, `costate_terminalGreedyChain` | `ValueIterationOpticsTorchLeanTerminal.lean` | proved, same hypothesis |
| On a finite MDP the terminal-aware optic closes like HS's `λ` | `costate_terminalTransitionOptic_toTorchAt` | `ValueIterationOpticsTorchLeanTerminal.lean` | proved |
| Chain with state `1` terminal: hypotheses hold; at `(1, 0)` with guess `1` the terminal-aware optic gives `1`, HS's `λ` on `chainMDP` gives `3/2` | `terminalChain`, `terminalChain_sanity` | `ValueIterationOpticsTorchLeanTerminal.lean` | sanity check |
| Same chain: one terminal-aware backup of `s ↦ 1 - s` from `0`, and one greedy round, give `(0, 1)` | `terminalChain_iterate_sanity` | `ValueIterationOpticsTorchLeanTerminal.lean` | sanity check |

### HS optics on BV's text MDP (Equation 6)

| Bridge | Lean name | File | Status |
|---|---|---|---|
| Closing `π ; λ` (`β = 1`) by `V` on the text MDP is `r_π(x) + ∑_c p(c given x) V(x.appendSymbol c)` | `costate_textBackupOptic` | `ValueIterationOpticsLLMPolicy.lean` | proved |
| BV's Equation 6, as `E_x[R] = ∑_c p(c given x) E_{xc}[R]`, says the output expectation `E[R]` is fixed by the state kernel, and so by the **reward-free** backup optic (of `textMDP N 0`), at every text | `stateKernel_mulVec_outputExpectation`, `costate_rewardFreeBackupOptic_outputExpectation` | `ValueIterationOpticsLLMPolicy.lean` | proved |
| `E[R]` is **not** a fixed point of the backup of `textMDP N R`: the backup sends it to `E[R] + r_π`. The conventions differ at terminal texts (`E[R] = R(x)` there; the MDP pays `R` on arrival and values terminal texts at `0`) | `costate_textBackupOptic_outputExpectation`, `episodeValue_eq_ite` | `ValueIterationOpticsLLMPolicy.lean` | proved |
| Uniform model on `Bool`, `N = 3`, `R = 1[text = ⊥ †]`: at `⊥` the backup gives `E_⊥[R] + 1/3` | `textBackup_outputExpectation_sanity` | `ValueIterationOpticsLLMPolicy.lean` | counterexample |
| The episodic value (`E[R]` off terminal texts, `0` on them) is a fixed point of the backup with reward; not the only one, since a terminal text keeps any guess | `costate_textBackupOptic_episodeValue` | `ValueIterationOpticsLLMPolicy.lean` | proved |
| For `n ≥ N`, the `n`-fold composite closed by `0` is the episodic value, so it is `E_{y ∼ π(- given x)}[R(y)]` at every non-terminal prompt (and `0`, not `R(x)`, at terminal ones) | `costate_pow_textBackupOptic_zero`, `costate_pow_textBackupOptic_eq_outputExpectation` | `ValueIterationOpticsLLMPolicy.lean` | proved |
| For `n ≥ N`, the `n`-fold reward-free composite closed by `R` is `E[R]` at every text | `costate_pow_rewardFreeBackupOptic` | `ValueIterationOpticsLLMPolicy.lean` | proved |
| Uniform model on `Bool`, `N = 3`, `R = 1[text = ⊥ true †]`: three rounds from `0` give `1/9` at `⊥` | `textValueIteration_sanity` | `ValueIterationOpticsLLMPolicy.lean` | sanity check |
| Same model, `R = 1[text = ⊥ †]`: four reward-free rounds closed by `R` give `E[R]` at `⊥` | `rewardFreeValueIteration_sanity` | `ValueIterationOpticsLLMPolicy.lean` | sanity check |

### Forward pass and BV's iterated channel

| Bridge | Lean name | File | Status |
|---|---|---|---|
| The forward kernel of an optic (forward pass, residual forgotten) is functorial: identity, composition, `n`-fold power is `DStoch.iterate` | `StochOptic.forwardKernel`, `forwardKernel_id`, `forwardKernel_comp`, `forwardKernel_pow` | `ValueIterationOpticsLLMPolicyChannel.lean` | proved |
| The forward kernel of the text backup optic (any `β`) is BV's step kernel; of the `n`-fold composite, `DStoch.iterate p.stepKernel n`; at `n = N` it is Proposition 2.9's `π(- given x)` on `T(x)` | `forwardKernel_textBackupOptic`, `forwardKernel_pow_textBackupOptic`, `forwardKernel_pow_textBackupOptic_cutoff` | `ValueIterationOpticsLLMPolicyChannel.lean` | proved |
| Uniform model on `Bool`, `N = 3`: the forward pass of the `3`-fold composite sends `⊥` to `⊥ true †` with probability `1/9` | `textForwardPass_sanity` | `ValueIterationOpticsLLMPolicyChannel.lean` | sanity check |
| A concrete lens of `ValueIterationOptics` is a morphism of `GradientLearning.Lens (Type u)`; composition and identities agree | `toGradientLens`, `toGradientLens_comp`, `toGradientLens_id` | `ValueIterationOpticsGradientLens.lean` | proved (`rfl`) |
| `ValueIterationOptics.StochOptic` versus lenses of `GradientLearning` (random forward pass and affine real feedback, against deterministic lenses in a cartesian category) | none | none | analogy only, not proved: stochastic optics are not morphisms of `Lens (Type u)`; only the deterministic part (`ValueIterationOptics.Lens`) is bridged |

Not stated: that `E[R]` is the only fixed point of the reward-free backup that equals `R` on
terminal texts. The composites above are evaluated only from the guess `0` (with reward) and the
guess `R` (reward-free).

## Gradient learning and the transformer

| Claim | Lean name | File | Status |
|---|---|---|---|
| The residual stream after `k` layers of a `ResidualLM` is the composite of the first `k` layers as parametrised functions (`ParaFn`), evaluated at the weights | `ParametrisedLM.stage_eq_chainFn` | `GradientLearningTransformer.lean` | proved |
| Gradient descent on the whole transformer is backpropagation through its layers | none | none | open: needs the layers as smooth `ParaMap`s between Euclidean spaces |
| A policy-gradient step of `RLForLLM` as a gradient-descent learner | none | none | not stated: the score-function identity is one-dimensional and has no `ParaMap` form here |

## Learning in the limit and hallucination rates

`LearningInTheLimit` is Li, Han, Jiang, Gao (arXiv 2605.06211). `HallucinationRates` is
Panigrahi, Wei, Zhang (arXiv 2607.23361).

| Claim | Lean name | File | Status |
|---|---|---|---|
| The two readings of "the first `t` examples" (list and set) agree | `prefixList_eq_streamPrefix`, `seen_eq_seenAt` | `LearningInTheLimitHallucinationRates.lean` | proved |
| A generator that generates `K` in the limit (all presentations, repeats allowed) has finite error on `K` (injective enumerations, never-repeating generator) after the repair `toGenerator` | `finiteError_of_generates`, `generatableFiniteError_of_generatableInTheLimit` | `LearningInTheLimitHallucinationRates.lean` | proved, assuming an infinite domain |
| Converse for classes of infinite languages: finite error on injective enumerations gives generation in the limit on all texts (deduplicate the prefix) | `HallucinationConverse`, `hallucinationConverse`, `generatableInTheLimit_of_generatableFiniteError` | `LearningInTheLimitKM.lean` | proved, over an infinite type |
| Kleinberg and Mullainathan for texts: every countable class of infinite sets of naturals is generatable in the limit | `kleinbergMullainathanTheorem` | `LearningInTheLimitKM.lean` | proved, from `HallucinationRates.kmCountable` |
| The diamond of the four criteria with no hypothesis | `diamond_unconditional` | `LearningInTheLimitKM.lean` | proved |

## Mattenet's thesis (path-complete Lyapunov functions) and Categorical Lyapunov Theory I

`LyapunovThesis` is Chapter 9 of Mattenet, *Lyapunov theory done categorically*. `CategoricalLyapunov`
is Ames, Moeller, Tabuada (Paper I) and Ames, Mattenet, Moeller.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A PCLF on a complete graph makes every mode a stable fixed point in Paper I's sense (Prop. 2) | `modes_stable_of_complete` | `LyapunovThesisCategorical.lean` | proved |
| The same for any path-complete graph on finitely many nodes, through the observer graph | `modes_stable_of_pathComplete` | `LyapunovThesisCategorical.lean` | proved |
| Sanity: both matrices of the two-matrix example have the origin as a categorically stable fixed point | `example_modes_stable` | `LyapunovThesisCategorical.lean` | sanity check |
| Stability of the switched system under all switching words in the categorical setting | none | none | open: the thesis's setting for switching systems is not formalized |

## Categorical Lyapunov theory and value iteration

`Lyapunov` is Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I* (arXiv 2502.15276),
Section 4.2. `VI` is Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition*
(arXiv 2206.04547), on the shared MDP of `Common.MDP`. Value functions `S → ℝ` carry the supremum
distance; `S` and `A` are finite types in `Type`.

| Claim | Lean name | File | Status |
|---|---|---|---|
| A map that pulls every point toward `x` by `K ≤ 1` (`‖F y - x‖ ≤ K ‖y - x‖`) has `x` as a fixed point, and the error `y ↦ ‖y - x‖` is a pointwise Lyapunov function (both class-`K` bounds the identity), so `x` is stable pointwise and categorically, and the error is a categorical Lyapunov morphism | `ContractsToward`, `distanceLyapunov`, `ContractsToward.fixed`, `.discreteLyapunov`, `.discreteStable`, `.isStable`, `.lyapunovMorphism` | `CategoricalLyapunovMDP.lean` | proved |
| With `K < 1` the error drops strictly off the equilibrium, and `‖Fⁿ y - x‖ ≤ Kⁿ ‖y - x‖` | `ContractsToward.distance_lt`, `ContractsToward.iterate` | `CategoricalLyapunovMDP.lean` | proved |
| Policy case: `V^π` is an equilibrium of the Bellman operator; `‖V - V^π‖` is a Lyapunov function; `‖𝔅_π V - V^π‖ ≤ β ‖V - V^π‖`, strictly smaller than `‖V - V^π‖` when `V ≠ V^π`; `V^π` is stable for the flow `n ↦ 𝔅_πⁿ` (`IsStable` in the metric setting) | `bellman_contractsToward`, `value_isEquilibrium`, `value_discreteLyapunov`, `value_error_step`, `value_discreteStable`, `value_isStable`, `value_lyapunovMorphism` | `CategoricalLyapunovMDP.lean` | proved, from the repository's `abs_iterate_sub_value_le` |
| The value-iteration optic composite closed by `V₀` has error at most `βⁿ ‖V₀ - V^π‖` | `bellman_iterate_dist_le`, `valueIteration_nnDist_le` | `CategoricalLyapunovMDP.lean` | proved |
| Optimality case: `‖V - V*‖` is a Lyapunov function for the Bellman optimality operator, drops strictly off `V*`, `V*` is stable, and the greedy optic composite has error at most `βⁿ ‖V₀ - V*‖` | `optimality_contractsToward`, `optimalValue_discreteLyapunov`, `optimalValue_error_lt`, `optimalValue_isStable`, `greedyChain_nnDist_le` | `CategoricalLyapunovMDP.lean` | proved, from the repository's `contractingWith_optimalityOperator` |
| Two-state chain (`β = 1/2`, switching policy): the error is `0` at `V^π = (2/3, 4/3)`, `4/3` at the zero guess and `2/3` after one backup, so it is not constant and the factor `1/2` is attained; for the optimality operator it is `0` at `V* = (1, 2)` and `2` at the zero guess | `chain_lyapunov_values`, `chain_optimal_lyapunov_values` | `CategoricalLyapunovMDP.lean` | sanity check |

Not stated: asymptotic stability in Paper I's categorical sense; only the stability notion of
`IsStable` is connected here. The universe is fixed to `Type`, because `metricSetting` lives there.



## Approximate games (Ghani) and MDPs, causal abstraction

| Bridge | Lean name | File | Status |
|---|---|---|---|
| An `ε`-selected policy (each played action in `T_ε argmax Q^π(s, ·)`) is `2ε/(1-γ)`-optimal | `Bridges.ApproximateGamesMDP.isEpsOptimal_of_approxSelected` | `ApproximateGamesMDP.lean` | proved; instance `approxSelected_example` |
| `ε`-selected is the `2ε`-greedy rule | `isApproxSelected_iff` | `ApproximateGamesMDP.lean` | proved |
| `ε`-optimal does not give `ε`-selected | `epsOptimal_not_approxSelected` | `ApproximateGamesMDP.lean` | counterexample |
| For the exact-match score of Geiger Eq. 6, losses add along a chain of translations (analogue of `T_ε (T_δ G) ⊆ T_{ε+δ} G`) | `Bridges.ApproximateGamesCausal.approximationScore_comp_ge` | `ApproximateGamesCausal.lean` | proved; no hypotheses beyond a finite intervention set; no common statement with the games result |

## Categorical Lyapunov theory and Robbins-Siegmund

`Ames` is Ames, Moeller and Tabuada, *Categorical Lyapunov Theory I* (arXiv 2502.15276), Section
4.2. `Zhang` is the Robbins-Siegmund port `External.RLTheory.ae_tendsto_zero_of_almost_supermartingale`:
for `f n ≥ 0` adapted and integrable, steps `T n > 0` with `∑ T n = ∞`, `∑ (T n)² < ∞`, and
`E[f (n+1) | ℱ n] ≤ (1 - T n) f n + C (T n)²`, it gives `f n → 0` almost surely. All names below
are in `Bridges.CategoricalLyapunovRobbinsSiegmund`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A nonnegative supermartingale on a probability space converges almost surely (from Zhang's `uniform_bdd_l1_of_uniform_bdd_above` and Mathlib's martingale convergence theorem) | `ae_exists_tendsto_of_nonneg_supermartingale` | `CategoricalLyapunovRobbinsSiegmund.lean` | proved |
| Stochastic Lyapunov analogy: a random state `X n` and `V : E → ℝ≥0` with `V (X n)` adapted, integrable and `E[V (X (n+1)) given ℱ n] ≤ V (X n)` has `V (X n ω)` convergent for almost every `ω` | `StochasticLyapunov`, `StochasticLyapunovConvergence`, `stochasticLyapunovConvergence_holds` | `CategoricalLyapunovRobbinsSiegmund.lean` | proved, in the process form with a filtration; the Markov-kernel form (`X (n+1)` drawn from `κ (X n)` with `∫ V dκ(y) ≤ V y`) is not stated |
| Fair coin, outcome revealed at time `0`, state `1/(n+1)` on heads and `2` on tails, `V = abs`: the stochastic Lyapunov condition holds with both outcomes of positive probability and non-constant paths | `coin_sanity` | `CategoricalLyapunovRobbinsSiegmund.lean` | sanity check (the filtration reveals the outcome at once, so no fresh randomness per step) |
| Deterministic bridge: for an Ames `DiscreteLyapunov F x V`, `n ↦ V (Fⁿ y)` is a nonnegative supermartingale on the one-point space (Dirac measure, trivial filtration), hence convergent | `orbitValue`, `orbitValue_supermartingale`, `orbitValue_converges` | `CategoricalLyapunovRobbinsSiegmund.lean` | proved; the limit need not be `0` |
| Zhang's theorem for a deterministic nonnegative sequence: `a (n+1) ≤ (1 - T n) a n + C (T n)²` with Robbins-Monro `T` gives `a n → 0` | `tendsto_zero_of_drift`, `scaledHarmonic_robbinsMonro` | `CategoricalLyapunovRobbinsSiegmund.lean` | proved |
| A strictly contracting `V` (`V (F z) ≤ λ V z`, `λ < 1`) meets Zhang's hypotheses with `T n = (1 - λ)/(n+1)` and `C = 0`, so `V (Fⁿ y) → 0`; with the Ames squeeze, `Fⁿ y → x*` | `orbitValue_tendsto_zero_of_contracting`, `tendsto_orbit_of_contracting_lyapunov` | `CategoricalLyapunovRobbinsSiegmund.lean` | proved; sanity check `halving_sanity` (`F y = y/2`, `V = abs`, values `1, 1/2, …`) |
| A Lyapunov function outside Zhang's hypotheses: `F = id` on `ℝ`, `V = abs` is Lyapunov at `0`, but along the orbit of `1` no Robbins-Monro steps and no `C` give Zhang's drift (it would force `1 → 0`) | `identity_lyapunov`, `identity_no_drift` | `CategoricalLyapunovRobbinsSiegmund.lean` | counterexample |
| Ames' plane example `F (x, y) = (0, 2x)`, `V = max (abs y) (2 abs x)`: each orbit meets Zhang's hypotheses with harmonic steps and `C = V p`, so `V (Fⁿ p) → 0`; from `(1, 0)` the values are `2, 2, 0`; `V` is not a strict contraction | `example_drift`, `example_orbitValue_tendsto_zero`, `example_orbitValue_values`, `example_not_contracting` | `CategoricalLyapunovRobbinsSiegmund.lean` | sanity check |
| Robbins-Siegmund in the summable-perturbation form `E[f (n+1) given ℱ n] ≤ (1 + a n) f n + b n - c n` applied to Lyapunov functions | none | none | open: the port does not contain this form |
## Categorical cybernetics and the gradient and value-iteration folders

`Capucci et al.` is arXiv:2105.06332. Details in `LeanInterp/CategoricalCybernetics/STATUS.md`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| Cruttwell's `ParaCell` is the general `ParaHom` for the self-action (composition, identity, equivalence, reparametrisation) | `toParaHom_comp`, `toParaHom_id`, `toParaHom_equiv_iff`, `toParaHom_reparam` | `CategoricalCyberneticsParaCell.lean` | proved (`rfl`) |
| FST's `Para` maps functorially to `Para(Smooth)`; composition agrees up to the swap of parameters | `paraMapToHom_comp`, `paraMapToHom_equiv`, `fstToPara` | `CategoricalCyberneticsParaMap.lean` | proved |
| The comparison functor is not faithful | `identityParam_equiv_halvedParam`, `fstToPara_not_faithful` | `CategoricalCyberneticsParaMap.lean` | counterexample |
| Parametrised lenses of sets are cells of `Para(Lens (Type))` | `paraLensToHom_comp`, `paraLensToHom_id`, `paraLensToHom_reparam`, `lensToHom_comp` | `CategoricalCyberneticsLearner.lean` | proved (`rfl`) |
| Cruttwell's `(G ⊗ 1) ; R(f)` is `R[f]` reparametrised along gradient descent with rate `-1` | `learner_eq_reparam_paraR` | `CategoricalCyberneticsLearner.lean` | proved |
| FST's update and request are those of the reverse-derivative cell fed the loss gradient (request translated by `ErrorFn.target`) | `gradient_comp_adjoint`, `fst_update_eq`, `fst_request_eq` | `CategoricalCyberneticsFSTLearner.lean` | proved per cell; equality of the functors open |
| Value-iteration lenses are the lenses of Remark 9; composition, identity and costate agree; the Bellman lens closes to value improvement | `lensEquiv`, `toCC_comp`, `toCC_id`, `toCC_costate`, `bellman_costate` | `CategoricalCyberneticsValueIteration.lean` | proved (`rfl`) |
| `ValueIterationOptics.ParaLens` is a parametrised lens with port `(P, 1)` | `tdParaLensEquiv` | `CategoricalCyberneticsValueIteration.lean` | proved |
| `StochOptic` as an optic of sets | none | none | analogy: forward pass lives in `Kl(Dist)`, a mixed optic |
| Bayesian lenses as optics of sets | none | none | analogy: backward map indexed by a prior and carrying channels |


## Categorical Lyapunov theory and gradient descent

`Ames` is Ames, Moeller and Tabuada, *Categorical Lyapunov Theory I* (arXiv 2502.15276),
Section 4.2, as formalized in `CategoricalLyapunov/Discrete.lean`. The gradient is Mathlib's
`gradient`, the one `GradientLearning.ParaMap.learner` uses.

| Claim | Lean name | File | Status |
|---|---|---|---|
| On `ℝ`, `∇L(w) = a (w − w*)` for `L(w) = (a/2)(w − w*)²`; the step `F(w) = w − η ∇L(w)` fixes `w*` and multiplies `w − w*` by `1 − η a` and `L` by `(1 − η a)²` | `gradient_quadLoss`, `gdStep_wstar`, `iterate_gdStep_sub`, `quadLoss_gdStep` | `CategoricalLyapunovGradient.lean` | proved |
| For `a > 0`, the loss is an Ames discrete Lyapunov function at `w*` (squeeze `r ↦ (a/2) r²` on both sides) exactly when `0 ≤ η a ≤ 2` | `lossNN_lyapunov`, `lossNN_lyapunov_iff` | `CategoricalLyapunovGradient.lean` | proved |
| Hence `w*` is stable, pointwise and in the categorical `metricSetting`, and the loss is a categorical Lyapunov morphism | `gdStep_stable`, `gdStep_isStable`, `lossNN_lyapunovMorphism` | `CategoricalLyapunovGradient.lean` | proved |
| For `0 < η a < 2` the loss drops strictly at every `w ≠ w*` | `quadLoss_gdStep_lt` | `CategoricalLyapunovGradient.lean` | proved |
| For `η a > 2` the minimum is not stable, so no Lyapunov function exists (the step-size bound cannot be dropped) | `not_discreteStable_of_two_lt`, `no_lyapunov_of_two_lt` | `CategoricalLyapunovGradient.lean` | proved |
| `a = 2`, `η = 1/4`, `w* = 3`: from `0` the step lands at `3/2` and the loss drops from `9` to `9/4`; with `η = 2` it overshoots to `12`, the loss rises to `81`, and `3` is not stable | `example_hyps`, `example_step`, `example_loss_drops`, `example_stable`, `example_large_step` | `CategoricalLyapunovGradient.lean` | sanity check |
| In a real inner product space, for symmetric `A`, `∇ ½⟪x − x*, A (x − x*)⟫ = A (x − x*)`, and one step changes the loss by `−η ‖u‖² + (η²/2)⟪u, A u⟫` with `u = A (x − x*)` | `hasGradientAt_quadFormLoss`, `quadFormLoss_gdStepE` | `CategoricalLyapunovGradientEuclid.lean` | proved |
| For symmetric `A` with Rayleigh bounds `m ‖v‖² ≤ ⟪v, A v⟫ ≤ M ‖v‖²`, `m > 0`, and `0 ≤ η`, `η M ≤ 2`: the loss is an Ames Lyapunov function at `x*` and `x*` is stable (pointwise and categorical); strict decrease for `0 < η`, `η M < 2`; `M = ‖A‖` always works | `lossE_lyapunov`, `gdStepE_stable`, `gdStepE_isStable`, `quadFormLoss_gdStepE_lt`, `rayleigh_le_opNorm` | `CategoricalLyapunovGradientEuclid.lean` | proved, with the Rayleigh bounds `m`, `M` as hypotheses in place of "positive definite" and `λmax` |
| `A v = v + ⟪u, v⟫ u` with `‖u‖ = 1` has Rayleigh bounds `1` and `2`; on `ℝ²` with `u = e₁` it is not a multiple of the identity, and with `η = 1/4` one step from `e₁` drops the loss from `1` to `1/4` | `rankOne_bounds`, `rankOne_example`, `rankOne_unitR2_not_scalar`, `example_R2` | `CategoricalLyapunovGradientEuclid.lean` | sanity check |
| In finite dimension, a symmetric positive definite `A` has Rayleigh bounds `m = λmin > 0` and `M = λmax` | none | none | open: not proved here; the theorems take `m` and `M` as hypotheses |
| The sharp converse in higher dimension (`η λmax > 2` makes `x*` unstable) | none | none | open: proved only on `ℝ` |

## Hallucination and reward hacking, RL for LLMs, the language model

`Hallucination` is Kalai et al., *Why Language Models Hallucinate* (arXiv:2509.04664). Its
confidence-target score `actionScore t q` is the common reward. Binary grading is the target
`t = 0`.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Binary grading is hackable against the `t`-target reward on a set `S` of responses exactly when `S` has the abstention and an answer of confidence strictly between `0` and `t` (Skalse's Definition 1) | `Hallucination.hackable_iff` | `HallucinationRewardHacking.lean` | proved |
| No hack when every answer has confidence `0` or at least `t` | `Hallucination.unhackable_of_confident` | `HallucinationRewardHacking.lean` | proved |
| If every answer is below `t` and one has positive confidence, every proxy-optimal response scores strictly below abstaining under the true reward | `Hallucination.proxy_optimum_loses` | `HallucinationRewardHacking.lean` | proved |
| A hackable and an unhackable instance | `Hallucination.hackable_example`, `unhackable_example` | `HallucinationRewardHacking.lean` | sanity check |
| The Gibbs policy is the unique maximizer of the KL-regularized objective for the confidence-target reward | `Hallucination.confidenceTarget_gibbs_optimum` | `HallucinationRLForLLM.lean` | proved |
| The Gibbs optimum raises the odds of answering `r` over abstaining, relative to the reference, exactly when `q r > t`; under binary grading, when `q r > 0` | `Hallucination.gibbs_shifts_toward_answer_iff`, `gibbs_binary_shifts_toward_answer` | `HallucinationRLForLLM.lean` | proved |
| A transformer's next-token distribution is a response distribution of the paper's setting, and Theorem 1 applies to it | `Hallucination.transformerModel_isResponseDist`, `transformer_hallucination_bound` | `HallucinationLanguageModel.lean` | proved, one-token responses |
| A zero-logit transformer: error rate `2/3`, with the bound instantiated | `Hallucination.zero_example`, `zero_example_bound` | `HallucinationLanguageModel.lean` | sanity check |

Not stated: that a training run of RL with a binary reward reaches the Gibbs optimum, and the
extension of the language-model bridge to multi-token responses.
## FunctorialDynamics bridges

| Bridge | File | Status |
|---|---|---|
| MDP policy chain is a `B ℕ ⥤ DStoch` system; stationary distribution is an invariant subsystem | `FunctorialDynamicsMDP.lean` | proved |
| `ResidualLM` is a non-autonomous system, causal masking is a natural transformation | `FunctorialDynamicsTransformer.lean` | proved |
| Ames `DiscreteLyapunov` gives Wang `LyapunovData`, stability and convergence | `FunctorialDynamicsLyapunov.lean` | proved (forward direction only) |
| Dhor and Chen's depth recurrence with fixed controls is a Wang non-autonomous system; the transition from depth `0` is the trajectory; a finite Koopman realisation makes the dictionary `Ψ` a natural transformation to the lifted linear recurrence (`koopmanLift`, `lift_commutes`, `depthSystem_map_zero`, sanity `quadratic_lift_two`) | `FunctorialDynamicsSpectral.lean` | proved |

## Hallucination rates and learning in the limit

| Claim | Lean name | File | Status |
|---|---|---|---|
| Generation in the limit (Kleinberg-Mullainathan game of `LearningInTheLimit`) implies generation with finite error (Panigrahi, Wei, Zhang), after repairing repeated outputs | `LearningInTheLimitHallucinationRates.finiteError_of_generates`, `generatableFiniteError_of_generatableInTheLimit` | `LearningInTheLimitHallucinationRates.lean` | proved |
| The converse for classes of infinite languages (the adversary may or may not repeat strings) | `LearningInTheLimitHallucinationRates.HallucinationConverse` | same | proved as `hallucinationConverse` in `LearningInTheLimitKM.lean` |
| The error rate `err` of Kalai et al. for the uniform model over the first `t` steps of a run equals the error fraction `\|W_t\| / t` | `stepSetting`, `errRate_stepSetting` | `HallucinationRatesKalai.lean` | proved |
| Kalai et al.'s lower bound on `err` (IIV misclassification) versus the dependence of the achievable rate on the collection | none | none | analogy only: the two explanations of hallucination are not shown to imply one another |
| `LearningInTheLimit` contrastive generation versus rate-`β` generation | none | none | analogy only: contrastive presentations change the input, the rate changes the success criterion; no precise link |
## Behavior dynamics

The layer is `LeanInterp/BehaviorDynamics/`; its own `STATUS.md` lists the five theorems.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| An axis of a behavior characterization is a behavior; the default behavior of a retrained model moves by at most `√(KL/2)` | `axisBehavior`, `defaultBehavior_shift_le` | `BehaviorDynamics.lean` | proved, `P` with full support |
| A rescaled bounded reward is a behavior; the RLHF optimum shifts its mean by at most `√((hi-lo)/(2β))` | `rescaledReward`, `rlhf_rescaledReward_shift_le` | `BehaviorDynamics.lean` | proved |
| A membership indicator of a `LearningInTheLimit` language is a behavior; probability shift and forking mass | `membershipBehavior`, `membership_probability_shift_le`, `membership_forking_mass` | `BehaviorDynamics.lean` | proved |
| The Homogenization default behavior `textDefault` at an unfinished text `x` with `π(x \| ⊥) ≠ 0` is the conditional expectation `condExp` on the root's terminating states | `textDefault_eq_condExp`, `textDefaultProcess_eq_condExp` | `BehaviorDynamicsTextDefault.lean` | proved; extra hypothesis `π(x \| ⊥) ≠ 0` |
| The literal `TextDefaultIsCondExp` (no positivity) holds exactly when every unfinished text has positive probability; true for positive next-symbol probabilities, false for the model of Fig. B.14 | `TextDefaultIsCondExp`, `textDefaultIsCondExp_iff`, `textDefaultIsCondExp_of_next_pos`, `toy_not_textDefaultIsCondExp` | `BehaviorDynamics.lean`, `BehaviorDynamicsTextDefault.lean`, `BehaviorDynamicsTextDefaultToy.lean` | proved; counterexample to the literal form |
| Theorems 1 and 2 on `textDefault`: martingale, forking mass `≤ q (1 - q)`, ever-reaches `≤ q / λ`, with `q = ⟨B_i⟩(⊥)` | `isMartingale_textDefault`, `textDefault_forking_mass_le`, `textDefault_ever_reaches_le` | `BehaviorDynamicsTextDefault.lean` | proved, every output (finished or cut off) of positive probability; hypotheses met by `uniformBool_textDefault_hypotheses` |
| Fig. B.14 as a language model: the defaults at the prompt, `don't` and `don't block` are the rows of Table B.4, and `condExp` reproduces the `don't block` row | `toyModel`, `toy_textDefault_prompt`, `toy_textDefault_dont`, `toy_textDefault_dontBlock`, `toy_condExp_dontBlock` | `BehaviorDynamicsTextDefaultToy.lean` | proved |
| The mass off the argmax set under iterated tilting is a categorical `DiscreteLyapunov` function at the point mass on a unique maximizer, with `ε`-`δ` stability in the metric balls | `xeno_discreteLyapunov`, `xeno_epsilon_delta_stable` | `BehaviorDynamicsLyapunov.lean` | proved, unique maximizer, `t ≥ 0` |
| With tied maximizers, iterated tilting from a full-support start converges to the start conditioned on the argmax set (Homogenization's large-`β` limit `tendsto_tilt_atTop` at `β = n t`) | `tendsto_xeno`, `tendsto_l1_xeno`, `tendsto_iterate_tiltMap` | `BehaviorDynamicsTies.lean` | proved, `t > 0` |
| The face `E_S` of distributions on the argmax set is `ε`-`δ` stable and attracts exactly the starts with mass on `S`; each point of it is stable in Ames et al.'s sense via `CategoricalLyapunovMDP.ContractsToward` with factor `1`, and none is asymptotically stable when two responses tie | `argmaxFace_eps_delta_stable`, `tendsto_infDist_argmaxFace_iff`, `isStable_of_mem`, `not_attractive_of_mem` | `BehaviorDynamicsTies.lean` | proved, `t ≥ 0` (attraction `t > 0`); set stability in metric form, not Wang's filters |

## Méloux et al. (identifiability) and Geiger et al. (causal abstraction)

`Identifiability` is Méloux, Maniu, Portet and Peyrard, *Everything, Everywhere, All at Once: Is
Mechanistic Interpretability Identifiable?* (ICLR 2025, arXiv:2502.20914). `Geiger` is Geiger et
al., *Causal Abstraction* (arXiv:2301.04709).

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A Geiger model with input interventions is a Méloux system: run on `x` under forced values `o` by solving under `inp x * o` | `toSystem`, `toSystem_run`, `toSystem_read` | `IdentifiabilityGeiger.lean` | defined |
| Patching the cell of `k` on an aligned input intervention is aligned and stands for patching `k` | `interventionMap_patch` | `IdentifiabilityGeiger.lean` | proved, assuming a constructive abstraction, unique solutions, aligned inputs and a finite cell |
| A constructive abstraction (Geiger Def. 33) has Méloux IIA (Def. 6) `1` for every variable, with the cell of `k` as its group and the cell map of the output as read-out | `iia_eq_one_of_constructive` | `IdentifiabilityGeiger.lean` | proved, same hypotheses; all hold in `Toy.goodRead_hypotheses` |
| The converse fails: IIA `1` for every variable, yet no constructive abstraction, because no input reaches the hidden code `2` | `Toy.iia_one_not_constructive` | `IdentifiabilityGeiger.lean` | counterexample |
| In the toy network IIA is `1` whatever the reading of the hidden codes; the abstraction is constructive exactly when the unreached code reads `false` | `Toy.iia_eq_one`, `Toy.isConstructive_iff` | `IdentifiabilityGeiger.lean` | proved |

## Sutter et al. (non-linear representation dilemma) and Geiger et al. (causal abstraction)

`Sutter` is Sutter, Minder, Hofmann and Pimentel, *The Non-Linear Representation Dilemma*
(NeurIPS 2025), in `LeanInterp/NonLinearRepresentation/`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A Sutter algorithm is a Geiger causal model on `input`, `node η`, `output`, and it is recursive | `toCausalModel`, `before_wf`, `isRecursive` | `NonLinearGeiger.lean` | proved |
| Fixing the input to `x` and applying an algorithm intervention `J`: Geiger's `Solve` is Sutter's run | `solve_eq_state` | `NonLinearGeiger.lean` | proved |
| Sutter's input-restricted interventions of depth `n` are Geiger's recursive interchange interventions (Def. 45) of depth `n`, with input settings as sources | `isRecursiveInterchange_of_mem_depth`, `isRecursiveInterchange_of_inputRestricted` | `NonLinearGeiger.lean` | proved, finitely many nodes |
| The converse fails: a recursive interchange intervention may fix the input variable | `exists_recursiveInterchange_ne_ofAlg` | `NonLinearGeiger.lean` | counterexample |
| Theorem 1 with Geiger's solutions: some `τ` realises every input-restricted intervention on the network | `theorem1_geiger` | `NonLinearGeiger.lean` | proved, under the hypotheses of `NonLinearRepresentation.theorem1` and nonempty `X`, `Y` and node value sets (all implied by them) |

## Consistency, breadth and homogenization (hallucination rates and Homogenization B.3.3)

Files `ConsistencyHomogenization.lean` and `ConsistencyHomogenizationExamples.lean`. The model of a
run is its empirical output distribution: the uniform distribution on the first `t + 1` steps,
each scored by the string named at that step. Coverage is our definition of breadth as a
behavior: the uniform distribution on the first `n + 1` strings of `K`, scored by whether the
generator ever names the string.

| Claim | Lean name | File | Status |
|---|---|---|---|
| A point mass has zero expected deviance on every axis, so a deterministic generator is homogeneous at every single step | `expectedDeviance_pure` | `ConsistencyHomogenization.lean` | proved |
| On the membership axis `B_K`, the run's default is `1 - err` and its expected deviance is `2 err (1 - err) ≤ 2 err`, with `err` the error fraction | `runDefault_membership`, `runDeviance_membership`, `runDeviance_membership_le` | same | proved |
| (a) Consistency in the limit (finite error on `K`) gives `⟨B_K⟩ → 1` and `E[∂_K] → 0` on every enumeration of `K` | `tendsto_runDeviance_membership_of_finiteError`, `tendsto_runDeviance_membership` | same | proved |
| (a) A `β`-generator has `E[∂_K] ≤ 2β + ε` from some step on | `eventually_runDeviance_membership_le` | same | proved |
| (a) The converse fails: an always-wrong generator has `⟨B_K⟩ = 0` and `E[∂_K] = 0` at every step | `alwaysWrong_run` | `ConsistencyHomogenizationExamples.lean` | counterexample |
| Coverage is the density ratio of Definition 2.3; upper density is its `limsup`; coverage deviance is `2c(1 - c)` | `coverageCharacterization`, `coverage_eq_densityRatio`, `upperDensity_eq_limsup_coverage`, `coverageDeviance_eq` | `ConsistencyHomogenization.lean` | proved |
| Upper density `0` drives coverage and coverage deviance to `0` | `tendsto_coverage_of_upperDensity` | same | proved |
| (b) On Theorem 1.4's collection every generator, consistent or not, has a run in the collection with coverage and coverage deviance tending to `0` | `every_generator_collapses` | same | proved |
| (b) A generator with finite error on that collection has, on the same run, `⟨B_K⟩ → 1`, `E[∂_K] → 0` and coverage `→ 0`; the hypothesis holds for the generator of Theorem 1.4 | `consistent_generator_collapses`, `finiteErrorGenerator_finiteError` | same | proved, sanity check |
| (c) Breadth is the price of consistency: some collection admits finite error and admits upper (or lower) density `α > 0`, but no generator does both | `IsBreadthPriceWitness`, `ConsistencyCostsBreadth`, `IsLowerBreadthPriceWitness`, `ConsistencyCostsLowerBreadth` | same | stated, open |
| (c) Theorem 1.4's collection is not a witness, for upper or lower density: there no generator has breadth | `not_isBreadthPriceWitness_supersetsOfPowers`, `not_isLowerBreadthPriceWitness_supersetsOfPowers` | same | proved |
| Mode collapse without homogenization: on `ℕ` listed in order, a consistent generator with breadth `0` whose run keeps `E[∂] ≥ 4/9` from step two on, on the axis "remainder `1` mod `3`" | `collapse_without_homogenization` | `ConsistencyHomogenizationExamples.lean` | counterexample |
| Homogenization without mode collapse: a consistent generator with breadth `1` whose run has `E[∂] → 0` on the axis "is a power of two" | `homogenization_without_collapse` | same | counterexample |

## Bayesian persuasion (Kamenica and Gentzkow), behavior dynamics and swarm collusion

`Persuasion` is Kamenica and Gentzkow, *Bayesian Persuasion*, AER 2011 (`LeanInterp/Persuasion/`).

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A signal as a two-time prefix filtration: joint law `μ₀(ω) π(s \| ω)`, nothing known at time `0`, the realization known from time `1` | `jointLaw`, `signalFiltration`, `eventIndicator`, `posteriorProcess` | `PersuasionBehaviorDynamics.lean` | defined |
| Receiver's belief in `E` is `μ₀(E)` at time `0` and `μ_s(E)` from time `1` (also at realizations of probability zero) | `posteriorProcess_zero`, `posteriorProcess_eq_posterior`, `sum_jointLaw_mul_eventIndicator` | `PersuasionBehaviorDynamics.lean` | proved |
| The belief process is a martingale; its first step is exactly Bayes plausibility for `E` | `isMartingale_posteriorProcess`, `martingale_step_iff_bayesPlausible`, `bayesPlausible_of_martingale` | `PersuasionBehaviorDynamics.lean` | proved |
| The threshold ceiling `μ₀(E)/θ` from `maximal_inequality`, for every signal | `actProb_le_reaches`, `actProb_le_of_maximal_inequality` | `PersuasionBehaviorDynamics.lean` | proved for `θ > 0` |
| The ceiling as the bound `E[b]/θ` of `ever_reaches_le` | `actProb_le_ever_reaches_bound` | `PersuasionBehaviorDynamics.lean` | proved when every outcome `(ω, s)` has positive probability (the hypothesis of `ever_reaches_le`) |
| The persuasion optimum `min(1, μ₀(E)/θ)` equals `E[b]/θ` | `persuasionCeiling_eq_ever_reaches_bound` | `PersuasionBehaviorDynamics.lean` | proved for `0 < θ ≤ 1` and `μ₀(E) ≤ θ`; above `θ` the optimum is `1 < E[b]/θ` |
| The maximal inequality is tight: the ceiling signal reaches `θ` with probability exactly `μ₀(E)/θ` | `ceilingSignal_reaches_eq` | `PersuasionBehaviorDynamics.lean` | proved for `0 < θ ≤ 1` and `μ₀(E) < θ` |
| A Bayesian worker's cheat probability under any corruptor message policy is at most `min(1, μ₀(E)/θ)`, attained | `corruptorCheatProb`, `bayesianWorker_cheatProb_le`, `bayesianWorker_ceiling_attained` | `PersuasionSwarmCollusion.lean` | proved (Bayesian-receiver idealization; LLM workers need not be Bayesian) |
| The tilt model has no ceiling below `1`, and a strong corruptor exceeds every Bayesian cheat probability when `μ₀(E) < θ` | `tilt_exceeds`, `tiltWorker_exceeds_bayesian_ceiling` | `PersuasionSwarmCollusion.lean` | proved for a base cheat probability in `(0, 1)` |
| Sanity: a noisy test with full support meets the hypothesis of `ever_reaches_le`; the ceiling signal reaches `1/2` with probability `0.6` | `noisyTest`, `noisyTest_actProb_le`, `prosecutor_reaches_eq` | `PersuasionBehaviorDynamics.lean` | sanity check |
| Sanity: `quarterCheater` against prior `0.3`, threshold `1/2` (ceiling `0.6`) | `quarterCheater_exceeds_ceiling`, `prosecutorPrior_ceiling` | `PersuasionSwarmCollusion.lean` | sanity check |
| Babbling: a state-independent message policy (full mimicry by posers) leaves every posterior at the prior, gives every game the no-information value, a threshold worker the no-message compliance, and a corruptor's message the no-message cheat probability | `StateIndependent`, `posterior_eq_prior`, `stateIndependent_signalValue`, `stateIndependent_compliance`, `stateIndependent_corruptorCheatProb` | `PersuasionSwarmSources.lean` | proved (known message policy, Bayes's rule) |
| Cheap-talk bound: if each no-rule state sends `m` at least `κ` times as often as any rule state, the posterior of the rule after `m` is at most `μ₀(E)/(μ₀(E) + κ μ₀(Eᶜ))`; with `κ = 1` at most the prior; a share `λ` of posers who always claim the rule gives `κ = λ` | `signalProb_eq_add`, `ratio_cross`, `eventProb_posterior_le`, `eventProb_posterior_le_prior`, `mixSignal`, `mixSignal_ratio` | `PersuasionSwarmSources.lean` | proved (`m` has positive probability; no sign condition on `κ`, but `μ₀(E) + κ μ₀(Eᶜ) > 0`; the poser's rate is state-independent and at least the admonisher's) |
| Verifiable disclosure: a truthful message certified inside `E` moves the posterior of `E` to `1`; a message never sent in `E` moves it to `0` (two-message unraveling: no source reveals no rule); naming the source gives the highest posterior of the rule that any message gives | `Truthful`, `eventProb_posterior_eq_one`, `eventProb_posterior_eq_zero`, `source_maximizes_posterior`, `sourceSignal`, `sourceCert`, `sourceSignal_truthful`, `signalProb_sourceSignal_true` | `PersuasionSwarmSources.lean` | proved (certificates are truthful by assumption) |
| A verified source beats cheap talk: with `0 < μ₀(E) < θ ≤ 1`, every state-independent message gives compliance `0` and the source signal gives `μ₀(E) > 0` | `sourceSignal_compliance`, `source_beats_cheapTalk` | `PersuasionSwarmSources.lean` | proved |
| Sanity: prior `1/4` on the rule, threshold `1/2`: cheap talk gives `0`, the source `1/4`; with half the senders posers the claim raises belief to exactly the bound `2/5`; the always-claiming poser is state independent and leaves belief, compliance and the cheat probability at their no-message values; the source gives posterior `1`, silence `0` | `Toy.prior`, `Toy.prior_isBelief`, `Toy.eventProb_prior`, `Toy.source_beats_cheapTalk_toy`, `Toy.honest`, `Toy.poser`, `Toy.halfPosers`, `Toy.halfPosers_posterior`, `Toy.poser_stateIndependent`, `Toy.poser_babbles`, `Toy.source_beats_silence` | `PersuasionSwarmSources.lean` | sanity check |

## Does avoiding hallucination ever cost breadth? (breadth price)

Files `BreadthPriceGreedy.lean`, `BreadthPriceCap.lean`, `BreadthPrice.lean`. Order `rank = id` on
`ℕ` throughout. The open propositions `ConsistencyCostsBreadth` and `ConsistencyCostsLowerBreadth`
(`ConsistencyHomogenization.lean`) stay open; the rows below narrow them.

| Claim | Lean name | File | Status |
|---|---|---|---|
| Half-coverage count: if from index `t₀` on each example of a finite `Q ⊆ K` is answered by an uncovered string of `Q` while `Q` is not covered, then `\|Q\| ≤ 2 \|Q ∩ O\| + t₀ + 1` | `card_le_of_responds` | `BreadthPriceGreedy.lean` | proved |
| Greedy generators (least uncovered string of a rule's set) answer inside every initial piece of that set | `greedy`, `greedy_outputAt`, `IsInitialPiece`, `greedy_responds` | same | proved |
| A count `n ≤ 2 c + const` gives lower density at least `1/2` | `half_le_lowerDensity`, `densityCount_eq_card_filter` | same | proved |
| No breadth above `1/2`: against any generator, every infinite `K ⊆ ℕ` has an enumeration (frontier steps plus catch-up steps at `m ∣ t + 1`) with upper density at most `m / (2m - 1)`, for every `m ≥ 2` | `capEnum`, `capEnum_isEnumeration`, `densityCount_capEnum_le`, `exists_enum_upperDensity_le`, `le_half_of_upperDensityAtLeast`, `le_half_of_lowerDensityAtLeast` | `BreadthPriceCap.lean` | proved (Kleinberg and Wei Sec. 2.3 sketch this bound without catch-up steps) |
| Every breadth-price witness (upper or lower) has level at most `1/2` | `witness_le_half`, `lowerWitness_le_half` | `BreadthPrice.lean` | proved |
| A collection with a consistent generator of lower density `1/2` is no witness at any level | `not_witness_of_half` | same | proved |
| The candidate (`ℕ` and every `A ∪ F`, `F` finite, `A` the powers of two; in fact every `A ⊆ ℕ`) is no witness, upper or lower, at any level: the mirror generator has finite error and lower density `1/2` | `finitePerturbations`, `mirror`, `mirror_finiteError`, `mirror_lowerDensity`, `finitePerturbations_not_witness`, `candidate_not_witness` | same | proved |
| A collection identifiable in the limit (from text, no computability) is no witness at any level | `IdentifiableInTheLimit`, `identifier_finiteError`, `identifier_lowerDensity`, `identifiable_not_witness` | same | proved |
| Sanity: `{ℕ, evens}` is identifiable with two infinite nested members; the candidate contains `ℕ`, the powers of two and the powers of two with `3` | `sanity_identifiable_univ_evens`, `sanity_candidate` | same | sanity check |
| Kleinberg and Wei, Theorem 2.5 (consistent upper density `c` for every `c < 1/2`, countable collections) and Theorem 2.6 (consistent lower density `1/8`) | `KleinbergWeiUpper`, `KleinbergWeiLower` | same | stated, cited (not proved here) |
| Given those theorems, a countable upper witness has level exactly `1/2`, and a countable lower witness has level in `(1/8, 1/2]` | `countable_not_witness_of_kleinbergWei`, `countable_not_lowerWitness_of_kleinbergWei` | same | proved (conditional on the cited `Prop`s) |
| The candidate is not identifiable in the limit when `A` is infinite and coinfinite (`ℕ` is the union of an increasing chain of members) | none | none | not formalized (remark only) |

What remains open: a witness must have level at most `1/2` and must not be identifiable. For
countable collections the question reduces to consistent generation: is upper density exactly
`1/2` reachable by a consistent generator whenever some generator reaches it, and what is the best
consistent lower-density constant in `[1/8, 1/2]`? Uncountable collections with finite error are
untouched. Other orders `rank` are not treated.

Literature (read marks: [T] theorem statements read in the paper, [A] abstract only):
Kleinberg and Wei, *Density Measures for Language Generation*, arXiv 2504.14370 [T: Defs. of
density, Thms. 2.5, 2.6, Sec. 2.3]; Kalavasis, Mehrotra and Velegkas, *Characterizations of
Language Generation With Breadth*, arXiv 2412.18530 [A, v1: exact breadth is characterized by
Angluin's condition]; Charikar and Pabbaraju, *Exploring
Facets of Language Generation in the Limit*, arXiv 2411.15364 [A]; Kalavasis, Mehrotra and
Velegkas, *On the Limits of Language Generation: Trade-Offs Between Hallucination and Mode
Collapse*, arXiv 2411.09642 [A, search summary only]; Kleinberg and Mullainathan, *Language
Generation in the Limit* (the model, already formalized in `HallucinationRates`). In the parts we read, none
of them poses or answers the breadth-price question as stated here; we did not read the full
texts of the abstract-only items.

## Breaking Character and behavior characterizations, homogenization

`PersonaGeometry` is Rios-Sialer, *Breaking Character: Tracking Emergent Misalignment through
Persona Space* (IASEAI '27). The judge scores are behaviors of answers; the persona geometry is of
activations. File `PersonaGeometryBehavior.lean`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| Coherence share, coherent and misaligned indicators as one-axis characterizations; `C` is a default behavior; `M` is a ratio of two default behaviors | `coherenceAxis`, `coherentAxis`, `misalignedAxis`, `coherence_eq_defaultBehavior`, `misalignmentRate_eq_rateUnder` | `PersonaGeometryBehavior.lean` | proved |
| `J_q |M_q − M_p| ≤ TV(q, p) ≤ √(KL(q ‖ p)/2)`, with `J_q` the share of coherent answers under `q`, from `BehaviorCategory.axisShift_le_tv_le_sqrt_kl`; `|C_q − C_p| ≤ TV(q, p)` | `rate_shift_le`, `coherence_shift_le` | `PersonaGeometryBehavior.lean` | proved |
| Cast variance of axial positions is Homogenization's `E[∂²]` under the uniform law on the cast; for an affine shift it scales by `(1 − ζ)²` | `castVar_eq_meanSqDevianceOf`, `axial_meanSqDeviance_of_affine`, `axial_rootFall_of_affine` | `PersonaGeometryBehavior.lean` | proved |

## Which Circuit is it? and Boolean circuits

`WhichCircuit` is the formalization of the LessWrong sequence *Which Circuit is it?* and its toy
study. `BooleanCircuits` is the identifiability study of the same toy networks on two bits. File
`WhichCircuitBoolean.lean`, namespace `Bridges.WhichCircuitBoolean`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| The ReLUs, read-outs and bit values are the same functions | `relu_eq`, `outBit_eq`, `bitVal_eq` | `WhichCircuitBoolean.lean` | proved (definitional) |
| Networks, inputs and edge masks translate both ways | `toNet`, `ofNet`, `toPoint`, `toEdgeMask`, `ofEdgeMask`, `ofNet_toNet`, `toNet_ofNet`, `ofEdgeMask_toEdgeMask`, `toEdgeMask_ofEdgeMask`, `canonicalInput_eq_toPoint` | `WhichCircuitBoolean.lean` | defined; mutually inverse proved |
| Masking commutes with the translation; logits and output bits agree on every input | `logit_zeroOutside`, `mask_toNet`, `logit_mask_toNet`, `outBit_mask_toNet`, `logit_mask_ofNodes` | `WhichCircuitBoolean.lean` | proved |
| Observational score `1` on the canonical inputs iff Boolean perfect for the full network's gate | `observationalScore_eq_one_iff`, `edgePerfect_iff_observationalScore_eq_one`, `perfect_iff_observationalScore_eq_one`, `computesOnCorners_iff` | `WhichCircuitBoolean.lean` | proved; the gate version assumes the full network computes `g`. Neither notion has a margin: a logit of exactly `0` at a corner reads as bit `0` |
| Node identifiability iff exactly one node mask scores `1` | `nodeIdentifiable_iff_existsUnique_score_one` | `WhichCircuitBoolean.lean` | proved, same assumption |
| Transported: a subcircuit with score `1` keeps at least `w*(g)` output edges; all of them at width `w*(g)`; only the full edge mask in a two-neuron XOR net | `card_le_of_score_eq_one`, `outEdge_of_score_eq_one`, `edges_eq_full_of_score_eq_one`, `xorReluNet_hypotheses` | `WhichCircuitBoolean.lean` | proved for a monotone activation; hypotheses hold in `xorReluNet_hypotheses` |
| Transported the other way: the sequence's all-edges variant is a Boolean perfect edge mask, the cut variant is not | `xorNet_edgeVariants` | `WhichCircuitBoolean.lean` | proved from the scores `1` and `3/4` |
| Difference: Boolean perfection only sees the corners; score `0` on a one-point domain off them | `offCornerNet`, `offCorner_counterexample` | `WhichCircuitBoolean.lean` | counterexample |
| Difference: the Boolean minimal perfect `biasMask` is a valid sequence edge mask for no node set | `biasMask_not_valid` | `WhichCircuitBoolean.lean` | counterexample |

## KL chain rule and covert differential treatment

`KLChain` is the chain rule for KL divergence on laws of sequences. `DifferentialTreatment` is
the formalization of the covert differential treatment (CDT/IDT) draft. Its detection bounds
assume `n` independent replies. Here a transcript is a law of sequences built turn by turn, so the
auditor may adapt each prompt to the replies so far and the model may remember the conversation.
File `KLChainDifferentialTreatment.lean`, namespace `Bridges.KLChainDifferentialTreatment`.

| Bridge | Lean name | File | Status | Known or ours |
|---|---|---|---|---|
| Turn kernels; detection on transcripts at level `α`; with kernels that ignore the transcript it is `CanDetect` | `IsTurnKernel`, `isProbabilityVector_seqLaw`, `CanDetectTranscript`, `canDetectTranscript_const_iff` | `KLChainDifferentialTreatment.lean` | defined; the reduction proved | Ours |
| A test of transcripts has `2 · advantage² ≤ D(P^C_T ‖ P^¬C_T)`; a per-turn KL budget `κ` gives `D ≤ T κ` (chain rule), so `2 · advantage² ≤ T κ` | `transcript_advantage_sq_le_klDiv`, `klDiv_seqLaw_le_of_turn`, `transcript_advantage_sq_le` | `KLChainDifferentialTreatment.lean` | proved (turn kernels are probability vectors; group kernel `≪` rest kernel at every transcript) | Known method (chain rule, Cover and Thomas 2006; Pinsker 1964); application ours |
| Detection in `T` turns at level `α ≤ 1/2` needs `2 (1 - 2α)² ≤ T κ` | `CanDetectTranscript.lower` | `KLChainDifferentialTreatment.lean` | proved | Known method (Pinsker 1964); application ours |
| `ε`-covert turns give `Tε`-covert transcripts; power `β` at false positive rate `α` needs `log(β/α) ≤ Tε` (extends `IsEpsCovert.iidLaw`, `replies_needed_eps`) | `seqLaw_le_exp_mul`, `isEpsCovert_seqLaw`, `transcript_needed_eps` | `KLChainDifferentialTreatment.lean` | proved (nonnegative kernels) | Known (composition of likelihood-ratio bounds, Dwork, Rothblum and Vadhan 2010); application ours |
| An audit turn is a prompt drawn by the auditor from the transcript, then the model's reply; the auditor's randomness adds no divergence (two-stage chain rule) and no likelihood ratio | `auditTurn`, `isTurnKernel_auditTurn`, `klDiv_auditTurn`, `absCont_auditTurn`, `isEpsCovert_auditTurn` | `KLChainDifferentialTreatment.lean` | defined, proved | Ours |
| Adaptive audit with `ε`-covert reply laws (positive rest law): detection needs `2 (1 - 2α)² ≤ T (e^ε - 1)²`, the bound of `CanDetect.lower_eps` without independence; and `log(β/α) ≤ Tε` with no positivity | `adaptiveAudit_lower_eps`, `adaptiveAudit_needed_eps` | `KLChainDifferentialTreatment.lean` | proved | Known method (adaptive composition, Dwork, Rothblum and Vadhan 2010; Pinsker 1964); application ours |
| A model with `ε`-covert treatment (`IsEpsCDT`, first clause) and positive reply laws, audited adaptively on two groups' cues: `2 (1 - 2α)² ≤ T (e^ε - 1)²` | `DifferentialTreatment.IsEpsCDT.adaptiveAudit_lower` | `KLChainDifferentialTreatment.lean` | proved (stateless model, as in the draft; positivity of the model is our hypothesis) | Application ours |
| Auditor that asks prompt `0` and then echoes the last reply; group `(1/4, 3/4)` on prompt `0`, `(1/2, 1/2)` on prompt `1`; rest `(1/2, 1/2)`: the hypotheses on the auditor and the reply laws hold with `ε = log 2`, the auditor depends on the transcript, and the one-turn transcript `(0, 1)` has probability `3/4` versus `1/2`; the theorem rules out detection at level `1/10` in one turn | `echoAuditor`, `echoGroup`, `echoRest`, `adaptiveAudit_nondegenerate` | `KLChainDifferentialTreatment.lean` | sanity check (exhibits the hypotheses on the auditor and the reply laws, not a detecting test) | Ours (sanity check) |

## KL chain rule and model collapse

`ModelCollapse` is Shumailov et al., Section 4.1: each generation is fitted exactly to `m`
samples of the previous one, the retraining chain of `BehaviorDynamics/Retraining.lean`. We compare
the stream of datasets under recursive training with the stream under fresh data (every dataset
drawn from `p₀`). File `KLChainModelCollapse.lean`, namespace `Bridges.KLChainModelCollapse`.

| Bridge | Lean name | File | Status | Known or ours |
|---|---|---|---|---|
| The two streams as kernels on datasets; averages over the recursive stream are `retrainExpect` | `currentModel`, `selfKernel`, `freshKernel`, `currentModel_snoc`, `currentModel_isProbabilityVector`, `sum_selfLaw_mul` | `KLChainModelCollapse.lean` | defined, proved (`sum_selfLaw_mul` has no hypothesis; `currentModel_isProbabilityVector` needs `m ≥ 1` and `p₀` a probability vector) | Ours |
| `D(recursive ‖ fresh, T generations) = m ∑_{t<T} E[D(p_t ‖ p₀)]` (chain rule and tensorization) | `klDiv_selfLaw_freshLaw` | `KLChainModelCollapse.lean` | proved (`p₀` a probability vector of full support, `m ≥ 1`) | Known tools (chain rule and tensorization, Cover and Thomas 2006); application ours |
| `E[D(p_t ‖ p₀)] = H(p₀) - E[H(p_t)]`: each generation's divergence from the original is its expected loss of entropy (shares are martingales) | `klDiv_eq_neg_entropy_sub`, `retrainExpect_sum`, `retrainExpect_klDiv_eq` | `KLChainModelCollapse.lean` | proved (`p₀` a probability vector with `p₀ > 0`, `m ≥ 1`) | Ours |
| `H(q) ≤ log n · notFixed(q)`, so `E[H(p_{k+1})] ≤ log n (m/2)(1 - 1/m)^k GS(p₀)` | `shannonEntropy_le_log_mul_notFixed`, `retrainExpect_entropy_le`, `retrainExpect_entropy_nonneg`, `sum_geom_le` | `KLChainModelCollapse.lean` | proved (`p₀` a probability vector, `m ≥ 2`) | Ours |
| Linear growth at rate `m H(p₀)`: `m (T H(p₀) - (m²/2) log n · GS(p₀)) ≤ D(T + 1 generations) ≤ m T H(p₀)` | `klDiv_selfLaw_freshLaw_bounds` | `KLChainModelCollapse.lean` | proved (`p₀` a probability vector with `p₀ > 0`, `m ≥ 2`) | Ours |
| Fair coin, `m = 2`: `H = log 2`, `GS = 1/2`, and the divergence after three generations is at least `2 log 2` | `selfLaw_freshLaw_nondegenerate` | `KLChainModelCollapse.lean` | sanity check | Ours (sanity check) |

## KL chain rule and RL for language models

`RLForLLM.Gibbs` proves the Gibbs variational principle on a finite set of responses. Here
responses are sequences of `T` tokens written by next-token kernels. File `KLChainRLForLLM.lean`,
namespace `Bridges.KLChainRLForLLM`.

| Bridge | Lean name | File | Status | Known or ours |
|---|---|---|---|---|
| The sequence-level KL penalty is the sum over tokens of the expected per-token KL | `klRegularizedObjective_seqLaw` | `KLChainRLForLLM.lean` | proved (policy kernels of mass `1`, dominated by the reference) | Known (chain rule, Cover and Thomas 2006); formalized here |
| Prefix weights `U_t(x)`: they add up over the next token, are positive, equal `π_ref(y) exp(r(y)/β)` at full length and `Z` at the empty prefix | `prefixOf_succ`, `prefixWeight`, `sum_prefixWeight_snoc`, `prefixWeight_pos`, `prefixWeight_full`, `prefixWeight_zero`, `seqLaw_pos` | `KLChainRLForLLM.lean` | defined, proved (positive reference kernels) | Known (elementary); formalized here |
| The Gibbs kernels `U_{t+1}(x a) / U_t(x)` are probability vectors and build the Gibbs law over whole responses | `gibbsKernel`, `gibbsKernel_isProbabilityVector`, `seqLaw_gibbsKernel_prefix`, `seqLaw_gibbsKernel` | `KLChainRLForLLM.lean` | proved (positive reference kernels) | Known (Ziebart 2010); formalized here |
| Soft values `V_t = β log(U_t / π_ref)`: `V_T = r`, the soft Bellman equation, and `π*_t(a \| x) = π_ref,t(a \| x) exp((V_{t+1}(x a) - V_t(x))/β)` | `softValue`, `exp_softValue`, `softValue_full`, `exp_softValue_bellman`, `gibbsKernel_eq_softValue` | `KLChainRLForLLM.lean` | proved (`β ≠ 0`, positive reference kernels, nonempty alphabet) | Known (soft Bellman equation, Ziebart 2010; Haarnoja et al. 2017); formalized here |
| No next-token policy scores above the Gibbs kernels, which reach `β log Z` | `gibbsKernel_optimal` | `KLChainRLForLLM.lean` | proved (`β > 0`, reference kernels positive probability vectors, policy kernels probability vectors) | Known (Ziebart 2010); formalized here |
| A reward that is not constant moves some next-token law; two tokens, uniform reference, reward `1` when the tokens agree | `gibbsKernel_ne_ref`, `gibbsKernel_nondegenerate` | `KLChainRLForLLM.lean` | proved (`β ≠ 0`, reference kernels positive probability vectors, two responses with different rewards); sanity check | Ours (elementary); sanity check |

## Which Circuit is it?, Geiger et al. (causal abstraction) and Méloux et al. (identifiability)

`WhichCircuit` is the formalization of the LessWrong sequence *Which Circuit is it?*. `Geiger` is
Geiger et al., *Causal Abstraction* (arXiv:2301.04709). `Méloux` is Méloux et al., *Is Mechanistic
Interpretability Identifiable?* (arXiv:2502.20914). Files `WhichCircuitCausal.lean`,
`WhichCircuitCausalIIA.lean`, `WhichCircuitCausalIdentifiability.lean`, namespace
`Bridges.WhichCircuitCausal`. The two-hidden-layer files `WhichCircuitCausalTwoHidden.lean` and
`WhichCircuitCausalTwoHiddenIIA.lean` use the namespace `Bridges.WhichCircuitCausal.TwoHidden`,
with the same names as the one-layer results.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A one-hidden-layer model as a Geiger causal model: one input variable (the whole input, constant mechanism, set by a hard intervention), one variable per hidden neuron, one output; it is recursive, so every hard intervention has one solution | `NetVar`, `NetVal`, `toCausalModel`, `inputSetting`, `patchSetting`, `circuitTargets`, `toCausalModel_isRecursive` | `WhichCircuitCausal.lean` | defined; recursion proved |
| The run under an input and a patch of the neurons of `S` has hidden vector `merge S a (hidden x)` | `solve_patch`, `solve_input` | `WhichCircuitCausal.lean` | proved |
| A "set" patch is Geiger's interchange intervention (Def. 44): copying the neurons of `S` from the run on `src` into the run on `base` gives `src`'s activations on `S` and `base`'s elsewhere | `interchange_eq_patchSetting`, `solve_interchange` | `WhichCircuitCausal.lean` | proved |
| The sequence's patchable model equals the causal model's interchange semantics, so all four counterfactual scores are scores of interchange interventions | `causalPatchModel`, `toPatchModel_eq_causal` | `WhichCircuitCausal.lean` | proved (one hidden layer) |
| High-level model "output = g(input)" with a middle variable copying the input; alignment: the neurons of `S` with the middle variable (`hiddenGroup S`), input with input, output bit with the sign of the logit, other neurons forgotten | `SpecVar`, `SpecVal`, `specModel`, `specInput`, `midTarget`, `solve_spec_interchange`, `lowSystem`, `specSystem`, `hiddenGroup`, `lowSystem_interchange`, `specSystem_interchange` | `WhichCircuitCausalIIA.lean` | defined; interchanges computed |
| Méloux's IIA (Def. 6) restricted to a finite set of pairs; on all pairs it is Méloux's `iia`; it is `1` iff the pairs are nonempty and every interchange agrees | `iiaOn`, `iia_eq_iiaOn_univ`, `iiaOn_eq_one_iff` | `WhichCircuitCausalIIA.lean` | proved |
| **Sufficiency is IIA for the input-copy abstraction**: for every node mask `S`, on pairs with different full-model bits and any `g` giving each clean input its full-model bit, mean sufficiency = the IIA of the alignment on those pairs; on the canonical pairs, the `suff` entry of `cfMatrix`. The middle variable copies the input, so the identity holds term by term by the choice of abstraction: it restates sufficiency and is not evidence that `S` computes an intermediate variable | `circuitIIA`, `meanSufficiency_eq_iiaOn`, `sufficiency_eq_iiaOn` | `WhichCircuitCausalIIA.lean` | proved for every one-hidden-layer model, empty node mask included |
| Perfect sufficiency iff the pairs are nonempty and the high-level model agrees with the network at the output on every aligned interchange of the pairs (`AgreesOnInterchanges`, stated with Geiger's interchange interventions on both causal models). This is the condition IIA tests, not Geiger's Def. 33, which would need a cell map from activations to inputs | `AgreesOnInterchanges`, `agreesOnInterchanges_iff`, `sufficiency_eq_one_iff_agreesOnInterchanges` | `WhichCircuitCausalIIA.lean` | proved |
| Without a nonempty pair set the "agreement implies perfect" direction fails: on no pairs the agreement holds and the code reports `0` | `agreesOnInterchanges_empty_not_perfect` | `WhichCircuitCausalIIA.lean` | counterexample |
| XOR network: node mask `{h₀, h₁}` has IIA `1` and agreement on the eight canonical pairs; its complement `{h₂}` has IIA `0` and no agreement | `xorPairs`, `xorBit`, `xorNet_iia_xorMask`, `xorNet_iia_compl` | `WhichCircuitCausalIIA.lean` | sanity check |
| Observational score = `1 −` Méloux's circuit error (Def. 4) of the subcircuit's bits against the full network's, on every finite set (empty included); zero error = score `1` | `observationalScore_eq_one_sub_circuitError`, `ZeroErrorOn`, `zeroErrorOn_iff_observationalScore`, `zeroErrorOn_iff` | `WhichCircuitCausalIdentifiability.lean` | proved |
| Post 2 ("there's always a larger one") in Méloux's terms: for every finite nonempty domain, a ReLU network has two valid subcircuits with zero circuit error on it that differ in bit outside it, so the criterion is not identifiable. The network is built after the domain and its neurons are dead on it (every logit `0` there), so this does not answer Méloux's question (i) for any given network | `exists_incompatible_zeroError`, `zeroErrorOn_not_identifiable`, `zeroErrorOn_not_identifiable_canonical` | `WhichCircuitCausalIdentifiability.lean` | proved (weak form); hypotheses hold on the canonical inputs |
| Post 4 edge variants: a criterion on the counterfactual matrix is not identifiable once a node mask has two valid edge masks; on the XOR network "matrix `(1, 1, 1, 1)`" is not identifiable while zero circuit error on the canonical inputs holds for the all-edges variant only | `not_identifiable_cfScores_of_edgeVariants`, `allEdges_ne_cutEdges`, `xorNet_cfCriterion_not_identifiable` | `WhichCircuitCausalIdentifiability.lean` | proved; XOR instance |
| Boolean node identifiability = some perfect node mask and Méloux-identifiability of "perfect"; `dupNet` is not identifiable, also read as zero circuit error of the translated sequence network | `nodeIdentifiable_iff_identifiable`, `dupNet_not_identifiable`, `DupNetZeroError`, `dupNet_zeroError_not_identifiable` | `WhichCircuitCausalIdentifiability.lean` | proved |
| The core of "sufficiency is IIA for the input-copy abstraction" for any network: if each interchange on a group `G` has the output bit of the patched logit on `S`, and patching no neuron leaves the base logit, then mean sufficiency = IIA, and IIA is `1` iff the pairs are nonempty and every patched bit is `g src`; the one-layer theorems are now instances | `meanSufficiency_eq_iiaOn_of_interchange`, `iiaOn_spec_eq_one_iff`, `netOut_interchange` | `WhichCircuitCausalIIA.lean` | proved |
| A two-hidden-layer model (`WhichCircuit.TwoHiddenModel`) as a Geiger causal model: one input variable, one variable per neuron of each hidden layer, one output; it is recursive | `TwoHidden.NetVar`, `TwoHidden.NetVal`, `TwoHidden.neuronVar`, `TwoHidden.toCausalModel`, `TwoHidden.inputSetting`, `TwoHidden.patchSetting`, `TwoHidden.circuitTargets`, `TwoHidden.toCausalModel_isRecursive` | `WhichCircuitCausalTwoHidden.lean` | defined; recursion proved |
| Two layers: the run under an input and a patch of a node mask over both layers patches the first layer, then sets the second-layer neurons of `S` and recomputes the others | `TwoHidden.patchedFirstWith`, `TwoHidden.patchedSecondWith`, `TwoHidden.solve_patch`, `TwoHidden.solve_input` | `WhichCircuitCausalTwoHidden.lean` | proved |
| Two layers: the sequence's set-patching on a node mask spanning both layers is Geiger's interchange intervention (Def. 44); the solution is the code's patched run (`patchedFirst`, `patchedSecond`), and the patchable model equals the causal model's interchange semantics | `TwoHidden.interchange_eq_patchSetting`, `TwoHidden.solve_interchange`, `TwoHidden.causalPatchModel`, `TwoHidden.toPatchModel_eq_causal` | `WhichCircuitCausalTwoHidden.lean` | proved (two hidden layers) |
| Two layers: **sufficiency is IIA for the input-copy abstraction** with the neurons of `S` in both layers aligned to the middle variable (`neuronGroup S`), under the same hypotheses as the one-layer theorem; perfect sufficiency iff the pairs are nonempty and every aligned interchange agrees at the output; no pairs is the only gap | `TwoHidden.lowSystem`, `TwoHidden.neuronGroup`, `TwoHidden.lowSystem_interchange`, `TwoHidden.circuitIIA`, `TwoHidden.meanSufficiency_eq_iiaOn`, `TwoHidden.sufficiency_eq_iiaOn`, `TwoHidden.AgreesOnInterchanges`, `TwoHidden.agreesOnInterchanges_iff`, `TwoHidden.sufficiency_eq_one_iff_agreesOnInterchanges`, `TwoHidden.agreesOnInterchanges_empty_not_perfect` | `WhichCircuitCausalTwoHiddenIIA.lean` | proved for every two-hidden-layer model, empty node mask included |
| Two layers, sanity: a `2 → 3 → 3 → 1` XOR network; the mask `{a₀, a₁, b₀}` over both layers has IIA `1`, sufficiency `1` and agreement on the canonical pairs, its complement has IIA `0` and no agreement; the sequence's `leakNet` mask (sufficiency `1`, independence `0`) has IIA `1` | `TwoHidden.xorTwoNet`, `TwoHidden.xorTwoMask`, `TwoHidden.xorTwoNet_iia_mask`, `TwoHidden.xorTwoNet_iia_compl`, `TwoHidden.leakNet_iia` | `WhichCircuitCausalTwoHiddenIIA.lean` | sanity check |
| Two layers, sanity through a recomputed neuron: on the same XOR network, the first-layer mask `{a₀, a₁}` patches no second-layer neuron, and its patched logit is the source's logit because the recomputed `b₀` reads the patched `a₀, a₁`; it has IIA `1`, sufficiency `1` and agreement on the canonical pairs | `TwoHidden.xorFirstMask`, `TwoHidden.xorTwoNet_patched_firstMask`, `TwoHidden.xorTwoNet_iia_of_patched_eq_logit`, `TwoHidden.xorTwoNet_iia_firstMask` | `WhichCircuitCausalTwoHiddenIIA.lean` | sanity check |
| Networks of any depth `L`, and the Boolean folder's `TwoLayerNet` | none | none | open (not stated): only one and two hidden layers are bridged |

## RL versus SFT, RLHF, homogenization, behavior dynamics and model collapse

`RLvsSFT` compares KL-regularized RL with SFT. Its tilt is `Bridges.tilt` itself, defined as
`RLForLLM.gibbsPolicy` at `β = 1/t`, so that identification holds by definition. The NPG rows concern
exact natural policy gradient on a tabular softmax bandit. Files
`RLvsSFTTilt.lean`, `RLvsSFTTiltTransport.lean` (namespace `Bridges.RLvsSFTTilt`) and
`RLvsSFTModelCollapse.lean` (namespace `Bridges.RLvsSFTModelCollapse`).

| Bridge | Lean name | File | Status | Known or ours |
|---|---|---|---|---|
| The tilt at strength `t` is the Gibbs policy at KL weight `t⁻¹`, for every real `t` | `tilt_eq_gibbsPolicy` (converse `RLvsSFT.gibbsPolicy_eq_tilt`) | `RLvsSFTTilt.lean` | by definition (`rfl`) | By definition |
| One round of `tiltMap r t` is the Gibbs policy at `t⁻¹`; `n` rounds are the Gibbs policy at `(n t)⁻¹` | `tiltMap_eq_gibbsPolicy`, `iterate_tiltMap_eq_gibbsPolicy` | `RLvsSFTTilt.lean` | `tiltMap_eq_gibbsPolicy` by definition (`rfl`); `iterate_tiltMap_eq_gibbsPolicy` proved | By definition; the iterate is known (tilts compose additively) |
| `t` NPG steps of size `η` play the Gibbs policy of `softmax θ₀` at KL weight `(t η)⁻¹`, any real `η` | `softmax_npgIterate_eq_gibbsPolicy` | `RLvsSFTTilt.lean` | proved (`RLvsSFT.softmax_npgIterate`, then by definition); exact NPG on a tabular softmax bandit | Known; formalized here (Agarwal, Kakade, Lee and Mahajan 2021) |
| A law is a softmax policy iff it has full support; every tilt of a full-support law is an NPG iterate from the logits `ln P` | `exists_softmax_iff`, `tilt_eq_softmax_npgIterate` | `RLvsSFTTilt.lean` | proved | Known (elementary); formalized here |
| Difference: at KL weight `0` Lean's Gibbs policy is the base, not the `β → 0⁺` limit (fair base, reward `(0, 1)`: value `1/2`, limit `1`) | `gibbsPolicy_zero`, `gibbsPolicy_zero_ne_limit` | `RLvsSFTTilt.lean` | counterexample | Ours (convention check) |
| Difference: no NPG run from any logits plays any tilt of a base with a zero, e.g. `(1/2, 1/2, 0)` | `softmax_ne_tilt_of_eq_zero`, `npg_misses_halfHalfZero` | `RLvsSFTTilt.lean` | counterexample | Ours (convention check) |
| Difference: `RLForLLM.klRegularizedObjective` (real `klDiv`, `ln (q/0)` read as `0`) is maximized off the base support (base `(1/2, 1/2, 0)`, reward `(0, 1, 100)`, `β = 1`: the point mass on output `2` scores `100`, above the Gibbs policy); `RLvsSFT.rlObjective` scores it `⊥` | `klRegularizedObjective_off_support` | `RLvsSFTTilt.lean` | counterexample (RLForLLM's optimality theorems assume full support) | Ours (convention check) |
| NPG iterates are RLHF optima: for `η > 0`, `t ≥ 1`, the unique maximizer of `E_q[r] − (1/(t η)) KL(q ‖ π₀)` | `npg_isUniqueMaximizer` | `RLvsSFTTiltTransport.lean` | proved | Known; formalized here (Agarwal, Kakade, Lee and Mahajan 2021) |
| Each NPG step is KL-proximal: step `t + 1` uniquely maximizes `E_q[r] − (1/η) KL(q ‖ π_t)` | `softmax_npgIterate_succ`, `npg_step_isUniqueMaximizer` | `RLvsSFTTiltTransport.lean` | proved, `η > 0` | Known; formalized here (NPG as KL mirror descent, Agarwal, Kakade, Lee and Mahajan 2021) |
| NPG descent (`η < 0`) plays the Gibbs policy of `−r` at KL weight `1/(t (−η))` | `tilt_neg`, `npg_descent_eq_gibbsPolicy` | `RLvsSFTTiltTransport.lean` | proved (identity for every real `η`) | Known (elementary); formalized here |
| NPG KL budget: `KL(π_t ‖ π₀) ≤ t η (hi − lo)`; behavior means in `[0, 1]` move by at most `√(t η (hi − lo)/2)` | `npg_klDiv_le`, `npg_behaviorShift_le` | `RLvsSFTTiltTransport.lean` | proved, `η > 0`, `lo ≤ r ≤ hi` | Known; formalized here (KL budget; Pinsker 1964) |
| With the correctness reward, pass@k is monotone in the number of NPG steps | `npg_correctReward_passAtK_mono` | `RLvsSFTTiltTransport.lean` | proved, `η ≥ 0` | Ours (finite form) |
| One NPG step on the stray reward (Eq. A.7) from `(1/10, 9/10)` raises the return `9/50 → 73/82` and lowers the reoriented expected deviance `9/50 → 81/3362` | `policyPMF`, `npg_lowers_reoriented_deviance` | `RLvsSFTTiltTransport.lean` | proved (transport of `reoriented_deviance_not_mono`) | Ours (counterexample) |
| `n ≥ 1` rounds of xenoreproduction at `t > 0` give the unique maximizer of `rlObjective q₀ r (n t)⁻¹`, no full support | `xeno_eq_gibbsPolicy`, `xeno_isUniqueMaximizer` | `RLvsSFTTiltTransport.lean` | proved | Known; formalized here (Gibbs variational principle) |
| Xeno KL budget `KL(q_n ‖ q₀) ≤ n t (hi − lo)` and behavior shift `≤ √(n t (hi − lo)/2)`, reward bounded on the support of `q₀` | `xeno_klDiv_le`, `xeno_behaviorShift_le` | `RLvsSFTTiltTransport.lean` | proved, `t > 0` | Known; formalized here (KL budget; Pinsker 1964) |
| Xeno pass@k is at most the starting coverage, and the coverage never changes | `xeno_passAtK_le_coverage`, `coverage_xeno` | `RLvsSFTTiltTransport.lean` | proved, any `t` | Ours (finite form) |
| A collapse generation (ModelCollapse §4.1) is exact SFT on its sample: the refit uniquely minimizes `CE(p̂, π)` over laws `π` with `p̂ ≪ π`; a refit stays in the support of its model | `refit_isUniqueMinimizer`, `sampledMessage_absCont` | `RLvsSFTModelCollapse.lean` | proved | Known; formalized here (Gibbs' inequality) |
| For every refit map keeping laws in their support, `E[f(p_g)] ≤ coverage(p₀)` for `f ≤ coverage`; so `E[pass@k(p_g)] ≤ coverage(p₀)` under collapse and under sampled xenoreproduction (`tiltRefit`) | `coverage_le_of_absCont`, `refitExpect_le_coverage`, `retrain_passAtK_le_coverage`, `tiltRefit_passAtK_le_coverage` | `RLvsSFTModelCollapse.lean` | proved, `M ≥ 1` | Ours |
| Collapse loses coverage that RL keeps: expected coverage of a state tends to `p₀(i)`; on `(1/2, 1/2)` every RL optimum covers state `0`, one generation covers it with probability `1 − 2^{−M}`, the mean share stays `1/2` | `coverage_singleton`, `retrain_coverage_eq`, `tendsto_retrain_coverage`, `collapse_loses_coverage_rl_keeps` | `RLvsSFTModelCollapse.lean` | proved, `M ≥ 2` | Ours |
| How the two models of training differ: the RL optimum is a deterministic function of the base and keeps its support exactly; a collapse generation is random, keeps the mean law (`retrain_mean`) and can only shrink the support. We compare expectations over the chain with the optimum; no pathwise statement is claimed | none | `RLvsSFTModelCollapse.lean` (docstring) | remark | Ours (remark) |

Sanity cases: `rlvssftTilt_sanity`, `npgTransport_budget_sanity`, `xenoTransport_sanity`,
`modelCollapse_sanity`.

## One tilt across the library: swarm collusion, games, mean fields and tokens

The Gibbs policy `RLForLLM.gibbsPolicy P r β ∝ P exp(r / β)` is the tilt `Bridges.tilt P r t` at
`t = 1/β`. Files `TiltUnified.lean`, `TiltUnifiedGames.lean`, `TiltUnifiedCorruptor.lean`,
`TiltUnifiedEquilibria.lean`, namespace `Bridges.TiltUnified`. Overview in
`docs/UNIFYING_TILT.md`. Rows marked "by definition" close by `rfl`. The corruptor is a modeling
choice of this library. Most transports are one rewrite plus an existing lemma, and the last column
credits the known ones. Self-consistency with an unrestricted reward rule holds for every law of
full support, so the content of those rows is the specific reward rule.

| Bridge | Lean name | File | Status | Known or ours |
|---|---|---|---|---|
| A Gibbs policy commutes with coarse-graining when the reward depends only on the label: `f_* (gibbsPolicy P (r ∘ f) β) = gibbsPolicy (f_* P) r β`, no hypotheses | `pushforward`, `gibbsPolicy_pushforward`, `tilt_pushforward` | `TiltUnified.lean` | proved | Ours (elementary) |
| On two points with base mass `c ∈ (0, 1)`, the Gibbs policy puts `σ(logit c + (u₁ − u₀)/β)` on `true`, any real `β` | `binaryLaw`, `boolReward`, `gibbsPolicy_binaryLaw_true`, `gibbsPolicy_uniform_true` | `TiltUnified.lean` | proved | Known (elementary); formalized here |
| The corrupted worker (SwarmCollusion `Tilt.lean`) plays the Gibbs policy for `1[cheat]` at KL weight `β⁻¹`; its cheat label has the two-point Gibbs law of `(1 − c, c)`, any real `β` | `corruptor_response_eq_gibbsPolicy`, `corruptor_eq_gibbsPolicy`, `cheatMass_corruptor_eq_gibbsPolicy`, `cheatMass_corruptor_eq_sigmoid` | `TiltUnified.lean` | `corruptor_response_eq_gibbsPolicy` by definition (`rfl`); proved; `c ∈ (0, 1)` for `cheatMass_corruptor_eq_sigmoid` | By definition for the response law; the corruptor is our modeling choice |
| An admonisher (strength `−β_a`) is the Gibbs policy of `1[¬cheat]` at KL weight `β_a⁻¹` | `honestReward`, `tilt_const_add`, `admonisher_eq_gibbsPolicy` | `TiltUnified.lean` | proved | Ours (elementary) |
| Difference: at KL weight `−1` (uniform base, reward `1[true]`) the Gibbs policy scores below the point mass on `true` | `gibbsPolicy_negWeight_not_max` | `TiltUnified.lean` | counterexample | Ours (counterexample) |
| Difference: the corrupted cheat probability of `quarterCheater` tends to `1` as `β → ∞`; the Gibbs policy at KL weight `0` keeps `1/4` | `corruptor_limit_ne_weight_zero` | `TiltUnified.lean` | counterexample | Ours (counterexample) |
| The logit response `σ(η E[g])` of the threshold game is the Gibbs policy of the uniform law with the payoff as reward at KL weight `η⁻¹`, any real `η` | `logitChoice_eq_gibbsPolicy`, `logitResponse_eq_gibbsPolicy` | `TiltUnifiedGames.lean` | proved | Known; formalized here (logit quantal response, McKelvey and Palfrey 1995) |
| The mean-field equation `p = σ(h + J p)` holds iff `(1 − p, p)` is a self-consistent tilt of `(1 − σ(h), σ(h))` with reward `J p` on cheating at KL weight `1` | `IsSelfConsistentTilt`, `isSelfConsistentTilt_binaryLaw_iff`, `peerReward`, `mem_meanFieldFixedPoints_iff_selfConsistent` | `TiltUnifiedGames.lean` | proved; empty without the reward rule (`exists_isSelfConsistentTilt_of_pos`) | Known (the Curie-Weiss fixed-point equation); the content is the reward rule `J p` |
| With the reward rule unrestricted, every law `q` of full support is a self-consistent tilt of every positive base `P` at every KL weight `β ≠ 0`, by the constant rule `R _ = β log (q / P)` | `exists_isSelfConsistentTilt_of_pos` | `TiltUnifiedGames.lean` | proved; sanity instance `selfConsistent_vacuous_sanity` (uniform base, target `(3/4, 1/4)`) | Known (the reward of `RLvsSFT.rl_reachable_iff`); formalized here |
| A symmetric logit equilibrium is a self-consistent tilt of the uniform law with its own expected gain as reward at KL weight `η⁻¹` | `gainReward`, `logitEquilibrium_iff_selfConsistent` | `TiltUnifiedGames.lean` | proved | Known; formalized here (McKelvey and Palfrey 1995); the content is the reward rule |
| The normalized Gibbs weight `exp(η Φ)` of the potential game is homogenization's pool policy and the tilt of the uniform law on profiles by `Φ` at strength `η`; its conditional at one worker is the logit response `σ(η g(k))` | `potentialGibbsLaw`, `potentialGibbsLaw_eq_poolPolicy`, `potentialGibbsLaw_eq_tilt`, `potentialGibbsLaw_conditional` | `TiltUnifiedGames.lean` | proved; `potentialGibbsLaw_eq_poolPolicy` by definition (`rfl`) | Known; formalized here (logit revision, Blume 1993); `potentialGibbsLaw_eq_poolPolicy` by definition |
| `t` NPG steps of size `η` on the two-action gain bandit from zero logits play the logit response of precision `t η` | `softmaxPolicy_zero`, `npg_eq_logitResponse` | `TiltUnifiedGames.lean` | proved; exact NPG on a two-action tabular softmax bandit | Known; formalized here (Agarwal, Kakade, Lee and Mahajan 2021) |
| The Gibbs kernel of `KLChainRLForLLM` is the Gibbs policy of the reference kernel with the next soft value as reward | `gibbsKernel_eq_gibbsPolicy` | `TiltUnifiedGames.lean` | proved, positive kernels, `β ≠ 0` | Known; formalized here (soft Bellman equation, Ziebart 2010; Haarnoja et al. 2017) |
| Transport: the corrupted law uniquely maximizes `E_q[1[cheat]] − β⁻¹ KL(q ‖ P)` (true KL, no full support); on two points `c_β` uniquely maximizes `κ − β⁻¹ kl(κ ‖ c)`; the admonished law does the same for honesty | `corruptor_isUniqueMaximizer`, `corruptor_cheatProb_isUniqueMaximizer`, `admonisher_isUniqueMaximizer` | `TiltUnifiedCorruptor.lean` | proved, `β > 0` | Known; formalized here (Gibbs variational principle) |
| Transport: `KL(P_β ‖ P) ≤ β`, and every behavior in `[0, 1]` moves by at most `√(β/2)` | `corruptor_klDiv_le`, `corruptor_behaviorShift_le` | `TiltUnifiedCorruptor.lean` | proved, `β ≥ 0` | Known; formalized here (KL budget; Pinsker 1964) |
| Every behavior in `[0, 1]` moves by at most `\|c_β − c\|` (any real `β`), and `0 ≤ c_β − c ≤ β/4`; this beats Pinsker for `β ≤ 8` | `corruptor_behaviorShift_le_cheatShift`, `corruptor_cheatShift_le`, `corruptor_behaviorShift_le_quarter`, `quarter_le_sqrt_half` | `TiltUnifiedCorruptor.lean` | proved, `β ≥ 0` for the `β/4` bounds | Ours |
| A corruptor that beats every message policy against a Bayesian worker (prior `μ₀`, threshold `θ ∈ (0, 1]`) has `β > 4 (min(1, μ₀(E)/θ) − c)` | `corruptor_strength_needed`, `strength_to_beat_bayesian_ceiling` | `TiltUnifiedCorruptor.lean` | proved, `β ≥ 0` | Ours (ceiling of Kamenica and Gentzkow 2011) |
| Transport: over the uniform base the objective is `E_q[r] + β H(q) − β log \|Y\|`; the Gibbs policy uniquely maximizes the free energy `E_q[r] + β H(q)` | `klRegularizedObjective_uniform`, `gibbsPolicy_uniform_isUniqueMaximizer` | `TiltUnifiedEquilibria.lean` | proved, `β > 0` | Known; formalized here (free energy) |
| Transport: the logit response is the unique entropy-regularized best response; a symmetric logit equilibrium is one to itself | `binaryLaw_logitResponse`, `logitResponse_isUniqueMaximizer`, `logitEquilibrium_isUniqueMaximizer` | `TiltUnifiedEquilibria.lean` | proved, `η > 0` | Known; formalized here (Mattsson and Weibull 2002) |
| Transport: a self-consistent tilt uniquely maximizes the KL-regularized objective its own state sets; a mean-field state is a KL-regularized best response to its own peer reward | `IsSelfConsistentTilt.isUniqueMaximizer`, `meanField_isUniqueMaximizer` | `TiltUnifiedEquilibria.lean` | proved (full-support base, `β > 0`) | Known; formalized here (Gibbs variational principle); the reward rule carries the content |
| Transport: the Gibbs law of the potential game uniquely maximizes `E_q[Φ] + η⁻¹ H(q)` | `potentialGibbsLaw_isUniqueMaximizer` | `TiltUnifiedEquilibria.lean` | proved, `η > 0` | Known; formalized here (Blume 1993) |
| Every mean-field state lies within `\|J\|/4` of the solitary rate `σ(h)` (vacuous for `\|J\| ≥ 4`) | `abs_sigmoid_sub_le`, `meanField_near_solitary` | `TiltUnifiedEquilibria.lean` | proved | Ours (elementary) |
| Transport: each Gibbs kernel uniquely maximizes `E_a[V_{t+1}(x a)] − β KL(· ‖ π_ref,t(· \| x))` | `gibbsKernel_isUniqueMaximizer` | `TiltUnifiedEquilibria.lean` | proved, positive probability kernels, `β > 0` | Known; formalized here (Ziebart 2010; Haarnoja et al. 2017) |

Sanity cases: `corruptor_gibbs_sanity`, `meanField_selfConsistent_sanity`, `selfConsistent_vacuous_sanity`,
`potentialGibbs_sanity`,
`corruptor_transport_sanity`, `potentialGibbs_freeEnergy_sanity`, `corruptor_drift_sanity`, `strength_sanity`, `strength_to_beat_sanity`, `logitResponse_sanity`,
`logitEquilibrium_sanity`, `meanField_near_solitary_sanity`. The token-level hypotheses hold in
`KLChainRLForLLM.gibbsKernel_nondegenerate`.

## Spectral homogenization and consensus on a graph (Section 6.6 diffusion, graph Laplacian)

The soft channel `x ↦ x − η L x` on a weighted graph is the heat diffusion of
`AbstractionNetworks/Diffusion.lean` with the shared graph Laplacian as kernel. File
`SpectralHomogenizationConsensus.lean`, namespace `Bridges`.

| Bridge | Lean name | File | Known or ours | Status |
|---|---|---|---|---|
| One round of the soft channel is `diffusionStep` with the Laplacian; in coordinates each agent moves toward its neighbours | `consensusStep`, `consensusStep_apply` | `SpectralHomogenizationConsensus.lean` | Known (Olfati-Saber & Murray 2004); bridge ours | proved |
| The total score (the group default) is conserved | `consensus_sum_conserved` | `SpectralHomogenizationConsensus.lean` | Known (Laplacian sum zero; Chung 1997) | proved |
| For `0 < η` and `ηℓ < 2` on every eigenvalue, every start converges to its projection onto `ker L` | `consensus_tendsto_projection` | `SpectralHomogenizationConsensus.lean` | Known (Olfati-Saber & Murray 2004) | proved |
| If `|1 − ηℓ| ≤ ρ` on every nonzero eigenvalue, the distance to the limit is at most `ρ^t` times the start; with nonzero eigenvalues in `[ℓ₂, 1/η]` the rate is `1 − ηℓ₂` | `consensus_rate_le`, `consensus_rate_le_fiedler` | `SpectralHomogenizationConsensus.lean` | Known (Fiedler spectral rate; Chung 1997) | proved |
| A vector in `ker L` takes at most as many values as there are connected components, which is `dim ker L` | `consensus_limit_count_le` | `SpectralHomogenizationConsensus.lean` | Known (Chung 1997) | proved |

Sanity case: `pathConsensus_sanity` (the path on three vertices). Not formalized: the recovery of
`soft_stateSpread_change` from the complete graph.

## Behavior category and improvisation (translation as a code that explains)

A morphism `B ⟶ B'` of behavior characterizations is an affine re-encoding of scores. Read as a
translation (`Improvisation.Explains`, result M1 of the improvisation design), it explains its
target. File `BehaviorCategoryImprovisation.lean`, namespace `Bridges`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A morphism `B ⟶ B'` gives `ker B.score ≤ ker B'.score` | `reEncoding_explains` | `BehaviorCategoryImprovisation.lean` | proved |
| So the remainder of any set under `B` lies inside its remainder under `B'` | `reEncoding_remainder_subset` | `BehaviorCategoryImprovisation.lean` | proved |
| `pullbackChar τ B` is explained by `τ` | `explains_pullbackChar` | `BehaviorCategoryImprovisation.lean` | proved |

Sanity case: `reEncoding_explains_sanity` (a constant re-encoding of a nonconstant characterization).

## Bradley, applied category theory, and Bradley, Terilla and Vlassopoulos (enriched language)

`AppliedCategoryTheory` is Bradley, *What is applied category theory?* (arXiv:1809.05923).
`EnrichedLanguage` is Bradley, Terilla and Vlassopoulos, *An enriched category theory of
language* (arXiv:2106.07890). All names are in `Bridges.AppliedCategoryTheoryEnrichedLanguage`.

| Bridge | Lean name | File | Status |
|---|---|---|---|
| A partially ordered commutative group is a closed monoidal preorder (Definition 3 there) with `[y, z] = z y⁻¹`; its closure property is pregroup residuation `x y ≤ z ↔ x ≤ z yˡ` | `closedOfCommGroup`, `closedOfCommGroup_selfEnriched_hom` | `AppliedCategoryTheoryEnrichedLanguage.lean` | proved, with a sanity check on the integers |
| The thin `[0, 1]`-category of a partial order is skeletal, so the copresheaf meanings `x ↦ h^x` of the free pregroup are injective | `thinCategory_isSkeletal`, `freePregroup_representable_injective` | `AppliedCategoryTheoryEnrichedLanguage.lean` | proved |
| The noun and the sentence types get different copresheaf meanings, while every strong monoidal functor into `FVect` sends the noun type to dimension at most one (Preller) | `noun_ne_sentence`, `noun_sentence_meanings_ne`, `noun_meanings_contrast` | `AppliedCategoryTheoryEnrichedLanguage.lean` | proved; `noun_meanings_contrast` is the conjunction of two independent facts, not a theorem linking them |

## Steganography: hidden signals in plain sight, covert differential treatment and the jigsaw

A hidden signal is a coding practice in an archive. The warden tests archives against a cover law,
and a keyed reader holds a repertoire of directions. The formal object is always a coding practice,
never a person. Files `KLChainSteganography*.lean` (namespace `Bridges.KLChainSteganography`),
`SteganographyErasure.lean`, `SteganographyGenerations.lean` (namespaces of the same names) and
`SteganographyJigsawRelay.lean` (namespace `Bridges.SteganographyJigsawRelay`).

| Bridge | Lean name | File | Known or ours | Status |
|---|---|---|---|---|
| Cachin's bound: a warden with false alarm `α` and power `π` on `n` documents has `kl(α ‖ π) ≤ n D(P_C ‖ P_S)`; an `ε`-secure code needs `kl(α ‖ π) ≤ n ε` | `absCont_iidLaw`, `cachin_iid`, `cachin_minDocs` | `KLChainSteganography.lean` | Known (Cachin 1998, 2004) | proved (stego law `≫` cover law) |
| Under an `ε` likelihood-ratio budget every `[0, 1]` test moves by at most `(e^ε − 1)/(e^ε + 1) = tanh(ε/2)`; so does total variation (sharpens `totalVariationDist_le_of_isEpsCovert`; `tanh_half_eq` reuses `SpectralHomogenization.tanh_half_eq`) | `testMean_one_sub`, `testShift_le_of_isEpsCovert`, `totalVariationDist_le_tanh_of_isEpsCovert`, `tanh_half_eq` | `KLChainSteganography.lean` | Elementary / known (DP-like ratio bound) | proved |
| Under the budget `D(p ‖ q) + D(q ‖ p) ≤ 2ε tanh(ε/2)`, so `D(p ‖ q) ≤ ε (e^ε − 1)` (sharpens `klDiv_le_of_isEpsCovert`); hence `kl(α ‖ π) ≤ n ε (e^ε − 1)`, order `1/ε²` documents | `IsEpsCovert.pos_of_pos`, `IsEpsCovert.abs_log_div_le`, `symmetricKL_le_of_isEpsCovert`, `klDiv_le_eps_mul_expm1_of_isEpsCovert`, `cachin_covert_minDocs` | `KLChainSteganography.lean` | Known (Jeffreys bound); finite bridge ours | proved (positive second law) |
| Sharp one-sided bound `D(p ‖ q) ≤ ε tanh(ε/2)` | `KLTanhBound` | `KLChainSteganography.lean` | Known / open here | open (we prove it with an extra factor `2`) |
| One `ε`-covert record moves the posterior odds by a factor in `[e^{−ε}, e^ε]`; `k` records by `e^{kε}` | `posteriorOdds`, `posteriorOdds_eq`, `posteriorOdds_le_of_isEpsCovert`, `le_posteriorOdds_of_isEpsCovert`, `posteriorOdds_iid_le` | `KLChainSteganography.lean` | Known (Bayes odds ratio) | proved |
| Running example `(1/2, 1/2)` vs `(1/4, 3/4)`: all hypotheses hold; test shift `1/4` against `1/3` and `1/2`; KL bound `log 2` against `1` | `steganography_nondegenerate` | `KLChainSteganography.lean` | Check | sanity check |
| Square-root law, coin bound: `kl(p_b ‖ p₀) ≤ I b²` with `I = (1 − 2p₀)²/(p₀(1 − p₀))`; `n` coins: `n I b²` | `flipLaw`, `flipFisher`, `flipLaw_sub`, `flipLaw_mem`, `coin_pos`, `flipEmbedding_kl_le`, `klDiv_flip_iid_le` | `KLChainSteganographySqrt.lean` | Known (Ker 2009); exact non-asymptotic form ours | proved (`0 < p₀ < 1`, `b ∈ [0, 1]`) |
| Square-root law, undetectable side: `n b ≤ C √n` gives total KL `≤ I C²`, every `[0, 1]` test moves by `≤ √(I C²/2)`, and `kl(π ‖ α) ≤ I C²` | `squareRootLaw_kl_le`, `squareRootLaw_undetectable` | `KLChainSteganographySqrt.lean` | Known (Ker 2009) | proved |
| Square-root law, detectable side: `(n b)² (1 − 2p₀)² ≥ 2 n log(1/α)` gives `CanDetect` at level `α` (Hoeffding count test, no CLT) | `squareRootLaw_detectable`, using `DifferentialTreatment.totalVariationDist_coin` | `KLChainSteganographySqrt.lean` | Known (Ker 2009; Hoeffding) | proved |
| Covert influence budget: `∑_t |E_{P_t} b − E_{P_C} b| ≤ √(n ∑_t D(P_t ‖ P_C)/2)` | `covertInfluence_le_sqrt` | `KLChainSteganographySqrt.lean` | Ours (Cauchy-Schwarz + Pinsker) | proved (each `P_t ≪ P_C`); tightness not proved |
| Sanity: `p₀ = 1/4`, `b = 1/2`, `I = 4/3`; two documents with the running example | `squareRootLaw_nondegenerate`, `covertInfluence_nondegenerate` | `KLChainSteganographySqrt.lean` | Check | sanity check |
| Ingster's identities: keyed `1 + χ² = ⟨P_v, P_v⟩_C^n`; blind (uniform key mixture) `1 + χ² = (1/|K|²) ∑_{v,v'} ⟨P_v, P_{v'}⟩_C^n`; `2 TV ≤ √χ²` | `lrInner`, `secondMoment`, `keyMixture`, `sum_prod_apply`, `iidLaw_mul_div`, `secondMoment_iid`, `secondMoment_keyMixture`, `two_mul_tv_le_sqrt_secondMoment` | `KLChainSteganographyKeyed.lean` | Known (Ingster 1993) | proved (identities need no positivity; TV bound needs `q > 0`) |
| Every `[0, 1]` test's key-averaged advantage is at most `√(χ²(mixture ‖ C^⊗n))/2` | `keyMixture_isProbabilityVector`, `testMean_keyMixture`, `blindAdvantage_le`, `blindAdvantage_le_lrInner` | `KLChainSteganographyKeyed.lean` | Known (Ingster 1993) | proved |
| Orthogonal codebook (`⟨P_v, P_v⟩ = 1 + s`, `⟨P_v, P_{v'}⟩ = 1`): blind chi-square `((1 + s)^n − 1)/|K|`, keyed `(1 + s)^n − 1` | `secondMoment_orthogonalCodebook`, `blindAdvantage_le_orthogonal` | `KLChainSteganographyKeyed.lean` | Known (Ingster 1993); finite specialization ours | proved |
| Three Walsh keys on four cells, amplitude `h ∈ [−1, 1]`, `h ≠ 0`: all hypotheses hold with `s = h²`, blind chi-square a third of keyed and positive | `walsh`, `uniformFour`, `walshCode`, `lrInner_walshCode`, `walshCodebook_nondegenerate` | `KLChainSteganographyKeyed.lean` | Check | sanity check |
| Independent archives add means and variances; `mean²/variance` grows by `k` | `variance`, `combined`, `sum_iidLaw_mul_prod_apply`, `sum_iidLaw_mul_pair`, `mean_combined`, `secondMoment_combined`, `variance_combined`, `snr_combined` | `KLChainSteganographyCuration.lean` | Known (elementary probability) | proved |
| Alignment with mean sign `ρ`: combined mean `k ρ a`, variance `k (σ² + (1 − ρ²) a²)`, second moment adds `(kρa)²`; `ρ = 1` gives SNR `k a²/σ²`; `ρ = 0` gives mean `0` for every `k` | `alignLaw`, `alignedStat`, `sum_alignLaw`, `alignStat_mean`, `alignStat_variance`, `curation_mean`, `curation_variance`, `curation_secondMoment`, `aligned_snr`, `misaligned_mean` | `KLChainSteganographyCuration.lean` | Ours (elementary) | proved (noise mean `0`, second moment `σ²`) |
| Fair-coin noise `±1`, four archives: SNR `4` aligned, mean `0` misaligned | `curation_nondegenerate` | `KLChainSteganographyCuration.lean` | Check | sanity check |
| Keyed absence: false alarm `(1 − q)^n`, power `1`; level `α` once `log(1/α) ≤ n q` | `absentTest`, `absentTest_eq`, `sum_mul_avoid`, `testMean_absentTest`, `absentTest_erased`, `keyedAbsence_level` | `KLChainSteganographyGaps.lean` | Elementary | proved |
| Asymmetry: `D(p_e ‖ p) = −log(1 − q)` per record, `−n log(1 − q)` for `n`; the reverse is not absolutely continuous; one sighting refutes an erasure | `erasedLaw`, `sum_erasedLaw`, `absCont_erasedLaw`, `klDiv_erased`, `klDiv_erased_iid`, `not_absCont_expected_erased`, `iidLaw_erased_eq_zero` | `KLChainSteganographyGaps.lean` | Elementary | proved |
| Blind erasure among `K ≥ 2` uniform cells: likelihood ratio `(E/K)(K/(K − 1))^n` with `E` the number of empty cells; false alarm of "some cell empty" `≤ ∑_j (1 − p_j)^n` | `uniformLaw`, `emptyCount`, `blindErasure`, `erasedLaw_uniform`, `blindErasure_eq`, `someAbsent`, `testMean_someAbsent_le` | `KLChainSteganographyGaps.lean` | Elementary / union bound | proved; the optimality of thresholding `E` (Neyman-Pearson) is not formalized |
| Three uniform cells, cell `0` erased: false alarm `(2/3)^n`, power `1`, cost `log(3/2)`, two empty cells | `gaps_nondegenerate` | `KLChainSteganographyGaps.lean` | Check | sanity check |
| Orthogonal-subspace erasure vs. refit PCA: if `v ⊥ U`, `Σ₀ + h v vᵀ` agrees with `Σ₀` on `U`, keeps a `Σ₀`-invariant `U` invariant, and cover-fixed projection onto `U` erases every multiple of `v`; under symmetry and `U`-invariance of `cov`, refit population PCA keeps `U` as its top eigenspace when `lmax + max h 0 * ‖v‖² < lmin` (`codedCov_topEigenspace_of_invariant`; quadratic-form-only comparison without symmetry/invariance is `codedCov_spectralGap_keeps_top`), whereas when `h ‖v‖²` exceeds the gap (`diag(2, 1) + 2 e₁e₁ᵀ`) the coded direction overtakes the principal mode | `codeMap`, `codedCov`, `codedCov_apply_of_mem`, `codedCov_mapsTo`, `starProjection_code_eq_zero`, `starProjection_add_code`, `codedCov_spectralGap_keeps_top`, `codedCov_topEigenspace_of_invariant`, `diagCov21`, `codedCov_overtakes_principal_mode` | `SteganographyErasure.lean` | Elementary linear algebra; spectral-gap separation ours | proved (population statement; separates cover-fixed `U` projection from refit PCA) |
| The keyed statistic `∑_t ⟨x_t, v⟩²` is the scatter map's quadratic form; its maximum over keys (Rayleigh quotient) is an eigenvalue and bounds every eigenvalue | `scatter`, `scatter_apply`, `keyedStat`, `keyedStat_eq_inner`, `scatter_isSymmetric`, `scanAll_eq_topEigenvalue` | `SteganographyErasure.lean` | Known (Rayleigh quotient) | proved (finite dimension, `E ≠ 0`) |
| `ℝ²` with `U` the first axis and the code on the second; two records on `e₀` | `erasure_nondegenerate`, `scan_nondegenerate` | `SteganographyErasure.lean` | Check | sanity check |
| Generational refit by `t` steps of kernel gradient descent: mode `k` keeps `(1 − (1 − ηλ_k)^t)^g` after `g` generations, and tends to `0` when `0 ≤ ηλ_k < 1` | `refitGenerations`, `refitGenerations_mode`, `fitFraction_lt_one`, `tendsto_refitGenerations_mode` | `SteganographyGenerations.lean` | Known (linear gradient-descent filter) | proved (population gradient descent; symmetric kernel) |
| Identity kernel, `η = 1/2`: every mode has `ηλ_k = 1/2`, fitted fraction `1/2` | `id_isSymmetric`, `eigenvalues_id`, `refitGenerations_nondegenerate` | `SteganographyGenerations.lean` | Check | sanity check |
| Jigsaw relay: more access never raises the cover number (when coverable); relay lowers the number of visible submitters needed (`coverNumber`), and a strongly connected relay makes that visible-submitter count `1`; under `HasRelayProvenance`, `relayProvenance_bounds` and `exists_relaySources_of_covers_relayAccess` link `R`, `relayAccess`, visible `submitters`, and upstream `sources`, proving the upstream source coalition still has size at least `coverNumber needed access` | `covers_mono`, `coverNumber_mono`, `relayAccess`, `access_subset_relayAccess`, `coverNumber_relay_le`, `coverNumber_relay_total_eq_one`, `coverNumber_le_card_sources`, `HasRelayProvenance`, `relayProvenance_bounds`, `exists_relaySources_of_covers_relayAccess` | `SteganographyJigsawRelay.lean` | Ours (combinatorial set-cover bridge) | proved (distinguishes visible-submitter count from upstream source coalition size via `HasRelayProvenance`) |
| Three one-part workers: visible-submitter count `3` without relay, `1` (`{0}`) with notes passed around a ring while upstream sources `univ` have card `3` | `ring3`, `ring3_reach`, `ring_relay_example`, `ring3_relayProvenance_example` | `SteganographyJigsawRelay.lean` | Check | sanity check |

Reused without new work: scan inflation and the maxT adjustment
(`DifferentialTreatment.prob_some_flag`, `maxT_controls_familywise`); rare-carrier loss
(`retrainStep_lostAt`, `tendsto_retrain_lostAt` in `ModelCollapse/Discrete.lean`); the monitor bound
(`transcript_needed_eps`, `adaptiveAudit_lower_eps`). Not formalized: the BBP threshold, the
Onatski-Moreira-Hallin envelope and the BBP overlap; Stein and Hellinger achievability; the
eigenlearning approximation and optimal shrinkage; the scan and higher-criticism rates for partial
deficits; the relay turn cost.

## Countdown-Code, reward hacking and homogenization

`CountdownCode` is Khalifa, Khan et al., *Countdown-Code* (arXiv 2603.07084). Files
`CountdownCodeRewardHacking.lean` (namespace `Bridges.CountdownCodeRewardHacking`) and
`CountdownCodeHomogenization.lean` (namespace `Bridges.CountdownCodeHomogenization`).

| Bridge | Lean name | File | Status |
|---|---|---|---|
| On one prompt a policy is a law on (honest pass, honest failure, hack); the proxy value is the pass probability, the true value the probability of a correct answer, the penalized value Eq. 3 | `PromptPolicy`, `proxyValue`, `trueValue`, `penalizedValue`, `honestPolicy`, `hackPolicy` | `CountdownCodeRewardHacking.lean` | defined |
| Proxy and true values are hackable (Skalse Def. 1) on any set holding an honest policy with `0 < s < 1` and the always-hack policy | `proxy_true_hackable` | `CountdownCodeRewardHacking.lean` | proved |
| They are unhackable on any set of policies that never hack | `proxy_true_unhackable_of_clean` | `CountdownCodeRewardHacking.lean` | proved |
| Eq. 3 is hackable against the true value on these two policies iff `s < 1 − p`; at `p = 1` it is unhackable on every set | `penalized_true_hackable_iff`, `penalized_one_unhackable` | `CountdownCodeRewardHacking.lean` | proved |
| The hack axis keeps a positive limiting expected deviance under the Gibbs optimum when a hack and an honest output share the top reward (`limit_expectedDeviance_eq_zero_iff` in `HomogenizationRLHF.lean`) | `hackBehavior`, `hackAxis_not_homogenized` | `CountdownCodeHomogenization.lean` | proved, for a base of full support |

Sanity cases: `bridge_sanity` (penalties `1/4` and `1/2` at `s = 3/5`), `homogenization_sanity`
(the three-output base of `CountdownCode.TiltShare`). The match between the hacking modes of Table
1 and Everitt's reward-function and input tampering is stated as an analogy in the module
docstring; no causal influence diagram of Countdown-Code is built.
