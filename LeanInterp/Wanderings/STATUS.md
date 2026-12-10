# Status: Rios-Sialer, *Category-Theoretic Wanderings into Interpretability*, sections 5 to 7

Work in progress. Section 6 has landed; Section 7 and the appendix land next. A full table follows when done.

| Paper | Lean name | Status |
|---|---|---|
| §5 understandability `Und_x(𝔼)` | `Understandability` | defined |
| Eq. 5.1 | `Understandability.IsImprovementFor` | defined |
| "no absolute ordering" | `Understandability.not_absolute` | proved |
| Figure 6, `𝔼 = (𝕄, 𝕏, 𝕐)` | `Explanation` | defined |
| `ℤ = 𝕄 ∘ 𝕏` | `Explanation.prediction` | defined |
| precision and resolution pairs | `Explanation.PrecisionPair`, `Explanation.ResolutionPair` | defined |
| precision pair + triangles gives `Δ ⊣ Σ` | `Explanation.PrecisionPair.toAdjunction` | proved |
| iso unit and counit give `𝒴 ≃ 𝒵` | `Explanation.PrecisionPair.toEquivalence` | proved |
| Eq. 5.2 | `Explanation.InfiniteFidelity`, `.equivalence`, `.analysis_bijective` | proved |
| Eq. 5.3 | `Explanation.IdealPrediction`, `Explanation.ofMechanism` | proved |
| Eqs. 5.4, 5.5 | `Explanation.diagram` | defined |
| Eq. 5.6 | `sandwichWhisker` | defined |
| Figure 7, Eq. 5.7 | `Interpretation` | defined |
| Eq. 5.8 | `Interpretation.inducedPredictionTransport` | defined |
| Eq. 5.9 | `MechanismInterpretation`, `Interpretation.mechanismPart` | defined |
| Eq. 5.12 | `GeneratorTransformation`, `Interpretation.toGeneratorTransformation` | proved |
| Eq. 5.13 | `Interpretation.predictionGap`, `IdealInterpretation.Coherent` | defined |
| Eq. 5.16 | `BasicInterpretation`, `IdealInterpretation.coherent_iff_basicApproximation` | proved |
| Eq. 5.17 | `Interpretation.PerfectTransport.toNatTrans` | proved |
| footnote 32 | `InterpretationExtendsToOplax` | stated, open |
