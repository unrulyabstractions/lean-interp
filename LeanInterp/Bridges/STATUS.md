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
| A constructive abstraction (Def. 33) is exactly an alignment whose interpretation `(τ^π, ω^π)` is strict | `isConstructiveAbstraction_iff_isStrict` | `WanderingsGeiger.lean` | proved, assuming two values per low-level variable (as `isConstructiveAbstraction_iff` does) |
| Under the discrete metric, the observational residual `r_o` (Wanderings Eq. 6.7) is `0` exactly when Eq. 3 holds on the domain of `ω`, and `1` exactly when it fails somewhere | `discreteMetric`, `geigerObservationalResidual_eq_zero_iff`, `geigerObservationalResidual_eq_one_iff` | `WanderingsGeiger.lean` | proved |
| A strict and a non-strict instance on a one-variable model | `Toy.strict_example`, `Toy.not_strict_example` | `WanderingsGeiger.lean` | sanity check |
| Interchange interventions (Geiger Def. 44, Sec. 2.5) as Wanderings edits (Eq. 6.10): an arm reruns each low-level run with the patch (`rerun`); cases are base inputs; `𝘐𝒲 = 𝘐𝕐 = τ`; distances compare outputs (`outputMetric`, the 0/1 metric behind IIA) | `rerun`, `baseRuns`, `translatedRuns`, `translation`, `interchangeArm`, `interchangeStudy`, `outputMetric` | `WanderingsGeigerInterchange.lean` | defined |
| Geiger's output match is `1` exactly when the output distance is `0` | `outputMetric_dist_eq_zero_iff` | `WanderingsGeigerInterchange.lean` | proved |
| An interchange arm has defect residual `r_δ = 0` (Eqs. 6.19, 6.20) exactly when every patched run matches the high-level run on the outputs | `interchangeArm_residual_eq_zero_iff` | `WanderingsGeigerInterchange.lean` | proved, assuming the rerun reads each base input back (`hreadL`) and the proxy edit reaches the compared high-level run (`hhigh`) |
| The interchange study is `0`-interventionally faithful (Eq. 6.25, max statistic) exactly when every (base, patch) pair matches | `interchangeStudy_faithful_iff` | `WanderingsGeigerInterchange.lean` | proved, same assumptions |
| Expected output match of Eq. 6 is `1` exactly when the study is `0`-interventionally faithful | `approximationScore_eq_one_iff_faithful` | `WanderingsGeigerInterchange.lean` | proved, for a distribution with full support on (base, patch) pairs |
| IIA (Def. 48) `= 1` exactly when the interchange study has zero defect | `iia_eq_one_iff_faithful` | `WanderingsGeigerInterchange.lean` | proved, same assumptions, with the proxy edit reaching `Solve(H_{ω^π(base ∘ patch)})` |
| A rerun of the high-level model meets the proxy hypothesis when `τ` translates base runs to the right high-level input | `rerun_high_of_translates` | `WanderingsGeigerInterchange.lean` | proved |
| Activation patching (Sec. 3.4) as an arm: zero defect exactly when every patched run matches | `activationPatchArm_residual_eq_zero_iff` | `WanderingsGeigerInterchange.lean` | proved |
| Non-degenerate instance: two colliders `F`, `G` with base inputs `X := x` and patch `Z := 1`; every hypothesis holds, faithfulness is `∀ x, F x 1 = G x 1`, both outcomes occur, and IIA under the identity alignment and a uniform distribution is `1` exactly then | `identityAlignment`, `Collider.hypotheses_hold`, `Collider.faithful_iff`, `Collider.faithful_examples`, `Collider.iia_example` | `WanderingsGeigerInterchange.lean` | proved (sanity check of the hypotheses) |
| Exact match and output match are `1` minus a 0/1 distance | `exactMetric`, `exactMatch_eq_one_sub`, `outputMatch_eq_one_sub` | `WanderingsGeigerApprox.lean` | proved |
| Named interventions as a study: arm `i` edits every state to the run under `realize i` / `target i`; its defect residual is the distance inside Geiger's Eq. 6 | `interventionStudy`, `interventionStudy_residual`, `studyResiduals` | `WanderingsGeigerApprox.lean` | defined; residual proved (for a nonempty set of cases) |
| Geiger's score (Eq. 6, expectation) is `1 - E_P[r_δ]` for any similarity that is `1` minus a distance bounded by `1` | `approximationScore_eq_one_sub_expectation` | `WanderingsGeigerApprox.lean` | proved |
| Under the uniform distribution on finitely many interventions, the score is `1 -` Wanderings' mean statistic (Eq. 6.25, `T = mean`) | `approximationScore_uniform_eq` | `WanderingsGeigerApprox.lean` | proved |
| `η`-approximate transformation (Def. 41) iff `(1 - η)`-interventionally faithful under the mean (Wanderings Eq. 6.25) | `isApproximateTransformation_iff_faithful_mean` | `WanderingsGeigerApprox.lean` | proved, for `η ≤ 1` and the uniform distribution |
| `ε`-interventional faithfulness under the max gives a `(1 - ε)`-approximate transformation for every distribution | `approximationScore_ge_of_faithful_max` | `WanderingsGeigerApprox.lean` | proved, for finite `ε` |
| `ε`-causal faithfulness (Wanderings, `IsCausallyFaithful`, max interventional statistic) gives a `(1 - ε)`-approximate transformation | `IsCausallyFaithful.isApproximateTransformation` | `WanderingsGeigerApprox.lean` | proved (it uses the interventional part only); hypotheses shown to hold in `Toy.causallyFaithful_example` |
| The max bound has no converse: two interventions, one matching, give score `1/2` and mean `1/2` but max residual `1` | `Toy.max_differs` | `WanderingsGeigerApprox.lean` | counterexample |
| Wanderings' ablation (Fig. 10) on Geiger's ablation study (§3.5): runs as states, the ablation edit, the component metric, the defect `r_δ` | `ablationEdit`, `runState`, `componentMetric`, `ablationDefect`, `ablationDefectAt`, `ablationDefect_eq` | `WanderingsGeigerAblation.lean` | defined; `r_δ = sup_x` defect at `x` proved via `CircuitTracing.ablation_defect_eq` |
| Geiger's collider bit `Z` on the ablated run is `1` iff the Wanderings defect at that input is nonzero | `ablatedBit_eq` | `WanderingsGeigerAblation.lean` | proved, assuming both runs read the input back |
| Collider Eq. 3 on an ablated input iff defect `1` there and the expected output | `collider_correspond_ablated_iff_defect` | `WanderingsGeigerAblation.lean` | proved, assuming unique solutions and inputs read back |
| A collider abstraction on every ablated input forces `r_δ = 1`; `r_δ = 0` breaks it on every input | `ablationDefect_eq_one_of_correspond`, `not_correspond_of_ablationDefect_eq_zero` | `WanderingsGeigerAblation.lean` | proved, same hypotheses |
| The converse fails: an ablation that moves the component on one input only has `r_δ = 1` and breaks the collider abstraction on the other input | `Example.defect_one_but_not_abstraction` | `WanderingsGeigerAblation.lean` | counterexample (meets every hypothesis of `collider_correspond_ablated_iff_defect`) |
