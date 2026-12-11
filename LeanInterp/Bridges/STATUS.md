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
