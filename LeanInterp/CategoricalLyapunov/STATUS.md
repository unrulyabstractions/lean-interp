# Status: Categorical Lyapunov theory

Papers: Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv:2502.15276v2, "Paper I") and Ames, Mattenet, Moeller, *Categorical Lyapunov Theory II:
Stability of Systems* (arXiv:2505.22968v1, "Paper II"). No `sorry`, no new axiom.

**Encoding.** Everything is stated for morphisms of a Mathlib `CartesianMonoidalCategory`, with
the time monoid a Mathlib `MonObj`. Paper I's 2-cell `g₁ ⇒ g₂` is the number inequality
`g₁ ≥ g₂`; we write every comparison in the direction `≤` of the order on `X ⟶ R`, so
"positive" is `0 ≤ d`. Points are morphisms `𝟙_ C ⟶ E`; generalized points are `A ⟶ E`.

| Item | Lean name | File | Status |
|---|---|---|---|
| Posetal object (P1 Def. 3) | `PosetalObject` | `Posetal.lean` | defined |
| Class K morphism, inverse, identity, composition (P1 Def. 7, Lemma 2) | `ClassK`, `ClassK.symm`, `ClassK.id`, `ClassK.comp` | `Posetal.lean` | proved |
| Setting for stability, axioms S0 to S4 (P1 Def. 4) | `StabilitySetting` | `Setting.lean` | defined |
| Norm (P1 Def. 5); Lemma 1 positivity, point separation | `StabilitySetting.norm`, `norm_nonneg`, `norm_eq_zero_iff` | `Setting.lean` | proved |
| Positive definite (P1 Def. 8); Lemma 3 | `StabilitySetting.PosDef`, `PosDef.nonneg`, `PosDef.eq_of_eq_zero` | `Setting.lean` | proved |
| Flow, equilibrium, stability (P1 Defs. 9 to 11) | `Flow`, `Flow.IsEquilibrium`, `IsStable` | `Stability.lean` | defined |
| Proposition 1: weakly contracting flows are stable | `weakly_contracting_stable` | `Stability.lean` | proved |
| Lyapunov morphism (P1 Def. 13) | `StabilitySetting.LyapunovMorphism` | `Stability.lean` | defined |
| **Theorem 1**, Lyapunov morphism implies stability | `LyapunovMorphism.isStable` | `Stability.lean` | proved |
| A Lyapunov morphism forces `x*` to be an equilibrium (not in the paper) | `LyapunovMorphism.isEquilibrium` | `Stability.lean` | proved |
| Local suprema (P1 Defs. 14 to 16) | `LocalSuprema` | `Converse.lean` | defined |
| **Theorem 2**, converse: stable implies a Lyapunov morphism exists | `exists_lyapunov` | `Converse.lean` | proved |
| `ℝ≥0` is posetal; order isomorphisms of `ℝ≥0` are the class K morphisms (P1 Sec. 4.1) | `TypeSetting.nnrealPosetal`, `classKOfOrderIso`, `classKToOrderIso` | `TypeSetting.lean` | proved |
| Setting for stability of a metric space in `Type` (P1 Sec. 4.1, S0 to S4) | `TypeSetting.metricSetting` | `TypeSetting.lean` | defined |
| `ℝ≥0` has local suprema commuting with whiskering (P1 Sec. 4.1) | `TypeSetting.nnrealLocalSuprema` | `TypeSetting.lean` | proved |
| Discrete flow `Fᵏ`; categorical stability equals the pointwise statement | `TypeSetting.discreteFlow`, `discrete_isStable_iff` | `Discrete.lean` | proved |
| Categorical Lyapunov morphism equals the pointwise Lyapunov function with `V (F x) ≤ V x` | `TypeSetting.discrete_lyapunov_iff` | `Discrete.lean` | proved |
| Lemma 5: stable implies `ε`-`δ` stable | `TypeSetting.eps_delta_of_stable` | `Discrete.lean` | proved |
| **Proposition 2**, discrete-time Lyapunov theorem, with the class K squeeze for positive definite | `TypeSetting.discreteStable_iff_exists_lyapunov` | `Discrete.lean` | proved |
| Sanity: `F (x, y) = (0, 2x)` on `ℝ²` has `V = max |y| (2|x|)` as Lyapunov function, the origin is stable, the norm is not decrescent | `example_lyapunov`, `example_stable`, `example_norm_not_decrescent` | `DiscreteExample.lean` | sanity check |
