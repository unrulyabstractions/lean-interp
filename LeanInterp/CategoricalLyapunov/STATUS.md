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
| Prop. 3 direction used in practice: `V̇ = V' · f ≤ 0` implies `V (ϕ_t x) ≤ V x` | `TypeSetting.antitone_comp_flow` | `Classical.lean` | proved |
| Sanity: flow of `ẋ = -x`, `V = x²`, origin stable by Theorem 1, flow and `V` not trivial | `expFlow`, `sqV_decrescent`, `expFlow_lyapunov`, `expFlow_stable`, `expFlow_nondegenerate` | `ContinuousExample.lean` | sanity check |
| Prop. 3 converse direction (flow condition implies vector field condition), Prop. 4 (Kalman filter), Section 5 (enriched categories, `LMet`, power sets), Props. 4 and 5 | none | none | not formalized (outside the requested core) |

## Paper II

Paper II's setting for dynamic stability uses Mathlib's `Endofunctor.Coalgebra` for systems.

| Item | Lean name | File | Status |
|---|---|---|---|
| Minimal setting for dynamic stability, axioms D0 to D4 (P2 Def. 4.1) | `DynamicSetting` | `Coalgebra.lean` | defined |
| Trajectory flow (P2 Def. 4.3), pointwise order (Def. 4.4) | `IsTrajectoryFlow`, `PointwiseOrder` | `Coalgebra.lean` | defined |
| **Theorem 4.5**, Lyapunov theorem on trajectories (minimal setting) | `DynamicSetting.lyapunov_of_dynamics` | `Coalgebra.lean` | proved |
| Monoidal setting, axioms D5, D6, D4' (P2 Def. 5.1) | `MonoidalDynamicSetting` | `MonoidalSetting.lean` | defined |
| System `L_A`, solution (P2 Defs. 5.7, 5.9), derivative (Def. 6.1) | `MonoidalDynamicSetting.L`, `IsSolution`, `derivative` | `MonoidalSetting.lean` | defined |
| **Theorem 5.10**, Lyapunov theorem for systems (monoidal setting) | `MonoidalDynamicSetting.lyapunov_of_system` | `MonoidalSetting.lean` | proved |
| A solution flow has derivative `f` (P2 remark after Lemma 6.9) | `derivative_eq_of_isSolution` | `MonoidalSetting.lean` | proved |
| `T`-complete system (P2 Def. 6.2) | `MonoidalDynamicSetting.IsComplete` | `ConverseSystems.lean` | defined |
| Converse setting, axioms D7 to D9 (P2 Def. 7.1) | `ConverseSetting` | `ConverseSystems.lean` | defined |
| D8 gives `1_T ≫ F ! = ! ≫ 0_1` (used in Lemma 7.3) | `ConverseSetting.clock_comp_toUnit` | `ConverseSystems.lean` | proved |
| **Lemma 7.3**, `π : L_X ⟶ 0_X` is a morphism of systems | `ConverseSetting.projection_isSolution` | `ConverseSystems.lean` | proved |
| **Lemma 7.6**, flow decrescent implies system decrescent | `ConverseSetting.systemDecrescent_of_flowDecrescent` | `ConverseSystems.lean` | proved |
| **Theorem 7.7**, converse for the richer setting. Takes the solution flow `φ` as a hypothesis (the paper builds it as `∫ f`); `x*` is a stable equilibrium of `φ` | `ConverseSetting.exists_lyapunov_system` | `ConverseSystems.lean` | proved |
| Theorem 6.4 (1) and Lemma 6.6: existence of the solution flow of a `T`-complete system | `ExistenceOfSolutionFlow` | `OpenResults.lean` | open |
| Theorem 6.4 (2), Lemma 6.12: uniqueness of the solution flow | `UniquenessOfSolutionFlow` | `OpenResults.lean` | open |
| Lemma 7.4 (flow equilibrium implies system equilibrium) | `FlowEquilibriumIsSystemEquilibrium` | `OpenResults.lean` | open |
| Lemma 7.5 (system equilibrium implies flow equilibrium) | `SystemEquilibriumIsFlowEquilibrium` | `OpenResults.lean` | open |
| Theorem 6.4 (functors `∫`, `D`, isomorphism of categories), Corollary 6.5, Lemmas 6.9, 6.10, 6.13, 6.16, 6.18, Examples 5.2, 5.4, 5.11, 6.14, 6.15 (manifolds, labeled transition systems, Markov kernels) | none | none | not formalized |
| Sanity: discrete time, `F = id` on `Type`: minimal, monoidal and converse settings are inhabited (Examples 4.7, 5.3); the flow `Fᵏ` is a trajectory flow and a solution | `discreteDynamicSetting`, `discreteMonoidalSetting`, `discreteConverseSetting`, `discreteFlow_isTrajectoryFlow`, `discreteFlow_isSolution` | `DiscreteSystems.lean` | sanity check |
| Theorems 4.5, 5.10, 7.7 for discrete time | `discrete_lyapunov_of_dynamics`, `discrete_lyapunov_of_system`, `discrete_exists_system_lyapunov` | `DiscreteSystems.lean` | proved |

## Paper errors (Lean counterexamples, `Errata.lean`)

Each meets the papers' definitions: metric space `E`, time `ℕ`, `R = ℝ≥0`, Paper I Section 4.

| Claim in the paper | Counterexample | Lean name |
|---|---|---|
| P1 Sec. 4.1: Definition 8 "is equivalent to `V` positive definite in the usual sense" (`V ≥ 0`, `V = 0` iff `x = x*`) | `V = x² / (1 + x²)` on `ℝ` has the usual properties but no class K lower bound (the class K `α` is onto `ℝ≥0`, so `V` must be unbounded) | `bounded_not_posDef`, `boundedV_usual` |
| P1 Prop. 2 (`V ≥ 0`, `V = 0` iff `x = x*`, `V (F x) ≤ V x` iff stable). P2 Theorem 1.1 states the same conditions in continuous time; not formalized | `F x = 2 x`, `V = 1/(1+x²)` off `0`: `V` satisfies the conditions, `0` is unstable. With the squeeze of Definition 8 the proposition is true (`discreteStable_iff_exists_lyapunov`) | `weak_lyapunov_not_stable` |
| P1 footnote 2 (continuous time): `ε`-`δ` stability and Definition 11 are "actually equivalent". Discrete-time analogue refuted | `F x = x/2 + (3/2)(x - clamp x)`: `0` is `ε`-`δ` stable, orbits from `2` are unbounded so no `α` bounds them | `eps_delta_not_stable` |
| P2 Example 4.8 (Examples 4.9 to 4.11 use related orders, not checked), axiom D3: `U ≤ V` iff `u ≤ v` for all `u ∈ U`, `v ∈ V` is a partial order on `𝒫(ℝ≥0)` | not reflexive at `{0, 1}`; harmless for the deterministic (singleton) systems the examples use | `powerset_order_not_refl` |

## Bridges

The bridges are in `LeanInterp/Bridges/`. Their rows are in `LeanInterp/Bridges/STATUS.md`.

| Bridge | File | Content |
|---|---|---|
| Discounted MDPs and value iteration | `CategoricalLyapunovMDP.lean` | The error `‖V - V^π‖` (and `‖V - V*‖`) is a Lyapunov morphism for the Bellman (optimality) operator; `V^π` is stable; the value-iteration optic composite has error at most `βⁿ ‖V₀ - V^π‖`. Two-state chain as sanity check. |
| Robbins-Siegmund | `CategoricalLyapunovRobbinsSiegmund.lean` | Stated precisely in the process form: a nonnegative supermartingale `V (X n)` converges almost surely. A deterministic Lyapunov orbit is a supermartingale on a one-point space. Zhang's drift form holds for strictly contracting `V` and for the plane example, and fails for `F = id`. |
| Gradient descent | `CategoricalLyapunovGradient.lean`, `...GradientEuclid.lean` | On a convex quadratic the loss is a Lyapunov morphism exactly when `0 ≤ η a ≤ 2` on `ℝ`; for larger steps the minimum is unstable. Inner product space version with Rayleigh bounds as hypotheses. |

