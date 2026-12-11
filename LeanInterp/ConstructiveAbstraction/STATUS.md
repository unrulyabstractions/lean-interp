# Status: Zhu, Garrido Mejia and Janzing, Constructive Causal Abstraction (arXiv:2611.31795v1)

This folder formalizes *Constructive Causal Abstraction and a Case Study in Mechanistic
Interpretability* (Yuchen Zhu, Sergio Hernan Garrido Mejia and Dominik Janzing, 2026) in Lean 4
with Mathlib. The files contain no placeholder proofs and no new axioms. Every precise statement
of the paper is proved, refuted with a counterexample, or listed as out of scope with a reason.
Where a proof needs a hypothesis the paper does not state, or one the paper derives but we assume,
the row names it and the list "Hypotheses we add, collected" repeats it. For the Euler bound that
is uniform over the noise values we assume three facts that the paper's proof derives from the
smoothness in Theorem 5: the trajectories depend continuously on the noise, the velocity field is
jointly continuous, and its Lipschitz constant on a compact set of states is uniform over the
noise values.

## How to read this formalization

The paper asks a constructive question. Given a micro causal model and an aggregation map `p` onto
macro variables, how do we get a macro model whose interventions are well-defined? Its answer is a
**macro noise** `q(x, n)`: a variable that records what `p` forgets. A micro intervention
*implements* a macro intervention when it moves the macro state as asked and keeps `q` fixed.

Read the files in this order.

1. `SCM.lean` (Section 3). An `SCM X N` is a mechanism `f : X → N → X`. Its solutions for the noise
   `n` are the states with `x = f(x, n)`. `SCM.solution` is the solution function `s`. An
   intervention `i : X → X` acts by post-composition, `SCM.intervene`.
2. `WellDefined.lean` (Section 4 and Theorem 4). `IsImplementation`, `IsWellDefinedIntervention`
   and `IsWellDefinedMacroModel` are Definitions 3, 4 and 5. `MacroFactorization` is Equation (4).
   Theorem 4 is `macroEffect_eq_macroSolution`. The file ends with a counterexample that shows an
   extra hypothesis of Theorem 4 is needed.
3. `Block.lean` (Assumption 2). The paper's implementations act on one block of micro variables.
   This file shows that a block implementation, extended by the identity, is a whole-space
   implementation, and that for a block map the block and global macro targets agree.
4. `Linear.lean` and `Linear/` (Section 5), split into `Basic.lean` (Proposition 1),
   `Theorem2.lean` and `Theorem3.lean`. Linear maps over any field. Proposition 1, Theorems 2 and 3,
   Remark 2.
5. `Examples/Retail.lean`. The motivating example of Section 4, with concrete matrices. Start here
   if you want to see the concepts on numbers first.
6. `Nonlinear.lean` (Section 6 and Appendix C.5). The calculus and algebra of Theorem 5.
7. `Theorem5.lean` (Appendices A and C.5). The ODE of Theorem 5 has a unique solution, Theorem 5
   holds in full, and Algorithm 1 is correct. It uses two general files: `Analysis/PseudoInverse.lean`
   (the pseudo-inverse is smooth under constant rank) and `Analysis/GlobalODE.lean` (global
   existence for ODEs with linear growth). Mathlib has neither.
   `Theorem6.lean` (Appendix C.5) bounds the error of a numerical implementation, with the Euler
   corollaries from `Analysis/Euler.lean`.
8. `AuditEdit.lean` (Section 7). Auditing versus editing, the interpretability illusion, and the
   least-squares residual.
9. `Stochastic.lean` (Remark 1). The stochastic macro intervention.
10. `Bridge.lean`. The links to Geiger et al. and to Lorenz and Tull.

Notation. Lean identifiers cannot carry a bar, so `X̄`, `N̄`, `ī`, `Ā`, `x̄`, `n̄`, `c̄` are written
`Xbar`, `Nbar`, `ibar`, `Abar`, `xbar`, `nbar`, `cbar` in code. Docstrings keep the bars.

Three modelling choices recur.

* **No measurability.** Definition 1 asks for measurable spaces and a measurable mechanism. No
  result uses a measure, so we drop measurability. Every result holds for arbitrary types, which
  is more general.
* **Assumption 1 inside Definition 3.** The paper imposes Assumption 1 on "all intervened
  structural equations considered in this paper". We make it the field `solvable` of
  `IsImplementation`: an implementation's intervened micro model has unique solutions.
* **Interventions on the whole state.** `IsImplementation` takes `i : X → X`. Definition 3 asks
  for a map on one block `X_{υ⁻¹(k̄)}`. `Block.isImplementation_of_block` shows that a block
  implementation, extended by the identity, is an `IsImplementation`.

Status words. **Proved**: a complete Lean proof of the statement in the row. **Defined**: a
definition, faithful to the paper unless the row says otherwise. **Sanity check**: holds by
definition or is a toy instance. **Stated-open**: stated as a named `Prop`, not proved. **Out of
scope**: not formalized, with the reason.

## Map from the paper

### Section 3: preliminaries

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 1 (SCM without measure) | `SCM`, `SCM.IsSolution` | `SCM.lean` | defined; measurability dropped (see above) |
| Solution function `s` | `SCM.solution`, `SCM.solution_isSolution`, `SCM.eq_solution` | `SCM.lean` | defined by choice; is the solution under Assumption 1 (proved) |
| Assumption 1 (unique solutions) | `SCM.UniquelySolvable` | `SCM.lean` | defined; required of every implementation (`IsImplementation.solvable`) |
| Def. 2 (intervention by post-composition) | `SCM.intervene`, `SCM.intervene_intervene` | `SCM.lean` | defined; composition law proved |
| Def. 2 on a set of variables `X[k]` | `Block.extendBlock` | `Block.lean` | defined |
| Shift and do-interventions as special cases | `shiftIntervention`, `doIntervention`, `SCM.isSolution_doIntervention` | `SCM.lean` | sanity check |
| "a special case of the soft interventions defined by Geiger et al. (2025, Definition 10)" | `Bridge.postCompose_apply_eq_soft`, `Bridge.postCompose_not_soft` | `Bridge.lean` | proved: true for one fixed model; false as a map on mechanisms (see bridges) |
| Aggregation map `p`, index map `υ` | `Block.BlockAggregation.toMap` | `Block.lean` | defined |
| Assumption 2 (block-decomposable aggregation) | `Block.BlockAggregation` | `Block.lean` | defined; the paper's `X̄ = R^k̄` is generalized to any product of macro value types |

### Section 4: well-defined macro causal models

| Paper | Lean name | File | Status |
|---|---|---|---|
| Motivating example, ill-defined "increase category sales by c" | `Examples.Retail.naive_ill_defined`, `productOne_productTwo_differ` | `Examples/Retail.lean` | proved for prices `α = (1, 2)` and `c = 1` with the trivial macro noise |
| Def. 3 (implementation) | `IsImplementation` | `WellDefined.lean` | defined, with Assumption 1 as a field |
| Def. 3 criterion 1 on a block, `p_k̄ ∘ i = ī_k̄ ∘ p_k̄` | `Block.macroTarget_extend`, `Block.isImplementation_of_block`, `Block.block_macroTarget_iff` | `Block.lean` | proved: for a block map extended by the identity, the block criterion and the global criterion are equivalent (the converse assumes every micro variable has a value); sanity check `block_macroTarget_sanity` (two macro variables; the other block is untouched) |
| Def. 4 (well-defined macro intervention) | `IsWellDefinedIntervention` | `WellDefined.lean` | defined |
| Def. 5 (well-defined macro causal model) | `IsWellDefinedMacroModel` | `WellDefined.lean` | defined relative to a class `𝓘` of macro interventions (the paper says "any"); see finding 5 |
| Def. 5, counterfactual-level diagram | criterion `IsWellDefinedMacroModel.consistent` | `WellDefined.lean` | defined; compared with Geiger's Equation (3) in `Bridge.lean` |
| "If q is too rich (q = (x, n)), no valid implementation achieves a non-zero macro change" | `macroEffect_trivial_of_injective` | `WellDefined.lean` | proved for every `q` injective in the state |
| "If q is too simple, ill-defined intervention effects return" | `Examples.Retail.naive_ill_defined` | `Examples/Retail.lean` | sanity check (one instance) |
| "In practice, we require N̄ to have the same dimensionality as X̄" | `Linear` works with `q : V × V →ₗ W` | `Linear/Basic.lean` | used in the linear case |

### Section 5: the linear case

| Paper | Lean name | File | Status |
|---|---|---|---|
| Linear SCM `x = Ax + n`, solution `(I - A)⁻¹ n` | `Linear.linearSCM`, `identityMinus`, `uniquelySolvable_linearSCM`, `solution_linearSCM` | `Linear/Basic.lean`, `Linear/Theorem2.lean` | proved under `I - A` bijective |
| Eq. (1) (macro form `x̄ = Ā x̄ + n̄`) | `Linear.SatisfiesMacroEquation` | `Linear/Basic.lean` | defined, as a structural equation for every `(x, n)` (finding 4) |
| Eq. (2) (kernel condition) | `Linear.KernelCondition`, `kernelCondition_iff_exists` | `Linear/Basic.lean` | defined; proved equivalent to `P(Ax + n) = B(Px) + C q(x, n)` for some linear `B`, `C` |
| Eq. (3) (canonical macro noise) | `Linear.canonicalNoise`, `macroNoise` | `Linear/Basic.lean` | defined |
| Prop. 1 (unique form for q) | `Linear.macroEquation_iff` | `Linear/Basic.lean` | proved: Eq. (1) holds iff `q` is Eq. (3) |
| Proof of Prop. 1 (C.1): "C must be invertible" | `Linear.noiseCoefficient_bijective` | `Linear/Basic.lean` | proved, assuming `P` onto and the macro space finite-dimensional |
| Proof of Prop. 1 (C.1): rows of `q` in the row space of `(P 0)` and `P(A I)` | `Linear.kernelCondition_rows` | `Linear/Basic.lean` | proved, same assumptions (finding 3) |
| Eq. (3) satisfies Eq. (2) | `Linear.kernelCondition_canonicalNoise` | `Linear/Basic.lean` | proved |
| Eq. (1) asked only at solutions | `Linear.macroEquation_onSolutions_not_unique`, `onSolutions_extra_term_ne_zero` | `Linear/Basic.lean` | proved: then `q` is not unique (finding 4) |
| Eq. (2) together with Eq. (1) at solutions | `Linear.scaledAlternativeNoise`, `kernelCondition_scaledAlternativeNoise`, `proposition1_needs_structural_reading` | `Linear/Basic.lean` | proved: for `c ≠ 0, 1` and `P ≠ 0`, `q + cP((I − A)x − n)` satisfies both and differs from Eq. (3) (finding 4) |
| Rem. 1, stochastic intervention `do(X ∼ ρ_{X ∣ p(X) = x̄})` | `Stochastic.stochasticIntervention`, `map_stochasticIntervention`, `macroTarget_of_mem_support`, `stochasticIntervention_apply`, `expectation_stochasticIntervention` | `Stochastic.lean` | defined for a discrete observational distribution (`PMF`; the paper sets up no measure); proved: it reaches `x̄` surely, each draw `do(X := x)` meets criterion 1 of Def. 3, and it weights micro states by `ρ` renormalized on the fiber; sanity checks `support_stochasticIntervention_sixthThirdHalf` and `expectation_stochasticIntervention_sixthThirdHalf` (three micro states, a proper fiber of two with unequal weights; the weight `1/6` renormalizes to `1/3`, where a uniform choice of implementation would give `1/2`) |
| Rem. 1, "`Ā` should describe the effect ... averaged ... over choices of micro-level implementations" | `Stochastic.expectation_outcome_stochasticIntervention`, `expectation_eq_readout_iff` | `Stochastic.lean` | proved for a finite micro space: under the stochastic intervention the expected outcome is `m(x̄)` plus the conditional mean of the residual `q = Y − m ∘ p`, so the readout predicts it exactly when `q` has zero conditional mean at `x̄` (compare finding 7). This is our reading: the paper says "averaged uniformly" and "uncorrelated", while the average here is weighted by `ρ` and the condition is zero conditional mean |
| Rem. 1, the rest (choice of `Ā` for control or auditing) | none | | out of scope: discussion |
| Thm. 2 (all macro interventions well-defined) | `Linear.theorem2`, `theorem2_wellDefined` | `Linear/Theorem2.lean` | proved with the added hypothesis `hU`: the intervened macro equation has at most one solution (finding 1); `theorem2_wellDefined` gives Def. 4 when `hU` holds at every macro noise value and an implementation exists |
| Thm. 2 fails without macro uniqueness | `Linear.Theorem2Counterexample.theorem2_needs_macro_uniqueness` | `Linear/Theorem2.lean` | proved: a linear model over `ℚ` with `I − A` bijective and `Ā = I` where two implementations of `ī = id` have different macro effects (finding 1); since `I − Ā = 0` here, it shows that `hU` cannot be dropped, not that Theorem 2 fails when `I − Ā` is invertible |
| Thm. 2 for macro shifts | `Linear.theorem2_shift`, `macroUnique_shift`, `theorem2_shift_effect` | `Linear/Theorem2.lean`, `Linear/Theorem3.lean` | proved: `(I - Ā) x̄ = q(s(n), n) + c̄`; unique when `I - Ā` is injective; effect `(I - Ā)Δ = c̄` (needs `I - A` bijective) |
| Eq. (4) for the linear model | `Linear.linear_factorization` | `Linear/Theorem2.lean` | proved |
| Motivating example revisited (β, implementation conditions) | `Examples.Retail.half_half_isImplementation`, `product_one_not_implementation`, `every_implementation_raises_revenue_by_beta`, `raiseSales_wellDefined` | `Examples/Retail.lean` | proved for `α = (1, 2)`, `β = 3/2` |
| Eqs. (9), (10) (shift implementations) | `Linear.isImplementation_shift_iff` | `Linear/Theorem3.lean` | proved, assuming `I - A` bijective |
| Assumption 3 (`k ≥ 2k̄`) | `Linear.assumption4_implies_assumption3` | `Linear/Theorem3.lean` | proved to follow from the literal Assumption 4, assuming the micro space finite-dimensional (`[FiniteDimensional K V]`); not needed by Theorem 3 |
| Assumption 4 (linear independence), literal reading | `Linear.Assumption4` | `Linear/Theorem3.lean` | defined: the stacked map `δ ↦ (Pδ, (PA - ĀP)(I - A)⁻¹δ)` is onto |
| Assumption 4, weak reading | `Linear.Assumption4Weak`, `assumption4Weak_of_assumption4` | `Linear/Theorem3.lean` | defined: `P` onto and the two row spaces meet only in 0; implied by the literal one (proved) |
| Thm. 3 (existence of macro shift implementations) | `Linear.theorem3`, `theorem3_of_disjoint` | `Linear/Theorem3.lean` | proved under either reading, without Assumption 3, assuming `I - A` bijective |
| Rem. 2 (Theorems 2 and 3 give Def. 5) | `Linear.remark2` | `Linear/Theorem3.lean` | proved for the class of shift interventions, assuming `I - A` bijective, `I - Ā` injective and weak Assumption 4 |

### Section 6 and Appendices A, C.4, C.5: the nonlinear case

| Paper | Lean name | File | Status |
|---|---|---|---|
| Eq. (4) (factorization through `(p, q)`) | `MacroFactorization` | `WellDefined.lean` | defined |
| Thm. 4 (well-defined macro interventions, nonlinear) | `macroEffect_eq_macroSolution`, `implementations_agree`, `isWellDefinedIntervention_of_factorization`, `isWellDefinedMacroModel_of_factorization` | `WellDefined.lean` | proved with the added hypothesis `MacroUnique` (finding 1) |
| Thm. 4 fails without macro uniqueness | `MacroUniquenessCounterexample.theorem4_needs_macro_uniqueness` | `WellDefined.lean` | proved (finding 1) |
| Key step of C.2 and C.4 | `macroImage_isSolution` | `WellDefined.lean` | proved |
| Eq. (5), Eq. (6) | `Nonlinear.macroGap_eq_of_shift` | `Nonlinear.lean` | proved |
| Eqs. (7), (8) and their integration (proof of Thm. 5) | `Nonlinear.alignment_along_flow` | `Nonlinear.lean` | proved for any given ODE solution, assuming `p`, `f(·, n)`, `q(·, n)` differentiable and feasibility `H V = c` at every state |
| Assumption 5 | `Nonlinear.ConsistentInterventionValues` | `Nonlinear.lean` | defined |
| Assumption 6 | `Nonlinear.InjectiveInNoise` | `Nonlinear.lean` | defined |
| Thm. 5, construction of `I_T`, alignment, solution, uniqueness | `Nonlinear.terminalIntervention`, `terminalIntervention_apply`, `theorem5_construction` | `Nonlinear.lean` | proved, taking the macro-gap identity `p(s_T(n)) − p(f(s_T(n), n)) = c` as a hypothesis; `structuralAlignmentIntegration_correct` (below) discharges it; uniqueness among states whose mechanism output lies in `U_T`, as in the paper's proof; `I_T` is set to 0 outside `U_T`, where the paper leaves it undefined |
| Thm. 5, existence and uniqueness of the ODE solution on `[0, T]` | `Nonlinear.Theorem5ODEExistence`, `theorem5_ode_existence`, `alignmentMatrix`, `IsMinNormSolution` | `Theorem5.lean`, `Analysis/PseudoInverse.lean` | proved, for finite-dimensional `E`, `F`, `G` (the paper's `ℝ^k`, `ℝ^k̄` and `N̄ = ℝ^k̄`; without this the constant-rank hypothesis says nothing); the noise value is fixed and the growth constants are for that value, which the paper's uniform constants imply |
| Proof of Thm. 5: "the constant-rank assumption implies that `H†` is continuously differentiable" | `contDiff_of_isMinNormSolution`, `contDiffAt_of_isMinNormSolution`, `Nonlinear.locallyLipschitz_velocity` | `Analysis/PseudoInverse.lean`, `Theorem5.lean` | proved: if `H(x)`, `c(x)` are `Cⁿ`, the rank of `H(x)` is (locally) constant and `c(x)` is in its range, then the minimum-norm solution `H(x)† c(x)` is `Cⁿ`; the target space needs no inner product |
| Proof of Thm. 5: Gronwall bound, "trajectories remain bounded on finite time intervals and extend to `[0, T]`" | `norm_le_gronwallBound_of_linearGrowth`, `exists_hasDerivWithinAt_Icc_of_linearGrowth`, `eqOn_Icc_of_locallyLipschitz` | `Analysis/GlobalODE.lean` | proved for a locally Lipschitz field with linear growth on a proper (for example finite-dimensional) normed space; by truncating the field with a radial retraction rather than by continuing a maximal solution |
| Thm. 5 in full (ODE, alignment, noise preservation, construction) | `Nonlinear.Theorem5Hypotheses`, `theorem5_ivp`, `theorem5_alignment`, `structuralAlignmentIntegration_correct` | `Theorem5.lean` | proved; differentiability of `f`, `q` is asked in the state for each noise value (the paper asks joint `C²`); `s₀` need not be differentiable; `N` is any type; sanity checks `Theorem5Example.hypotheses_hold` (a model on `ℝ³` where all hypotheses and Assumptions 5, 6 hold; its mechanism ignores the state) and `Theorem5Example.hypotheses_hold_halfMechanism` (the mechanism `x/2 + n`, so `Dp(g x) ∘ Dg(x) ≠ 0`) |
| Thm. 6 (approximation accuracy), main bound | `Nonlinear.theorem6_bound` | `Theorem6.lean` | proved, with Lipschitz constants `L_f, L_s, κ ≥ 0` assumed (the paper leaves this implicit) |
| Thm. 6, "explicit Euler integration ... satisfies `max_j sup_n ‖ŝ_{jh}(n) − s_{jh}(n)‖ ≤ C_s h`" | `eulerIterates`, `norm_localTruncation_le`, `euler_error_le`, `euler_error_le_mul`, `exists_euler_error_le`, `exists_euler_error_le_uniform` | `Analysis/Euler.lean` | proved. Along one trajectory: error `≤ (B h/2)((1 + hK)^j − 1) ≤ (B/2)(e^{KT} − 1) h` when the field is `K`-Lipschitz on a tube of radius `ρ` around the trajectory, `‖V‖ ≤ B` on it, and `(Bh/2)(e^{KT} − 1) ≤ ρ`; for a locally Lipschitz field on a proper space some `C` and `h₀ > 0` work for all `h ≤ h₀` ("for sufficiently small h"). Uniformly over a compact noise set `K` (`exists_euler_error_le_uniform`): assuming continuous dependence of the trajectories on the noise (the paper derives it), a jointly continuous field and one Lipschitz constant per compact set of states. Sanity checks `euler_exp_sanity` (applies `euler_error_le` to `x' = x`) and `euler_uniform_sanity` (the family `x' = n x`, `n ∈ [0, 1]`) |
| Thm. 6, "consequently `sup ‖Î_T(u) − I_T(u)‖ = O(h + ε_inv)`" | `Nonlinear.theorem6_euler`, `theorem6_euler_uniform`, `theorem6_euler_sanity` | `Theorem6.lean` | proved. `theorem6_euler`: explicit constant `(1 + Lₛ κ L_f)(B/2)(e^{L_V T} − 1) h + Lₛ κ ε_inv` for `N` Euler steps with `N h = T`, taking the uniform constants `L_V`, `B` and the tube as hypotheses. `theorem6_euler_uniform`: some `C_s` and `h₀` with error `≤ (1 + Lₛ κ L_f) C_s h + Lₛ κ ε_inv` for all `h ≤ h₀`, under the hypotheses of `exists_euler_error_le_uniform`. Sanity check `theorem6_euler_sanity` applies `theorem6_euler` with `L_f = 1/2` and the solver's actual residual as `ε_inv` |
| Thm. 6, "a uniform solution-map error `O(h^ℓ)` yields intervention error `O(h^ℓ + ε_inv)`" | `Nonlinear.theorem6_rate` | `Theorem6.lean` | proved: error `≤ max((1 + Lₛ κ L_f) C, Lₛ κ)(h^ℓ + ε_inv)` |
| Algorithm 1 (Structural Alignment Integration) and its "Ensure" clause | `Nonlinear.velocity`, `trajectory`, `terminalState`, `structuralAlignmentIntegration`, `structuralAlignmentIntegration_correct` | `Theorem5.lean` | proved with exact integration in Step 2: the returned intervention attains the macro shift `T ī` on `U_T` and preserves `q`; the numerical integration is covered by Theorem 6 and the Euler bound |

### Section 7: auditing versus editing

| Paper | Lean name | File | Status |
|---|---|---|---|
| Macro readout model `Y = b̂ + ĀG + q`, `q(h) = Y(h) - b̂ - ĀG(h)` | `AuditEdit.residual`, `output_eq_readout_add_residual` | `AuditEdit.lean` | defined for any readout `m`, which covers the affine model of 7.1 and the spline model of 7.2 |
| Implementations for a readout model | `AuditEdit.PreservesResidual`, `effect_of_residualPreserving` | `AuditEdit.lean` | proved: a residual-preserving edit changes the output exactly as the readout predicts |
| "Edits along `v_MLP` would not preserve q"; effect = readout + Δq | `AuditEdit.output_change_decomposition` | `AuditEdit.lean` | proved |
| Auditing vs editing: an edit valid for one model changes the other's q | `AuditEdit.residual_change_of_other_model`, `not_preserving_of_effects_differ` | `AuditEdit.lean` | proved |
| Interpretability illusion (Sec. 7.2, Makelov et al.) | `AuditEdit.Illusion.*` | `AuditEdit.lean` | sanity check: a two-neuron model with a dormant pathway; audit sees no effect, the edit along `v` has effect 1/2, that effect is a change of the auditing `q`, and the edit is valid for an editing readout |
| "Least-squares-fitting-with-intercept learns a macro model such that residuals q_audit have zero conditional mean" | `AuditEdit.LeastSquares.normal_equations`, `conditional_mean_zero_of_two_values`, `conditional_mean_counterexample`, `counterexample_fit` | `AuditEdit.lean` | proved: zero mean and zero correlation always; zero conditional mean when the macro variable takes two values; false for three values (finding 7) |
| Experiments 1 and 2, Tables 1 to 3, Figure 1, Appendix B | none | | out of scope: empirical results |
| Sec. 7.3 discussion, Sec. 8 conclusion | none | | out of scope: discussion (one possible inconsistency noted in finding 8) |

### Sections 1 and 2

Introduction and related work. Out of scope: no mathematical claims beyond those above.

## Bridge theorems

All bridges are in `Bridge.lean`.

**Objects.** Geiger et al.'s causal models (`CausalAbstraction.CausalModel`) are deterministic
and have no exogenous noise. ZGJ models carry a noise `n`. We **freeze the noise**:
`Bridge.atNoise M n` is the Geiger model with mechanism `f(·, n)`. This needs the ZGJ state space
to be Geiger's total settings `∀ X, Val X`, which is a product space as Definition 1 asks.

| Statement | Lean name | What it proves |
|---|---|---|
| ZGJ interventions in Geiger's language | `Bridge.postCompose` | a ZGJ intervention `i` is the Geiger interventional that post-composes the update with `i` |
| hard interventions | `Bridge.hard_eq_postCompose` | Geiger's hard intervention (Def. 9) is the ZGJ do-intervention that overwrites the fixed variables |
| coordinatewise interventions | `Bridge.postCompose_pointwise_eq_ofFamily` | a coordinatewise ZGJ intervention is a Geiger Def. 11 interventional given variable by variable |
| the soft-intervention claim | `Bridge.postCompose_apply_eq_soft`, `Bridge.postCompose_not_soft` | for one fixed model, a ZGJ intervention is a Geiger soft intervention (Def. 10) with mechanism `i ∘ f`; as a map on mechanisms it is not one in general (negation on one Boolean variable) |
| frozen models | `Bridge.atNoise_intervene`, `mem_solutions_atNoise`, `existsUnique_atNoise`, `solve_atNoise` | freezing commutes with intervening; solutions agree; Assumption 1 gives Geiger's unique `Solve` |
| causal consistency is Eq. (3) | `Bridge.consistent_iff_solutionsCorrespond` | for an implementation `i` of `ī` with a uniquely solvable intervened macro model, criterion 2 of Def. 5 at noise `n` holds iff Geiger's `SolutionsCorrespond` holds with `τ = p`, `ω(i) = ī`, between the micro model frozen at `n` and the macro model frozen at `q(s(n), n)` |
| Theorem 4 gives Geiger squares | `Bridge.solutionsCorrespond_of_factorization` | under Eq. (4) and unique macro solutions, every implementation gives a commuting Geiger square at every noise value |
| ill-definedness obstructs exact transformation | `Bridge.no_common_square_of_ne`, `tau_solve_eq_of_common_square` | if both intervened micro models are uniquely solvable (at every noise value) and reach different macro states at the frozen noise, the two micro interventions cannot both satisfy Geiger's Eq. (3) with the same high-level interventional, for any high-level model |
| retail example | `Bridge.Retail.no_geiger_square_without_noise`, `Bridge.Retail.geiger_square_with_noise` | without macro noise, no Geiger model over `(X̄, Ȳ)` makes both product-wise implementations commute; with the noise of Eq. (3), every implementation commutes with the macro shift |
| noise that reads only the micro noise | `Bridge.isImplementation_of_noiseOnly` | if `q(x, n) = r(n)`, as for Geiger's and Lorenz-Tull's high-level inputs, noise preservation is automatic |
| Lorenz-Tull Def. 24 forces well-definedness | `Bridge.IsConstructive.macroEffect_wellDefined` | if `H` is an L-T constructive abstraction, two low-level Do-interventions on the cells of `S` with the same abstraction give the same abstracted outputs (ZGJ Def. 4 for these implementations) |
| ambiguity rules out L-T constructivity | `Bridge.not_isConstructive_of_ambiguous` | if two such Do-interventions give different abstracted outputs, no high-level open model is an L-T constructive abstraction with this alignment |

**How the notions differ.**

* *Frozen noise.* ZGJ's consistency (Def. 5, criterion 2) is Geiger's Equation (3) once per noise
  value, with a high-level model that depends on the low-level noise through `q(s(n), n)`. Geiger's
  framework has no exogenous variables, so it sees one frozen model at a time.
* *Only Equation (3).* The bridges compare Equation (3) (`SolutionsCorrespond`). They say nothing
  about the other clauses of Geiger's Definition 25 (intervention algebras, surjectivity of `τ` and
  `ω`, monotonicity of `ω`), as in the existing Lorenz-Tull bridge.
* *Implementations are not unique.* Geiger's `ω` is a function from low-level to high-level
  interventions, so many micro interventions may map to one macro intervention. ZGJ's point is
  that, without a macro noise, those micro interventions need not agree, and then no high-level
  model can satisfy Equation (3) for all of them (`no_common_square_of_ne`).
* *Macro noise may read the micro state.* In Geiger et al. and in Lorenz and Tull, the high-level
  exogenous information (inputs) is a function of the low-level inputs only. Then noise
  preservation is automatic (`isImplementation_of_noiseOnly`). ZGJ's `q(x, n)` may depend on the
  micro state, and preserving it is a real constraint that selects implementations.
* *Interventions.* ZGJ interventions are post-compositions (soft, shift, do). Geiger's constructive
  abstraction and Lorenz-Tull's Definition 24 use hard (Do) interventions only, which are the
  ZGJ do-interventions (`hard_eq_postCompose`).

## Errors and gaps in the paper

1. **Theorem 4 (and Theorem 2) need uniqueness for the macro equation.** The proof of Theorem 4
   ends: "This shows p ◦ s(i)(n) solves the intervened macro SCM with noise q(s(n), n); uniqueness
   (Assumption 1) gives invariance over implementations." Assumption 1 reads: "For every n ∈ N,
   the equation x = f(x, n) has a unique solution. The same holds for all intervened structural
   equations considered in this paper." It is stated for the micro model. The proof needs the
   intervened **macro** equation `x̄ = ī(f̄(x̄, n̄))` to have at most one solution. We add this
   hypothesis (`MacroUnique`). `MacroUniquenessCounterexample.theorem4_needs_macro_uniqueness`
   gives a model where Equation (4) holds, the micro model and both intervened micro models have
   unique solutions, and two implementations of the identity macro intervention have different
   macro effects. If Assumption 1 is read to cover macro equations, the theorems hold as stated.
   The same applies to Theorem 2 ("By Assumption 1, this solution is unique").
   `Linear.Theorem2Counterexample.theorem2_needs_macro_uniqueness` gives a linear instance: micro
   model `x₀ = x₁ + n₀`, `x₁ = n₁` (so `I − A` is bijective), `P x = x₀`, `Ā = I`, `ī = id`. The
   canonical macro noise is `0` at every micro solution, every macro state solves `x̄ = x̄ + 0`,
   and the implementations `(x₀, x₁) ↦ (x₀, x₁ + c)` have macro effect `n₀ + n₁ + c`. Here
   `I − Ā = 0`, which the paper's formula `s̄ = (I − Ā)⁻¹` excludes. So this instance shows that the
   hypothesis cannot be dropped from our statement. We have no counterexample to Theorem 2 when
   `I − Ā` is invertible and `ī` is not a shift.
2. **Theorem 2's formula for `s̄⁽ⁱ̄⁾`.** Theorem 2 says "p ◦ s(i)(n) = s̄(ī)(q(s(n), n)), with
   s̄(ī) = (I − Ā)⁻¹". The map `(I − Ā)⁻¹` solves the unintervened macro model only. For a macro
   shift by `c̄` the solution is `(I − Ā)⁻¹(n̄ + c̄)` (`theorem2_shift`), and for a general `ī` it
   need not be linear. We prove the statement with `s̄⁽ⁱ̄⁾` the solution of the intervened macro
   equation.
3. **The proof of Proposition 1 reverses an inclusion and skips a step.** It begins: "The kernel
   condition implies that the rows of (qx qn) lie in the row space of (P 0) and P(A I)." The
   kernel condition `Ker(P 0; qx qn) ⊆ Ker P(A I)` directly gives the other inclusion: the rows of
   `P(A I)` lie in the row space of `(P 0)` and `(qx qn)` (`kernelCondition_iff_exists`). The
   stated inclusion is still true, but only after showing that the coefficient `C` is invertible
   (`noiseCoefficient_bijective`, `kernelCondition_rows`). The proof then derives invertibility
   from the inclusion: "Comparing the noise block gives qn = CP; since P is full-rank, C must be
   invertible." From `qn = CP` and full rank of `P` alone this does not follow (`C = 0` and
   `qn = 0` satisfy it). In the correct direction the noise block reads `P = C qn`, and then full
   rank of `P` does force `C` to be invertible, which is what we prove. Also, the appendix calls
   it "Proof of Theorem 1"; the result is Proposition 1.
4. **Proposition 1 depends on how Equation (1) is read.** If `x̄ = Āx̄ + n̄` is asked only at
   solutions of the micro model, `q` is not unique: `q + R((I − A)x − n)` works for every linear
   `R` (`macroEquation_onSolutions_not_unique`, `onSolutions_extra_term_ne_zero`). Equation (2)
   does not restore uniqueness: for `R = cP` with `c ≠ 0, 1` and `P ≠ 0`, the alternative noise
   also satisfies the kernel condition (`proposition1_needs_structural_reading`). Read as a
   structural equation for every `(x, n)`, the linear version of Equation (4), Equation (1) alone
   forces Equation (3) (`macroEquation_iff`) and Equation (2) is then automatic
   (`kernelCondition_canonicalNoise`). We use the structural reading.
5. **Definition 5 quantifies over "any macro-intervention".** Criterion 2 reads "For every
   implementation i of any macro-intervention ī: p ◦ s(i)(n) = s̄(ī)(q(s(n), n))". For an arbitrary
   `ī` the intervened macro equation may have several solutions, and `s̄⁽ⁱ̄⁾` is then undefined.
   Remark 2 ("Theorems 2 and 3 together establish that q gives rise to a well-defined macro causal
   model in the sense of Definition 5") is proved for the class of shift interventions, which is
   what Theorems 2 and 3 cover. `IsWellDefinedMacroModel` takes the class as a parameter.
6. **Theorem 3: the assumptions and the dimension count.** The proof says: "Under Assumption 3,
   k ≥ 2k̄, and Assumption 4 ensures the 2k̄ constraints are independent. Hence the system has a
   solution space of dimension k − 2k̄ > 0." From `k ≥ 2k̄` one gets `k − 2k̄ ≥ 0`, not `> 0`; a
   solution still exists when `k = 2k̄` (a point). Assumption 3 is not needed: the literal
   Assumption 4 implies it (`assumption4_implies_assumption3`). Assumption 4 ("The rows of P are
   linearly independent of those of (PA − ĀP)(I − A)⁻¹") is ambiguous. The proof needs all `2k̄`
   rows to be independent together. A weaker reading, that the two row spaces meet only in zero
   and `P` has full rank, already suffices (`theorem3_of_disjoint`); it also covers `PA = ĀP`.
   Theorem 3 also lets `δ ∈ R^k` touch every micro variable and `c̄` shift every macro variable at
   once, while Definition 3 asks an implementation to act on the block of one macro variable.
7. **Least squares and zero conditional mean.** Section 7 says: "Least-squares-fitting-with-
   intercept learns a macro model such that residuals q_audit have zero conditional mean under the
   fitting distribution", and Section 7.3 says: "Requiring q to have zero mean given the macro
   cause". Least squares gives residuals with zero mean and zero correlation with the macro
   variable (`normal_equations`). Zero conditional mean follows when the macro variable takes two
   values (`conditional_mean_zero_of_two_values`), but not in general: for `x̄ = (−1, 0, 1)`,
   `y = (1, 0, 1)` every least-squares fit has residual `−2/3` at `x̄ = 0`
   (`conditional_mean_counterexample`). In the case study the decoded gender takes two values
   ("G = 0 is male and G = 1 female"). If the fitted macro variable takes only these two values,
   the claim holds there by `conditional_mean_zero_of_two_values`. The paper's `G(h)` is the
   output of a learned linear probe, so this is our reading, not a formal result. The gap is in
   the general statement.
8. **The conclusion may contradict Section 6.** Section 6 says: "While a unique form for q is
   generally unavailable, the well-definedness result extends". The conclusion says: "In the
   nonlinear case, the same uniqueness holds, and we provide an ODE-based algorithm". The
   preceding sentence of the conclusion is about the unique form of `q`, so we read "the same
   uniqueness" as that, which Section 6 denies. If it means uniqueness of intervention effects,
   there is no conflict. This is an interpretation, not a formal result. We formalize Section 6's
   statement: Theorem 4 is proved for any `q` satisfying Equation (4), with no uniqueness claim.
9. **Broken references in Appendix C.5.** Theorem 5 says "Under Appendix 6, sT is the intervened
   solution map" and its proof says "By Appendix 6, n = n′"; both mean Assumption 6. Theorem 6
   says "Suppose the conditions of Appendix 5 hold"; this means Theorem 5. Theorem 5's
   implementation is only defined on `U_T`, so it satisfies criterion 1 of Definition 3 only on
   `U_T`; the paper says so.
10. **A missing "= 0".** "Motivating example revisited" reads: "must satisfy 1. Σk δk = δ̄, and
    2. Σk (αk − β)δk." The second condition should read `Σk (αk − β)δk = 0`, which is what
    Equation (10) gives (`Examples.Retail.half_half_isImplementation` checks it on numbers).

## Hypotheses we add, collected

* `MacroUnique` in Theorems 2 and 4 (finding 1).
* `I - A` bijective wherever the linear micro model is solved (the paper assumes it in the set-up
  of Section 5: "for which we assume solvable (Assumption 1) with solution s(n) = (I − A)⁻¹n").
* `I - Ā` injective for unique macro shift solutions (implicit in the paper's `(I − Ā)⁻¹`).
* `P` onto and the macro space finite-dimensional in `noiseCoefficient_bijective` and
  `kernelCondition_rows` (the paper's "full-rank", `P ∈ R^{k̄×k}`).
* Differentiability of `p`, `f(·, n)`, `q(·, n)` and feasibility `H V = c` at every state in
  `alignment_along_flow` (the paper assumes `C²` and feasibility everywhere).
* `L_f, L_s, κ ≥ 0` in `theorem6_bound`.
* The micro space finite-dimensional in `assumption4_implies_assumption3`.
* The macro-gap identity at the terminal time as a hypothesis of `theorem5_construction`
  (discharged in `structuralAlignmentIntegration_correct`).
* `E`, `F`, `G` finite-dimensional in Theorem 5 (the paper's `ℝ^k`, `ℝ^k̄`, `N̄ = ℝ^k̄`).
* The class `𝓘` of macro interventions in Definition 5 (finding 5).
* Every micro variable has a value (`Nonempty`) in the block converse `block_macroTarget_iff`.
* A finite micro space for the expectation results of `Stochastic.lean`, and a discrete
  observational distribution (`PMF`) for the stochastic intervention.
* For the Euler bound along one trajectory (`euler_error_le`): the field is Lipschitz on a tube
  around the trajectory and the step is small enough that the iterates stay in the tube. For
  `exists_euler_error_le` and `exists_euler_error_le_uniform` these follow for small steps.
* Continuous dependence of the trajectories on the noise, a jointly continuous field, and one
  Lipschitz constant per compact set of states in `exists_euler_error_le_uniform` and
  `theorem6_euler_uniform`. The paper's proof derives all three from the smoothness in Theorem 5
  ("continuous dependence on the noise", "the velocity field is continuously differentiable on a
  neighbourhood of this set").
* `theorem6_euler` takes the uniform Euler constants (`L_V`, `B`, the tube radius) as hypotheses;
  `theorem6_euler_uniform` derives them.
* `0 ≤ h`, `0 ≤ ε_inv` and a natural-number order `ℓ` in `theorem6_rate`.

## Shared code and bridges

* Bridges to Wanderings (`LeanInterp/Bridges/WanderingsZhu*.lean`, listed in
  `LeanInterp/Bridges/STATUS.md`): an implementation is a Wanderings study arm whose defect is
  zero iff Def. 5 consistency and noise preservation hold; an ill-defined macro intervention
  leaves a nonzero gap; Theorem 4 closes it; auditing and editing (§7) are observational and
  counterfactual faithfulness, and the illusion separates them.
* `Linear.linearSCM` is now the mechanism of the shared `LeanInterp.LinearSCM`
  (`LeanInterp/Common/LinearSCM.lean`), and `Linear.identityMinus` is its `I - A`. Both names
  still work. `Linear.macroNoise_eq_of_commutes` gives the macro noise `P n` for any commuting
  linear map `P`.
* `Bridges/CausalModelsZhu.lean`: a ZGJ model is the same data as a noise-indexed family of Geiger
  models (`scmEquivFamily`), ZGJ interventions form a monoid map into Geiger's interventionals
  (`postComposeHom`), and a ZGJ do is a Geiger hard intervention (`postCompose_doIntervention`).
  Under a mechanism-level CLCA, every aligned Geiger intervention on whole cells is a ZGJ
  implementation of its `ω^π` image (`CLCA.isImplementation_overwrite`). The three linear notions
  of abstraction coincide there (`linear_notions_coincide`) and differ on the reversed chain
  (`reversedChain_notions_differ`).

## Shared code and bridges

`LeanInterp/Bridges/ProbabilisticModels.lean` (rows in `LeanInterp/Bridges/STATUS.md`) puts the
language models of Bradley and Vigneaux into Lorenz and Tull's compositional models in `DStoch`,
shows that coarsening texts is a downward abstraction exactly when the step kernel is lumpable, and
relates Zhu et al.'s stochastic intervention to Lorenz and Tull's interventions by a state.

* `Bridges/LLMZhu.lean` (rows in `LeanInterp/Bridges/STATUS.md`): a concept edit on a transformer's
  hidden state is ill-defined until a complement is added, as in Zhu et al.
