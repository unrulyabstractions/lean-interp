# Status: Geiger et al., Causal Abstraction (arXiv:2301.04709)

This folder formalizes *Causal Abstraction: A Theoretical Foundation for Mechanistic
Interpretability* (Geiger et al., JMLR 26, 2025) in Lean 4 with Mathlib. Every file builds, with no
placeholder proofs and no added axioms.

## How to read this formalization

Start with `CausalModel.lean`. A signature is a type of variables `V` with a value type `Val X` for
each variable. A total setting gives every variable a value; a partial setting gives some
variables a value (`Option`). A causal model is a family of mechanisms, one per variable, and its
solutions are the total settings that every mechanism leaves unchanged.

Then read the files in the order of the paper.
* `Intervention.lean`: hard interventions, soft interventions and interventionals. All three are
  functions on mechanisms, and `I * J` means "first `I`, then `J`".
* `Recursive.lean`: when a model has exactly one solution, and the solution `Solve(M)`.
* `InterventionAlgebra/`: Section 2.2, the algebra of hard interventions (`Hard.lean`), words and
  Theorem 20 (`Words.lean`), soft interventions and Theorem 21 (`Soft.lean`).
* `ExactTransformation.lean`, `BijectiveTranslation.lean`, `ConstructiveAbstraction.lean`:
  Section 2.3. The central condition is `SolutionsCorrespond`, Equation (3).
* `Approximate.lean`, `Interchange.lean`: Sections 2.4 and 2.5.
* `Examples/`: Examples 1, 4 and 5, and the worked example of Section 2.6.
* `Methods/`: the interpretability methods of Section 3.

Partial maps are functions into `Option`. Where the paper leaves a hypothesis implicit, the Lean
statement makes it explicit; the findings below list each case. The core files assume nothing
about the paper's later sections, so other formalizations can import them alone.

## Map from the paper

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 2 (signature) | variables `V : Type`, values `Val : V → Type` | `CausalModel.lean` | defined |
| Def. 3 (partial and total settings) | `TotalSetting`, `PartialSetting` | `CausalModel.lean` | defined |
| Def. 4 (projection) | `PartialSetting.restrict`, `TotalSetting.proj` | `CausalModel.lean` | defined |
| Def. 5 (causal model) | `Mechanisms`, `CausalModel` | `CausalModel.lean` | defined |
| Rem. 6 (induced graph, acyclicity) | `CausalModel.IsParent`, `CausalModel.IsAcyclic` | `CausalModel.lean` | defined |
| Rem. 7 (inputs, outputs) | `CausalModel.IsInput`, `CausalModel.IsOutput` | `CausalModel.lean` | defined |
| Def. 8 (solutions) | `CausalModel.solutions`, `CausalModel.solve` | `CausalModel.lean`, `Recursive.lean` | defined |
| Def. 8 (acyclic implies one solution) | `CausalModel.IsAcyclic.existsUnique_solution` | `Recursive.lean` | proved for finitely many variables; false in general (`acyclic_infinite_two_solutions`) |
| Def. 9 (hard intervention) | `hard` | `Intervention.lean` | defined |
| Def. 10 (soft intervention) | `soft` | `Intervention.lean` | defined |
| Def. 11 (interventional) | `Interventional`, `ofFamily` | `Intervention.lean` | defined |
| Rem. 14 (hard ⊆ soft ⊆ interventionals, composition) | `hard_eq_soft`, `soft_eq_ofFamily`, `Interventional` monoid | `Intervention.lean` | proved |
| Def. 16 (commutativity, left-annihilativity) | `hard_single_comm`, `hard_single_annihilate` | `Intervention.lean` | proved |
| Rem. 22 (interventionals break left-annihilativity) | `negation_not_annihilative` | `Intervention.lean` | proved |
| Def. 15 (intervention algebra) | `IsInterventionAlgebra`, `HardIntervention` | `InterventionAlgebra/Hard.lean` | defined; `Φ` taken as syntax, see `hard_injective`, `hard_single_eq_one` |
| Def. 17 (the congruence ≈) | `interchangeRel`, `interventionCon`, `InterventionWords` | `InterventionAlgebra/Words.lean` | defined |
| Def. 18 (normal form) | the produced partial setting `wordToHard` | `InterventionAlgebra/Words.lean` | defined in an order-free form |
| Lemma 19 | `interventionCon_iff` | `InterventionAlgebra/Words.lean` | proved |
| Theorem 20 | `isInterventionAlgebra_words` | `InterventionAlgebra/Words.lean` | proved |
| Theorem 21 | `isInterventionAlgebra_soft` | `InterventionAlgebra/Soft.lean` | proved, with the identity in the closure and two values per variable (a convenience) assumed |
| Theorem 21 needs the identity | `not_isInterventionAlgebra_without_one`, `IsInterventionAlgebra.exists_identity`, `isInterventionAlgebra_constantAtoms` | `InterventionAlgebra/Soft.lean` | proved: two constant soft interventions on one Boolean variable, closed under composition without the identity, form no intervention algebra; with the identity they do |
| Rem. 23 (assignment mutations) | `PartialSetting.overwrite_single`, `PartialSetting.overwrite_mul` | `InterventionAlgebra/Hard.lean`, `Intervention.lean` | proved |
| Def. 24 (order) | `InterventionLE`, `PartialSetting.interventionLE_iff` | `InterventionAlgebra/Hard.lean` | proved |
| Def. 25 (exact transformation) | `IsExactTransformation`, `SolutionsCorrespond` (Eq. 3) | `ExactTransformation.lean` | defined |
| Rem. 26 (existential variant) | `IsExactTransformationUnder` | `ExactTransformation.lean` | defined |
| Rem. 27 (composition) | `IsExactTransformation.comp`, `SolutionsCorrespond.comp` | `ExactTransformation.lean` | proved |
| Def. 28 (bijective translation) | `CausalModel.translate` | `BijectiveTranslation.lean` | defined; `solutions_translate` proved |
| Rem. 29 (canonical ω) | `translatedHard`, `translatedHard_mul`, `translatedHard_injective`, `translationMap` | `BijectiveTranslation.lean` | proved |
| Theorem 30 | `solutions_translatedHard`, `translate_isExactTransformation` | `BijectiveTranslation.lean` | proved, with two added hypotheses: every value set is nonempty and every new variable has at least two values |
| Def. 31 (alignment) | `Alignment` | `ConstructiveAbstraction.lean` | defined; cell maps read whole settings but only their cell |
| Rem. 32 (τ^π, ω^π; Eqs. 4, 5) | `Alignment.tau`, `Alignment.interventionMap`, `Alignment.omega` | `ConstructiveAbstraction.lean` | defined |
| Def. 33 (constructive abstraction) | `IsConstructiveAbstraction`, `isConstructiveAbstraction_iff` | `ConstructiveAbstraction.lean` | defined as Eq. 3 on aligned interventions only; the other conditions of Def. 25 (intervention algebras, surjectivity of τ and ω, monotonicity of ω) are not part of `IsConstructiveAbstraction` |
| Def. 36 (marginalization) | `Alignment.marginalization` | `ConstructiveAbstraction.lean` | defined |
| Def. 37 (variable merge) | `Alignment.variableMerge` | `ConstructiveAbstraction.lean` | defined |
| Def. 38 (value merge) | `Alignment.valueMerge` | `ConstructiveAbstraction.lean` | defined |
| Def. 39 (composition of alignments) | `Alignment.comp` | `ConstructiveAbstraction.lean` | defined |
| Prop. 40 (decomposition) | `Alignment.decompose` | `ConstructiveAbstraction.lean` | proved |
| Def. 41 (approximate transformation, Eq. 6) | `approximationScore`, `IsApproximateTransformation`, `expectation` | `Approximate.lean` | defined |
| Eq. 6 grades Eq. 3 | `expectedScore_eq_one_of_correspond` | `Approximate.lean` | proved |
| Def. 44 (interchange intervention) | `interchangeIntervention` | `Interchange.lean` | defined; `solve_interchange_self` proved |
| Def. 45 (recursive interchange) | `recursiveInterchange`, `IsRecursiveInterchange` | `Interchange.lean` | defined; `recursiveInterchange_one` proved |
| Def. 46 (distributed interchange) | `distributedInterchange`, `solve_distributedInterchange` | `Interchange.lean` | defined; agreement with Rem. 29 proved |
| Def. 48 (interchange intervention accuracy) | `interchangeInterventionAccuracy`, `iia_eq_one_of_constructive` | `Interchange.lean` | defined; constructive abstraction gives IIA 1 proved |
| Ex. 1 (hard, soft, interventionals; cyclic model) | `Examples.Example1.*` | `Examples/Interventions.lean` | proved |
| Sec. 2.6, algorithm H (Fig. 1a) | `Examples.HierarchicalEquality.algorithm`, `solve_algorithm` | `Examples/HierarchicalEquality.lean` | defined; unique solutions proved |
| Sec. 2.6, Fig. 1b and 1c | `figure1b`, `figure1c` | `Examples/HierarchicalEquality.lean` | proved |
| Sec. 2.6, Fig. 3 (high-level interchange) | `figure3_high` | `Examples/HierarchicalEquality.lean` | proved for the run in the paper's text; the drawn figure shows a different run (base and source swapped, `Y₁` patched) |
| Sec. 2.6, network L (Fig. 2) and Eq. 7 | `network`, `alignment`, `algorithm_abstracts_network`, `network_iia_eq_one` | `Examples/HierarchicalEquality.lean` | proved for a small finite network with the same alignment structure; the printed network is not formalized (see notes) |
| Sec. 2.6, printed closed form under Fig. 2 | `printedClosedForm_ties`, `printedClosedForm_pos` | `Examples/HierarchicalEquality.lean` | proved: as printed, it gives the wrong label |
| Sec. 3.1 (modular features) | `IsModularFeatures`, `IsModularFeatures.isInterventionAlgebra`, `isModularFeatures_neurons` | `Methods/Features.lean` | defined; proved that modular features form an intervention algebra |
| Sec. 3.6 (feature learning as bijective translation) | `blockTranslation`, `blockTranslation_isExactTransformation`, `blockTranslation_isModularFeatures` | `Methods/Features.lean` | proved |
| Sec. 3.6.1, 3.6.3 (PCA, probes, DAS) | `rotation`, `rotationTranslation`, `rotationTranslation_isExactTransformation` | `Methods/Features.lean` | proved |
| Sec. 3.6.1 (sparse autoencoders) | `saeTranslation`, `sae_encoder_not_surjective` | `Methods/Features.lean` | proved: bijective only onto the encoder's range |
| Sec. 3.4 (activation patching) | `activationPatch`, `activationPatch_eq` | `Methods/Patching.lean` | proved: activation patching is interchange intervention |
| Def. 52 (total, direct, indirect effect) | `totalEffect`, `directEffect`, `indirectEffect` | `Methods/Patching.lean` | defined |
| Rem. 53 (complete mediation) | `NoDirectEffect`, `indirectEffect_eq_totalEffect`, `directEffect_eq_zero`, `totalEffect_eq_direct_add_indirect` | `Methods/Patching.lean` | one direction proved, with "no direct edge" replaced by a behavioral condition that is close to the conclusion; the graph condition and the converse are not formalized |
| Sec. 3.4.2 (path patching) | `pathPatch`, `pathPatch_isRecursiveInterchange` | `Methods/Patching.lean` | defined; proved to be a recursive interchange intervention |
| Sec. 3.5 (ablations) | `constantAblation`, `severConnections`, `severConnections_none`, `severConnections_all_into` | `Methods/Ablation.lean` | defined and basic facts proved |
| Sec. 3.5 (collider abstraction) | `collider`, `AblationStudy.tau`, `collider_correspond_input`, `collider_correspond_ablated_iff` | `Methods/Ablation.lean` | proved for every output mechanism; one implicit condition made explicit (see findings) |
| Sec. 3.5.1, 3.5.2 (concept erasure, sub-circuits) | `erasureMechanism`, `subcircuitMechanism` | `Methods/Ablation.lean` | defined as instances of the collider |
| Sec. 3.7 (steering) | `steer`, `steer_mul`, `steer_zero`, `steer_mul_self_ne` | `Methods/Steering.lean` | proved |
| Sec. 3.7 (interchange cannot move an input-invariant variable) | `IsInputInvariant`, `solve_interchange_of_inputInvariant`, `Knob.knob_interchange_no_effect`, `Knob.knob_steer_changes_output` | `Methods/Steering.lean` | proved |
| Ex. 4 (maximum network, decomposition) | `Examples.Example4.network_output`, `marginalized_output`, `valueMerged_output`, `valueMerge_reads_order` | `Examples/Maximum.lean` | only the real-number identities behind each step are proved; the models, alignments and abstractions of the example are not built; the paper's value-merge map is corrected (see findings) |
| Ex. 5 (score 4.5) | `Examples.Example5.example5_score` | `Examples/Approximation.lean` | proved, with the reading of the distribution and values stated in the file |
| Def. 49 (LIME fidelity) | `limeFidelity`, `lime_eq_approximationScore` | `Methods/Behavioral.lean` | proved: LIME is an approximation score |
| Def. 50 (integrated gradients) and completeness | `integratedGradient`, `sum_integratedGradient` | `Methods/Behavioral.lean` | proved for continuously differentiable outputs |
| Rem. 51 (IG computes interventions) | `remark51` | `Methods/Behavioral.lean` | proved for the output as a function of the hidden vector |

## Out of scope

| Paper | Reason |
|---|---|
| Rem. 1 (notation) | Notation only. |
| Rem. 12, 13 (terminology; interventionals as model transformations) | No mathematical claim beyond Def. 11. |
| Ex. 2 (digit interventionals) | The digit map sends integers to finitely supported digit sequences, so it is not a bijection onto all total settings of the digit signature. Theorem 30 needs a restricted signature first. |
| Ex. 3 (rotating a conjunction model) | The construction is the rotation translation of `Methods/Features.lean`; the specific numbers of the example were not checked. |
| Rem. 34, 35 (history, abstract interpretation) | Discussion only. |
| Rem. 42, 43 (input distributions, d_max approximation) | Remark 42 is a choice of `P`; `approximationScore` accepts it. Remark 43 cites another definition. |
| Rem. 47 (constructing an alignment for interchange analysis) | A procedure, not a statement. |
| Sec. 2.6 network of Fig. 2 as printed | Its printed weights have no negative entries and its printed closed form gives wrong labels (proved). We formalize a finite network with the same alignment instead. |
| Sec. 2.7 (bubble sort and other examples) | Narrative examples without precise statements. |
| Sec. 3.2 (graded faithfulness) | Discussion of Def. 41. |
| Sec. 3.3.3 (CEBaB, real-world concepts) | Uses a real data-generating process; the abstraction step is `Alignment.marginalization`. |
| Sec. 3.5.3 (causal scrubbing) | The paper says it does not fit the framework of Sec. 3.5; its algorithm is not stated precisely. |
| Sec. 3.6.2 (sparse feature selection, binary masks) | Training procedures; their outputs are alignments, already covered. |
| Sec. 3.8 (training interpretable models) | Discussion only. |

## Findings

These are places where the paper's statement needed a change or an extra hypothesis.

1. **Def. 8 fails for infinitely many variables.** An acyclic model can have two solutions
   (`acyclic_infinite_two_solutions`, model `copyChain`). Acyclic models with finitely many
   variables, and all well-founded (recursive) models, have exactly one
   (`IsAcyclic.existsUnique_solution`, `existsUnique_solution`).
2. **Hard interventions as functions collapse on one-valued variables.** If some variable has a
   single value, the hard intervention fixing it equals the identity (`hard_single_eq_one`). We
   therefore read intervention algebras over hard-intervention syntax and prove that syntax and
   function agree when every variable has two values (`hard_injective`).
3. **Theorem 21 needs the identity.** The generated set must contain the identity. Two constant
   soft interventions on one Boolean variable otherwise give a counterexample
   (`not_isInterventionAlgebra_without_one`): their compositions are the two atoms, each erases
   the other, and no element acts as an identity, while every intervention algebra has one. Our proof also assumes that every
   variable has two values. That assumption is a convenience: the paper's statement should hold
   without it, by dropping one-valued variables from `Σ*`, but we have not formalized that.
4. **Lemma 19** is proved with an order-free normal form (the partial setting a word produces)
   instead of `Sort ∘ Collapse`.
5. **Alignment cell maps** are encoded as functions on whole low-level settings that read only
   their cell (`Alignment.map_local`).
6. **The printed network of Sec. 2.6** has no negative weights, so with ReLU it is monotone in
   every input, while its printed closed form is not. This argument is not formalized. The closed
   form itself gives wrong labels, which is proved: it ties on inputs whose pairs are both equal
   (`printedClosedForm_ties`) and is positive on inputs with exactly one equal pair
   (`printedClosedForm_pos`).
7. **Example 4's value-merge map is constant.** `δ(y₁, y₂) = 1[y₁ ≥ 0]` is always `1` because
   `y₁ = ReLU(x₁ - x₂) ≥ 0` (`paper_delta_constant`). The map `1[y₂ = 0]` gives the intended bit
   (`valueMerge_reads_order`).
8. **Example 5** states high-level values `{0, 10, 20, …}` but computes with last digits, and its
   uniform distribution over all natural numbers does not exist. The value `4.5` holds for the
   uniform distribution over pairs of digits.
9. **Ablation (Sec. 3.5) needs the ablation to change the component.** The collider abstraction
   holds on an ablated input exactly when the ablated output is the expected one *and* the
   ablation changes the component (`collider_correspond_ablated_iff`). If the ablation leaves the
   component unchanged on some input, `τ` reads `Z = 0` and the abstraction fails.
10. **Sparse autoencoders** with a linear decoder and more features than neurons are bijective only
    onto the range of the encoder (`sae_encoder_not_surjective`). The paper says that a perfectly
    reconstructing SAE is a bijective translation with the decoder as inverse. That is false for a
    linear decoder with more features than neurons.
