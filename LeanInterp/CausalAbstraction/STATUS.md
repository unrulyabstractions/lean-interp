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
* `FullConstructiveAbstraction.lean`: Definition 33 with every condition of Definition 25.
* `Approximate.lean`, `Interchange.lean`: Sections 2.4 and 2.5.
* `Remarks.lean`: Remarks 13, 42, 43 and 47, and graded faithfulness (Section 3.2).
* `Examples/`: Examples 1 to 5, Remark 34, the worked example of Section 2.6 (and its printed
  network), and the bubble sort model of Section 2.7.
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
| Rem. 13 (interventionals as model transformations) | `interventionalEquiv`, `interventionalEquiv_apply` | `Remarks.lean` | proved: interventionals are exactly the functions from models to models with the same signature; this holds by our encoding of Def. 11 as maps on whole mechanism families, so the proof is `rfl` |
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
| Rem. 34 (exact transformations that are not constructive abstractions) | `Examples.NotConstructive.exact_not_constructive`, `isEmpty_alignment` | `Examples/NotConstructive.lean` | proved with all hard interventions on `L` and the interventions that fix both bits of `H` or nothing: every condition of Def. 25 holds and no alignment exists, since `L` has one variable and `H` two |
| Def. 33 (constructive abstraction, Eq. 3 only) | `IsConstructiveAbstraction`, `isConstructiveAbstraction_iff` | `ConstructiveAbstraction.lean` | defined as Eq. 3 on aligned interventions |
| Def. 33 (constructive abstraction, every condition of Def. 25) | `IsFullConstructiveAbstraction`, `isFullConstructiveAbstraction_iff`, `IsConstructiveAbstraction.isFull`, `IsFullConstructiveAbstraction.isConstructiveAbstraction` | `FullConstructiveAbstraction.lean` | defined; proved: with two values per variable, the full notion is Eq. 3 plus finite cells |
| Def. 33, conditions every alignment meets | `Alignment.tau_surjective`, `Alignment.omega_monotone`, `Alignment.omega_maps_into` | `FullConstructiveAbstraction.lean` | proved (monotonicity assumes two values per low-level variable) |
| Def. 33, surjectivity of ω | `Alignment.omega_surjective`, `Alignment.cell_finite_of_omega_surjective` | `FullConstructiveAbstraction.lean` | proved: ω^π is onto the high-level hard interventions exactly when every cell is finite |
| Def. 33 in full, worked example | `Examples.HierarchicalEquality.algorithm_abstracts_network_full` | `Examples/HierarchicalEquality.lean` | proved for the small network that stands in for the printed one (see the Sec. 2.6 rows) |
| Def. 36 (marginalization) | `Alignment.marginalization` | `ConstructiveAbstraction.lean` | defined |
| Def. 37 (variable merge) | `Alignment.variableMerge` | `ConstructiveAbstraction.lean` | defined |
| Def. 38 (value merge) | `Alignment.valueMerge` | `ConstructiveAbstraction.lean` | defined |
| Def. 39 (composition of alignments) | `Alignment.comp` | `ConstructiveAbstraction.lean` | defined |
| Prop. 40 (decomposition) | `Alignment.decompose` | `ConstructiveAbstraction.lean` | proved |
| Def. 41 (approximate transformation, Eq. 6) | `approximationScore`, `IsApproximateTransformation`, `expectation` | `Approximate.lean` | defined |
| Rem. 42 (distributions that fix every input) | `approximationScore_congr_of_fixes_inputs`, `intervene_hard_congr`, `Examples.HierarchicalEquality.remark42_example` | `Remarks.lean`, `Examples/RemarkChecks.lean` | proved: if every intervention in the support fixes all inputs, the expected score ignores the input mechanisms |
| Rem. 43 (`d_max`-`α`-approximate abstraction) | `maxStatistic`, `maxStatistic_le_iff`, `dMax_le_iff`, `maxStatistic_pure` | `Remarks.lean` | proved: with a distance as `Sim` and the maximum as statistic, the score is at most `α` exactly when every intervention in a finite support is within `α` |
| Sec. 3.2 (graded faithfulness) | `expectedScore_eq_one_iff`, `expectation_eq_one_iff`, `interchangeInterventionAccuracy` | `Remarks.lean`, `Interchange.lean` | proved: with unique solutions, the expected exact-match score is `1` exactly when Eq. 3 holds on the support; IIA is Eq. 6 by definition |
| Eq. 6 grades Eq. 3 | `expectedScore_eq_one_of_correspond` | `Approximate.lean` | proved |
| Def. 44 (interchange intervention) | `interchangeIntervention` | `Interchange.lean` | defined; `solve_interchange_self` proved |
| Def. 45 (recursive interchange) | `recursiveInterchange`, `IsRecursiveInterchange` | `Interchange.lean` | defined; `recursiveInterchange_one` proved |
| Def. 46 (distributed interchange) | `distributedInterchange`, `solve_distributedInterchange` | `Interchange.lean` | defined; agreement with Rem. 29 proved |
| Def. 48 (interchange intervention accuracy) | `interchangeInterventionAccuracy`, `iia_eq_one_of_constructive` | `Interchange.lean` | defined; constructive abstraction gives IIA 1 proved |
| Rem. 47 (constructing an alignment for interchange analysis) | `remark47`, `remark47_wellDefined`, `Examples.HierarchicalEquality.aligned_input`, `remark47_example` | `Remarks.lean`, `Examples/RemarkChecks.lean` | proved: under a constructive abstraction, `π_{Y_H}` reads every aligned low-level run with unique solutions on both sides as the high-level value, so the paper's construction is well defined |
| Ex. 1 (hard, soft, interventionals; cyclic model) | `Examples.Example1.*` | `Examples/Interventions.lean` | proved |
| Sec. 2.6, algorithm H (Fig. 1a) | `Examples.HierarchicalEquality.algorithm`, `solve_algorithm` | `Examples/HierarchicalEquality.lean` | defined; unique solutions proved |
| Sec. 2.6, Fig. 1b and 1c | `figure1b`, `figure1c` | `Examples/HierarchicalEquality.lean` | proved |
| Sec. 2.6, Fig. 3 (high-level interchange) | `figure3_high` | `Examples/HierarchicalEquality.lean` | proved for the run in the paper's text; the drawn figure shows a different run (base and source swapped, `Y₁` patched) |
| Sec. 2.6, network L (Fig. 2) and Eq. 7 | `network`, `alignment`, `algorithm_abstracts_network`, `network_iia_eq_one` | `Examples/HierarchicalEquality.lean` | proved for a small finite network with the same alignment structure, since the printed network does not solve the task (next row) |
| Sec. 2.6, network L of Fig. 2 as printed | `Examples.PrintedNetwork.network`, `solve_network`, `firstLogit_monotone`, `printedClosedForm_not_monotone`, `firstLogit_ne_closedForm_of_le_one`, `firstLogit_eq`, `firstLogit_ne_closedForm`, `outputTrue_ne_closedForm`, `printedNetwork_mislabels` | `Examples/PrintedNetwork.lean` | proved: the printed network does not compute the printed closed form for any ε, and it labels (⬠, ⬠, △, □) `true` for every ε < 3 |
| Sec. 2.6, printed closed form under Fig. 2 | `printedClosedForm_ties`, `printedClosedForm_pos` | `Examples/HierarchicalEquality.lean` | proved: as printed, it gives the wrong label |
| Sec. 2.7, printed model of Fig. 5a | `Examples.BubbleSort.PrintedCore`, `printedModel`, `printed_not_acyclic`, `printed_stalls_on_sorted_input` | `Examples/BubbleSortPrinted.lean` | proved: as printed, the model is cyclic, and on `[1,2,3]` every solution has `X^2_2 = ⊥` |
| Sec. 2.7, bubble sort model (Fig. 5a) | `Examples.BubbleSort.model`, `model_isRecursive`, `model_existsUnique_solution`, `row_of_solution`, `solve_input_row`, `solve_input_row_succ` | `Examples/BubbleSortModel.lean` | proved for a corrected reading: the comparison reads `Y^j_{i-1}`, one comparison direction throughout, the carried value fills the last slot |
| Sec. 2.7, sorted output (Fig. 5d) | `bubblePass_iterate_eq_insertionSort`, `solve_input_row_sorted` | `Examples/BubbleSort.lean`, `Examples/BubbleSortModel.lean` | proved: from row `l.length` on, every row is the sorted list, so each column is eventually constant with the sorted entry as limit |
| Sec. 2.7, marginalization (Fig. 5b) | `Examples.BubbleSort.marginalModel`, `marginalModel_abstracts` | `Examples/BubbleSortMarginal.lean` | proved with the corrected mechanism `Min(x_{i+1}, Max(x_1, …, x_i))` (`bubblePass_getElem`) |
| Sec. 2.7, printed mechanism of Fig. 5b | `printedMarginalRow_succ`, `printedMarginalRow_wrong`, `printed_marginal_not_abstraction`, `printedMarginalModel_not_abstraction` | `Examples/BubbleSortPrinted.lean`, `Examples/BubbleSortMarginal.lean` | proved: as printed it takes the minimum of two neighbours and is not a constructive abstraction of the corrected Fig. 5a model |
| Sec. 3.1 (modular features) | `IsModularFeatures`, `IsModularFeatures.isInterventionAlgebra`, `isModularFeatures_neurons` | `Methods/Features.lean` | defined; proved that modular features form an intervention algebra |
| Sec. 3.6 (feature learning as bijective translation) | `blockTranslation`, `blockTranslation_isExactTransformation`, `blockTranslation_isModularFeatures` | `Methods/Features.lean` | proved |
| Sec. 3.6.1, 3.6.3 (PCA, probes, DAS) | `rotation`, `rotationTranslation`, `rotationTranslation_isExactTransformation` | `Methods/Features.lean` | proved |
| Sec. 3.6.1 (sparse autoencoders) | `saeTranslation`, `sae_encoder_not_surjective` | `Methods/Features.lean` | proved: bijective only onto the encoder's range |
| Sec. 3.4 (activation patching) | `activationPatch`, `activationPatch_eq` | `Methods/Patching.lean` | proved: activation patching is interchange intervention |
| Def. 52 (total, direct, indirect effect) | `totalEffect`, `directEffect`, `indirectEffect` | `Methods/Patching.lean` | defined |
| Rem. 53 (complete mediation, behavioral form) | `NoDirectEffect`, `indirectEffect_eq_totalEffect`, `directEffect_eq_zero`, `totalEffect_eq_direct_add_indirect` | `Methods/Patching.lean` | proved, with "no direct edge" replaced by a behavioral condition |
| Rem. 53 (the chain model and the graph condition) | `Mediation.chainModel`, `Mediation.chainAlignment`, `Mediation.chainModel_isConstructiveAbstraction`, `Mediation.NoDirectEdge`, `Mediation.CompletelyMediates`, `Mediation.completelyMediates_of_noDirectEdge`, `Mediation.noDirectEdge_of_completelyMediates`, `Mediation.remark53` | `Methods/Mediation.lean`, `Methods/MediationRemark.lean` | proved: the chain model abstracts `L` in the Eq. 3 form of Def. 33 (added: `L` recursive, constant input mechanisms, outputs unread, non-empty cells); the graph condition implies complete mediation; the converse holds with an injective readout and every hidden value produced by some input |
| Rem. 53 (the converse in general; cancellation) | `Mediation.ThreeNeuron.converse_fails`, `Mediation.ThreeNeuron.effects_cancel`, `Mediation.ThreeNeuron.chainNet_remark53` | `Methods/MediationExamples.lean` | proved: the converse fails within the remark's hypotheses when a hidden value is never produced; direct and indirect effects can cancel to a zero total effect despite a direct edge |
| Sec. 3.4.2 (path patching) | `pathPatch`, `pathPatch_isRecursiveInterchange` | `Methods/Patching.lean` | defined; proved to be a recursive interchange intervention |
| Sec. 3.5 (ablations) | `constantAblation`, `severConnections`, `severConnections_none`, `severConnections_all_into` | `Methods/Ablation.lean` | defined and basic facts proved |
| Sec. 3.5 (collider abstraction) | `collider`, `AblationStudy.tau`, `collider_correspond_input`, `collider_correspond_ablated_iff` | `Methods/Ablation.lean` | proved for every output mechanism; one implicit condition made explicit (see findings) |
| Sec. 3.5.1, 3.5.2 (concept erasure, sub-circuits) | `erasureMechanism`, `subcircuitMechanism` | `Methods/Ablation.lean` | defined as instances of the collider |
| Sec. 3.7 (steering) | `steer`, `steer_mul`, `steer_zero`, `steer_mul_self_ne` | `Methods/Steering.lean` | proved |
| Sec. 3.7 (interchange cannot move an input-invariant variable) | `IsInputInvariant`, `solve_interchange_of_inputInvariant`, `Knob.knob_interchange_no_effect`, `Knob.knob_steer_changes_output` | `Methods/Steering.lean` | proved |
| Ex. 2 (digit interventionals) | `Examples.Digits.isInterventionAlgebra_digits`, `digitRealize`, `eq_of_digit_eq` | `Examples/Digits.lean` | proved: the compositions of digit fixes, identity included, are isomorphic to the hard interventions on variables `Fin n × ℕ` with values `Fin 10` |
| Ex. 3 (rotating a conjunction model) | `Examples.Example3.translate_eq_paperTranslated`, `example3`, `rotated_output`, `translated_output` | `Examples/Rotation.lean` | proved for every angle, and at 20°: the printed mechanisms and `Z = X₁ ∧ X₂` are correct |
| Ex. 4 (network M, unique runs, computes the maximum) | `Examples.Example4.network`, `solve_network`, `solve_inputs_z` | `Examples/MaximumModels.lean` | proved |
| Ex. 4 (marginalization step) | `marginalModel`, `marginal_abstracts_network` | `Examples/MaximumModels.lean`, `Examples/MaximumAbstraction.lean` | proved: constructive abstraction (Eq. 3 form of Def. 33) for every aligned intervention |
| Ex. 4 (variable-merge step) | `mergedModel`, `merged_abstracts_marginal` | `Examples/MaximumModels.lean`, `Examples/MaximumAbstraction.lean` | proved: constructive abstraction (Eq. 3 form of Def. 33) for every aligned intervention |
| Ex. 4 (value-merge step) | `valueModel`, `valueMerge_not_constructive`, `valueModel_not_constructive`, `valueModel_agrees_on_inputs`, `paper_readout_fails` | `Examples/MaximumValueMerge.lean` | proved false as stated: no value merge of `Y*` into two values that is defined on every value of `X₁` and one-to-one on `Z` (as the paper's δ is) is a constructive abstraction of the merged model, for any high-level model; the paper's model agrees on the interventions that fix neither `Y*` nor `Z` under the read-out `1[y₂ = 0]` |
| Ex. 4 (real-number identities) | `network_output`, `marginalized_output`, `valueMerged_output`, `paper_delta_constant`, `valueMerge_reads_order` | `Examples/Maximum.lean` | proved |
| Ex. 5 (score 4.5) | `Examples.Example5.example5_score` | `Examples/Approximation.lean` | proved, with the reading of the distribution and values stated in the file |
| Def. 49 (LIME fidelity) | `limeFidelity`, `lime_eq_approximationScore` | `Methods/Behavioral.lean` | proved: LIME is an approximation score |
| Def. 50 (integrated gradients) and completeness | `integratedGradient`, `sum_integratedGradient` | `Methods/Behavioral.lean` | proved for continuously differentiable outputs |
| Rem. 51 (IG computes interventions) | `remark51` | `Methods/Behavioral.lean` | proved for the output as a function of the hidden vector |
| Rem. 51 (IG computes interchange interventions, on a model) | `remark51_interchange`, `interchange_eq_hiddenSetting`, `squareNet_contDiff` | `Methods/Behavioral.lean` | proved for recursive real-valued models whose output is continuously differentiable in the hidden vector (an added hypothesis, needed for the completeness axiom) |
| Sec. 3.3.3 (CEBaB, marginalizing to a concept and the output) | `marginalModel`, `marginalModel_isConstructiveAbstraction`, `pairModel_isConstructiveAbstraction`, `ConceptExample.pairModel_output` | `Methods/Concepts.lean` | proved in the Eq. 3 form of Def. 33, with the concept's mechanism constant (an added hypothesis: the concept is a root of the data-generating process) |

## Out of scope

| Paper | Reason |
|---|---|
| Rem. 1 (notation) | Notation only. |
| Rem. 12 (terminology) | Names only. |
| Rem. 35 (abstract interpretation) | The paper defines no abstract-interpretation side to compare with. |
| Sec. 2.7, variable merge (Fig. 5c) and value merge (Fig. 5d) as models | The paper gives no mechanisms for these models, only that 5c is cyclic with an equilibrium and 5d maps unsorted to sorted lists. That content is `solve_input_row_sorted`. |
| Sec. 3.2, logit difference and KL divergence as `Sim` | The paper names them but fixes no formula over settings of a deterministic model. |
| Sec. 3.5.3 (causal scrubbing) | Algorithm 1 samples inputs at random and intervenes on single connections, and the paper states no claim about it to prove. |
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
   the other, and no element acts as an identity, while every intervention algebra has one. Our
   proof also assumes that every variable has two values. That assumption is a convenience: the paper's statement should hold
   without it, by dropping one-valued variables from `Σ*`, but we have not formalized that.
4. **Lemma 19** is proved with an order-free normal form (the partial setting a word produces)
   instead of `Sort ∘ Collapse`.
5. **Alignment cell maps** are encoded as functions on whole low-level settings that read only
   their cell (`Alignment.map_local`).
6. **The printed network of Sec. 2.6 does not compute its printed closed form.** For `ε ≤ 1` its
   weights are nonnegative, so it is monotone in its inputs, while the closed form is not monotone
   for any `ε` (`firstLogit_ne_closedForm_of_le_one`). Its exact first logit is `(3 − ε)` times a
   sum of ReLUs of `a + b` and `c + d` (`firstLogit_eq`): it adds the two shapes of a pair instead
   of comparing them. So the closed form fails for every `ε` (`firstLogit_ne_closedForm`,
   `outputTrue_ne_closedForm`). With the printed shape vectors it answers `true` on
   `(⬠, ⬠, △, □)` for every `ε < 3`, whose label is `false` (`printedNetwork_mislabels`). The
   closed form itself also gives wrong labels (`printedClosedForm_ties`, `printedClosedForm_pos`).
   We read `|·|` as a norm on `ℝ²`, `h₃` in the mechanism of `O_True` as `h₂`, and the weights in
   the row convention of the mechanisms.
7. **Example 4's value-merge step is not a constructive abstraction.** Equation (3) on the inputs
   `X₁ := 1 + a` (`a = 0, 1, 2`) forces `δ` to be defined at the realized values `(a, 0)`. Two of
   them get the same bit. Fixing `Y*` to either point gives the same high-level intervention but
   different low-level outputs `(a + 2)/2`. So no value merge into two values works, for any
   high-level model, as long as `δ` is defined on every value of `X₁` and one-to-one on `Z`, as the
   paper's `δ` is (`valueMerge_not_constructive`). The paper's value-merged model agrees with
   the merged model on the interventions that fix neither `Y*` nor `Z` when the bit is read as
   `1[y₂ = 0]` (`valueModel_agrees_on_inputs`). The paper's map `δ(y₁, y₂) = 1[y₁ ≥ 0]` is
   constant on realized values (`paper_delta_constant`) and misreads the input `(1, 2)`
   (`paper_readout_fails`). The marginalization and variable-merge steps are exact
   (`marginal_abstracts_network`, `merged_abstracts_marginal`).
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
11. **Section 2.7 as printed does not run bubble sort.** `Z^j_i` reads `Y^j_i` while `Y^j_i` reads
    `Z^j_i`, so the model is cyclic (`printed_not_acyclic`). On `[1,2,3]` the cycle forces `⊥`
    into `X^2_2` (`printed_stalls_on_sorted_input`). The prose and the formula also compare in
    opposite directions. A corrected reading is recursive although it has infinitely many
    variables, and it sorts every list (`solve_input_row_sorted`).
12. **The Figure 5b recursion only compares neighbours.** `Min(x_{i+1}, Max(x_i, F_{X^j_{i-1}}))`
    reduces to `min(x_{i+1}, x_i)` (`printedMarginalRow_succ`), which is wrong on `[3,1,2]`
    (`printedMarginalRow_wrong`). With `Max(x_1, …, x_i)` in its place, the marginalized model is
    a constructive abstraction (`marginalModel_abstracts`).
13. **Definition 33 in full needs finite cells.** A low-level hard intervention fixes finitely many
    variables, so it never fixes an infinite cell, and `ω^π` then misses every high-level
    intervention on that cell's variable (`cell_finite_of_omega_surjective`). With two values per
    variable, the full definition is Equation (3) plus finite cells
    (`isFullConstructiveAbstraction_iff`).
14. **Remark 53 is an equivalence only under an extra hypothesis.** The graph condition (no
    direct edge `X → Y` in the chain model) implies complete mediation. The converse needs every
    hidden value to be produced by some input. A dead hidden neuron with output `z·x` completely
    mediates, yet `X` is a parent of `Y` (`converse_fails`). This network uses a product unit;
    the paper does not fix which units a network may use. The printed "X is not a child of Y"
    is read as "no direct edge `X → Y`", following the figure.

## Shared code and bridges

* Bridges to Wanderings (`LeanInterp/Bridges/WanderingsGeiger*.lean`, listed in
  `LeanInterp/Bridges/STATUS.md`): exact transformations and constructive abstractions are the
  strict Wanderings interpretations; IIA (Def. 48) is `1` iff an interchange study has zero
  defect; the score of Eq. 6 is `1` minus Wanderings' mean defect statistic; the §3.5 collider bit
  is the Wanderings ablation defect.
* Transformers as Geiger models (`Bridges/LLMGeiger*.lean`, rows in `LeanInterp/Bridges/STATUS.md`): the
  residual stream is a causal model, patching a layer gives the source's logits, and an exact
  abstraction onto an algorithm fixes the next-token law on the prompts where it is exact.
* Méloux et al. (`Bridges/IdentifiabilityGeiger.lean`, rows in `LeanInterp/Bridges/STATUS.md`): a
  constructive abstraction has Méloux IIA `1` for every variable; the converse fails on a network
  whose hidden neuron has a value that no input produces.
* Sutter et al.'s algorithms as Geiger models (`Bridges/NonLinearGeiger.lean`, rows in
  `LeanInterp/Bridges/STATUS.md`): runs agree, and input-restricted interventions are recursive
  interchange interventions (Def. 45).
