# Status: Geiger et al., Causal Abstraction (arXiv:2301.04709)

Work in progress. This table grows with each landing.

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
| Def. 15 (intervention algebra) | `IsInterventionAlgebra`, `HardIntervention` | `InterventionAlgebra.lean` | defined; `Φ` taken as syntax, see `hard_injective`, `hard_single_eq_one` |
| Def. 17 (the congruence ≈) | `interchangeRel`, `interventionCon`, `InterventionWords` | `InterventionAlgebra.lean` | defined |
| Def. 18 (normal form) | the produced partial setting `wordToHard` | `InterventionAlgebra.lean` | defined in an order-free form |
| Lemma 19 | `interventionCon_iff` | `InterventionAlgebra.lean` | proved |
| Theorem 20 | `isInterventionAlgebra_words` | `InterventionAlgebra.lean` | proved |
| Theorem 21 | `isInterventionAlgebra_soft` | `InterventionAlgebra.lean` | proved, with two implicit hypotheses made explicit |
| Rem. 23 (assignment mutations) | `PartialSetting.overwrite_single`, `PartialSetting.overwrite_mul` | `InterventionAlgebra.lean`, `Intervention.lean` | proved |
| Def. 24 (order) | `InterventionLE`, `PartialSetting.interventionLE_iff` | `InterventionAlgebra.lean` | proved |
| Def. 25 (exact transformation) | `IsExactTransformation`, `SolutionsCorrespond` (Eq. 3) | `ExactTransformation.lean` | defined |
| Rem. 26 (existential variant) | `IsExactTransformationUnder` | `ExactTransformation.lean` | defined |
| Rem. 27 (composition) | `IsExactTransformation.comp`, `SolutionsCorrespond.comp` | `ExactTransformation.lean` | proved |
| Def. 28 (bijective translation) | `CausalModel.translate` | `BijectiveTranslation.lean` | defined; `solutions_translate` proved |
| Rem. 29 (canonical ω) | `translatedHard`, `translatedHard_mul`, `translatedHard_injective`, `translationMap` | `BijectiveTranslation.lean` | proved |
| Theorem 30 | `solutions_translatedHard`, `translate_isExactTransformation` | `BijectiveTranslation.lean` | proved |
| Def. 31 (alignment) | `Alignment` | `ConstructiveAbstraction.lean` | defined; cell maps read whole settings but only their cell |
| Rem. 32 (τ^π, ω^π; Eqs. 4, 5) | `Alignment.tau`, `Alignment.interventionMap`, `Alignment.omega` | `ConstructiveAbstraction.lean` | defined |
| Def. 33 (constructive abstraction) | `IsConstructiveAbstraction`, `isConstructiveAbstraction_iff` | `ConstructiveAbstraction.lean` | defined; agreement with Def. 25's commuting condition proved |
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
| Sec. 2.6, Fig. 3 (high-level interchange) | `figure3_high` | `Examples/HierarchicalEquality.lean` | proved |
| Sec. 2.6, network L (Fig. 2) and Eq. 7 | `network`, `alignment`, `algorithm_abstracts_network`, `network_iia_eq_one` | `Examples/HierarchicalEquality.lean` | proved for a small finite network with the same alignment structure; the printed network is not formalized (see notes) |
| Sec. 2.6, printed closed form under Fig. 2 | `printedClosedForm_ties`, `printedClosedForm_pos` | `Examples/HierarchicalEquality.lean` | proved: as printed, it gives the wrong label |
| Sec. 3.1 (modular features) | `IsModularFeatures`, `IsModularFeatures.isInterventionAlgebra`, `isModularFeatures_neurons` | `Methods/Features.lean` | defined; proved that modular features form an intervention algebra |
| Sec. 3.6 (feature learning as bijective translation) | `blockTranslation`, `blockTranslation_isExactTransformation`, `blockTranslation_isModularFeatures` | `Methods/Features.lean` | proved |
| Sec. 3.6.1, 3.6.3 (PCA, probes, DAS) | `rotation`, `rotationTranslation`, `rotationTranslation_isExactTransformation` | `Methods/Features.lean` | proved |
| Sec. 3.6.1 (sparse autoencoders) | `saeTranslation`, `sae_encoder_not_surjective` | `Methods/Features.lean` | proved: bijective only onto the encoder's range |
| Sec. 3.4 (activation patching) | `activationPatch`, `activationPatch_eq` | `Methods/Patching.lean` | proved: activation patching is interchange intervention |
| Def. 52 (total, direct, indirect effect) | `totalEffect`, `directEffect`, `indirectEffect` | `Methods/Patching.lean` | defined |
| Rem. 53 (complete mediation) | `NoDirectEffect`, `indirectEffect_eq_totalEffect`, `directEffect_eq_zero`, `totalEffect_eq_direct_add_indirect` | `Methods/Patching.lean` | proved, with "no direct edge" stated as a behavioral condition |
| Sec. 3.4.2 (path patching) | `pathPatch`, `pathPatch_isRecursiveInterchange` | `Methods/Patching.lean` | defined; proved to be a recursive interchange intervention |
| Sec. 3.5 (ablations) | `constantAblation`, `severConnections`, `severConnections_none`, `severConnections_all_into` | `Methods/Ablation.lean` | defined and basic facts proved |
| Sec. 3.5 (collider abstraction) | `collider`, `AblationStudy.tau`, `collider_correspond_input`, `collider_correspond_ablated_iff` | `Methods/Ablation.lean` | proved for every output mechanism; one implicit condition made explicit (see findings) |
| Sec. 3.5.1, 3.5.2 (concept erasure, sub-circuits) | `erasureMechanism`, `subcircuitMechanism` | `Methods/Ablation.lean` | defined as instances of the collider |
| Sec. 3.7 (steering) | `steer`, `steer_mul`, `steer_zero`, `steer_mul_self_ne` | `Methods/Steering.lean` | proved |
| Sec. 3.7 (interchange cannot move an input-invariant variable) | `IsInputInvariant`, `solve_interchange_of_inputInvariant`, `Knob.knob_interchange_no_effect`, `Knob.knob_steer_changes_output` | `Methods/Steering.lean` | proved |
