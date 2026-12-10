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
