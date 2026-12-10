import LeanInterp.CausalAbstraction.CausalModel
import LeanInterp.CausalAbstraction.Intervention
import LeanInterp.CausalAbstraction.Recursive
import LeanInterp.CausalAbstraction.InterventionAlgebra
import LeanInterp.CausalAbstraction.ExactTransformation
import LeanInterp.CausalAbstraction.BijectiveTranslation
import LeanInterp.CausalAbstraction.ConstructiveAbstraction
import LeanInterp.CausalAbstraction.Approximate
import LeanInterp.CausalAbstraction.Interchange
import LeanInterp.CausalAbstraction.Examples.Interventions
import LeanInterp.CausalAbstraction.Examples.HierarchicalEquality

/-!
# Causal abstraction (Geiger et al., arXiv:2301.04709)

Root of the formalization of *Causal Abstraction: A Theoretical Foundation for Mechanistic
Interpretability* (JMLR 26, 2025). See `LeanInterp/CausalAbstraction/STATUS.md` for a map from
every definition and result of the paper to its Lean name.

* `CausalModel`: signatures, settings, causal models, solutions, the induced graph (Section 2.1).
* `Intervention`: hard and soft interventions, interventionals, their composition (Section 2.1).
* `Recursive`: acyclic models have exactly one solution, `Solve(M)` (Definition 8).
* `InterventionAlgebra`: intervention algebras, Lemma 19, Theorems 20 and 21 (Section 2.2).
* `ExactTransformation`: exact transformations and their composition (Section 2.3).
* `BijectiveTranslation`: bijective translations, Theorem 30 (Section 2.3.1).
* `ConstructiveAbstraction`: alignments, constructive abstraction, Proposition 40 (Sections 2.3.2, 2.3.3).
* `Approximate`: approximate transformation and graded faithfulness (Section 2.4).
* `Interchange`: interchange interventions and their accuracy (Section 2.5).
* `Examples.Interventions`: Example 1 (Section 2.1).
* `Examples.HierarchicalEquality`: the worked example of Section 2.6.
-/
