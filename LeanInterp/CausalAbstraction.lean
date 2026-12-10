import LeanInterp.CausalAbstraction.CausalModel
import LeanInterp.CausalAbstraction.Intervention
import LeanInterp.CausalAbstraction.Recursive
import LeanInterp.CausalAbstraction.InterventionAlgebra
import LeanInterp.CausalAbstraction.ExactTransformation
import LeanInterp.CausalAbstraction.BijectiveTranslation
import LeanInterp.CausalAbstraction.ConstructiveAbstraction
import LeanInterp.CausalAbstraction.FullConstructiveAbstraction
import LeanInterp.CausalAbstraction.Approximate
import LeanInterp.CausalAbstraction.Interchange
import LeanInterp.CausalAbstraction.Remarks
import LeanInterp.CausalAbstraction.Examples.Interventions
import LeanInterp.CausalAbstraction.Examples.HierarchicalEquality
import LeanInterp.CausalAbstraction.Examples.Maximum
import LeanInterp.CausalAbstraction.Examples.MaximumModels
import LeanInterp.CausalAbstraction.Examples.MaximumAbstraction
import LeanInterp.CausalAbstraction.Examples.MaximumValueMerge
import LeanInterp.CausalAbstraction.Examples.Approximation
import LeanInterp.CausalAbstraction.Examples.PrintedNetwork
import LeanInterp.CausalAbstraction.Examples.Rotation
import LeanInterp.CausalAbstraction.Examples.Digits
import LeanInterp.CausalAbstraction.Examples.BubbleSort
import LeanInterp.CausalAbstraction.Examples.BubbleSortModel
import LeanInterp.CausalAbstraction.Examples.BubbleSortPrinted
import LeanInterp.CausalAbstraction.Examples.BubbleSortMarginal
import LeanInterp.CausalAbstraction.Examples.NotConstructive
import LeanInterp.CausalAbstraction.Examples.RemarkChecks
import LeanInterp.CausalAbstraction.Methods.Behavioral
import LeanInterp.CausalAbstraction.Methods.Features
import LeanInterp.CausalAbstraction.Methods.Patching
import LeanInterp.CausalAbstraction.Methods.Mediation
import LeanInterp.CausalAbstraction.Methods.MediationRemark
import LeanInterp.CausalAbstraction.Methods.MediationExamples
import LeanInterp.CausalAbstraction.Methods.Concepts
import LeanInterp.CausalAbstraction.Methods.Ablation
import LeanInterp.CausalAbstraction.Methods.Steering

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Causal abstraction (Geiger et al., arXiv:2301.04709)

Root of the formalization of *Causal Abstraction: A Theoretical Foundation for Mechanistic
Interpretability* (JMLR 26, 2025). See `LeanInterp/CausalAbstraction/STATUS.md` for a map from
every definition and result of the paper to its Lean name.

* `CausalModel`: signatures, settings, causal models, solutions, the induced graph (Section 2.1).
* `Intervention`: hard and soft interventions, interventionals, their composition (Section 2.1).
* `Recursive`: acyclic models have exactly one solution, `Solve(M)` (Definition 8).
* `InterventionAlgebra`: intervention algebras, Lemma 19, Theorems 20 and 21 (Section 2.2), in
  three parts: `Hard`, `Words` and `Soft`.
* `ExactTransformation`: exact transformations and their composition (Section 2.3).
* `BijectiveTranslation`: bijective translations, Theorem 30 (Section 2.3.1).
* `ConstructiveAbstraction`: alignments, constructive abstraction, Proposition 40
  (Sections 2.3.2, 2.3.3).
* `FullConstructiveAbstraction`: Definition 33 with every condition of Definition 25.
* `Approximate`: approximate transformation and graded faithfulness (Section 2.4).
* `Interchange`: interchange interventions and their accuracy (Section 2.5).
* `Remarks`: Remarks 13, 42, 43 and 47, and graded faithfulness (Section 3.2).
* `Examples.Interventions`: Example 1 (Section 2.1).
* `Examples.HierarchicalEquality`: the worked example of Section 2.6.
* `Examples.Maximum`: Example 4 (Section 2.3.3), its real-number identities.
* `Examples.MaximumModels`, `Examples.MaximumAbstraction`, `Examples.MaximumValueMerge`: the
  models and alignments of Example 4, and why its value merge step fails.
* `Examples.Approximation`: Example 5 (Section 2.4).
* `Examples.PrintedNetwork`: the printed network of Figure 2 does not compute its closed form.
* `Examples.Rotation`: Example 3, a rotated conjunction (Section 2.3.1).
* `Examples.Digits`: Example 2, digit interventionals form an intervention algebra.
* `Examples.BubbleSort*`: the bubble sort model with infinitely many variables (Section 2.7).
* `Examples.NotConstructive`: Remark 34, an exact transformation with no alignment.
* `Examples.RemarkChecks`: the hypotheses of the remarks hold in the Section 2.6 example.
* `Methods.Behavioral`: LIME and integrated gradients (Section 3.3).
* `Methods.Features`: modular features and feature learning as bijective translation (3.1, 3.6).
* `Methods.Concepts`: the marginalized model and the effect of a real-world concept (3.3.3).
* `Methods.Patching`: activation patching, causal mediation, path patching (Section 3.4).
* `Methods.Mediation`: the three-variable chain model of Remark 53 abstracts the network.
* `Methods.MediationRemark`: Remark 53, complete mediation versus a missing direct edge.
* `Methods.MediationExamples`: three-neuron examples, the failed converse and cancellation.
* `Methods.Ablation`: ablation as abstraction by a collider (Section 3.5).
* `Methods.Steering`: activation steering (Section 3.7).
-/
