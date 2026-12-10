import LeanInterp.CausalAbstraction.InterventionAlgebra.Hard
import LeanInterp.CausalAbstraction.InterventionAlgebra.Words
import LeanInterp.CausalAbstraction.InterventionAlgebra.Soft

/-!
# Intervention algebras (Geiger et al., Section 2.2)

Hard interventions have a simple algebra under composition. Interventions on different variables
commute. A second intervention on the same variable erases the first. Section 2.2 calls any
structure with exactly this algebra an **intervention algebra** (Definition 15). It shows that
the two laws characterize it (Theorem 20) and that atomic soft interventions also generate an
intervention algebra (Theorem 21).

This file gathers the three parts.

* `InterventionAlgebra.Hard`: the hard interventions `Φ`, their universal property, Definitions 15
  and 24, and the comparison of syntax with functions.
* `InterventionAlgebra.Words`: Definitions 17 and 18, Lemma 19 and Theorem 20.
* `InterventionAlgebra.Soft`: Theorem 21, and a proof that its closure must contain the identity.
-/
