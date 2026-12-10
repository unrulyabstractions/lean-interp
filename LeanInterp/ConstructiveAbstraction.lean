import LeanInterp.ConstructiveAbstraction.SCM
import LeanInterp.ConstructiveAbstraction.WellDefined

/-!
# Constructive causal abstraction (Zhu, Garrido Mejia and Janzing, arXiv:2611.31795)

This is the root of the formalization of *Constructive Causal Abstraction and a Case Study in
Mechanistic Interpretability*. Read `ConstructiveAbstraction/STATUS.md` first: it maps every
definition and result of the paper to its Lean name and says what is proved.

* `SCM.lean`: Section 3, structural causal models, solutions and interventions.
* `WellDefined.lean`: Section 4 and Theorem 4, implementations, well-defined macro interventions
  and macro models.
-/
