import LeanInterp.ConstructiveAbstraction.SCM
import LeanInterp.ConstructiveAbstraction.WellDefined
import LeanInterp.ConstructiveAbstraction.Block
import LeanInterp.ConstructiveAbstraction.Linear
import LeanInterp.ConstructiveAbstraction.Examples.Retail
import LeanInterp.ConstructiveAbstraction.Nonlinear
import LeanInterp.ConstructiveAbstraction.Theorem5
import LeanInterp.ConstructiveAbstraction.Theorem6
import LeanInterp.ConstructiveAbstraction.AuditEdit
import LeanInterp.ConstructiveAbstraction.Stochastic
import LeanInterp.ConstructiveAbstraction.Bridge

-- This project does not use Mathlib's copyright-header convention.
set_option linter.style.header false

/-!
# Constructive causal abstraction (Zhu, Garrido Mejia and Janzing, arXiv:2611.31795)

This is the root of the formalization of *Constructive Causal Abstraction and a Case Study in
Mechanistic Interpretability*. Read `ConstructiveAbstraction/STATUS.md` first: it maps every
definition and result of the paper to its Lean name and says what is proved.

* `SCM.lean`: Section 3, structural causal models, solutions and interventions.
* `WellDefined.lean`: Section 4 and Theorem 4, implementations, well-defined macro interventions
  and macro models.
* `Block.lean`: Assumption 2 and interventions on one block of micro variables.
* `Linear.lean`: Section 5, the linear case: Proposition 1, Theorems 2 and 3, Remark 2.
* `Examples/Retail.lean`: the motivating example of Section 4, ill-defined without the macro
  noise and well-defined with it.
* `Nonlinear.lean`: Section 6 and Appendix C.5, the calculus and algebra of the ODE construction
  of implementations (Theorem 5).
* `Theorem5.lean`: Appendices A and C.5, existence of the ODE solution, Theorem 5 in full and the
  correctness of Algorithm 1.
* `Theorem6.lean`: Appendix C.5, the accuracy of a numerical implementation, with the Euler-scheme
  corollaries.
* `Analysis/PseudoInverse.lean`, `Analysis/GlobalODE.lean`, `Analysis/Euler.lean`: general analysis
  that Mathlib lacks: smoothness of the pseudo-inverse under constant rank, global existence for
  ODEs with linear growth, and the global error of the explicit Euler scheme.
* `AuditEdit.lean`: Section 7, auditing versus editing, the interpretability illusion, and the
  least-squares residual.
* `Stochastic.lean`: Remark 1, the stochastic macro intervention `do(X ∼ ρ_{X | p(X) = x̄})`.
* `Bridge.lean`: the links to Geiger et al. (`LeanInterp/CausalAbstraction`) and to Lorenz and
  Tull (`LeanInterp/CompositionalAbstraction`).
-/
