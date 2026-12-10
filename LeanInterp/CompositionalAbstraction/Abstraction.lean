import LeanInterp.CompositionalAbstraction.Abstraction.Basic
import LeanInterp.CompositionalAbstraction.Abstraction.Sharp
import LeanInterp.CompositionalAbstraction.Abstraction.Span

/-!
# Abstraction between models (Lorenz and Tull, arXiv:2602.16612, Section 4)

This file gathers the parts of Section 4 and of Appendix F.1.

* `Abstraction/Basic.lean`: type alignments (Definition 14), consistency (Equation (15)),
  downward abstractions (Definition 15), upward abstractions (Definition 16), and their
  composition (Proposition 17).
* `Abstraction/Sharp.lean`: from abstract to concrete queries (Proposition 18).
* `Abstraction/Span.lean`: an upward abstraction is a pair of downward abstractions
  (Proposition 78, Appendix F.1).
-/
