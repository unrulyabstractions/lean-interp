import LeanInterp.CompositionalAbstraction.Semantics
import LeanInterp.CompositionalAbstraction.Model
import LeanInterp.CompositionalAbstraction.Abstraction
import LeanInterp.CompositionalAbstraction.Examples.Toy

/-!
# Causal and compositional abstraction (Lorenz and Tull, arXiv:2602.16612)

Root of the formalization of *Causal and Compositional Abstraction* (Robin Lorenz and Sean Tull,
2026). See `LeanInterp/CompositionalAbstraction/STATUS.md` for a map from every definition and
result of the paper to its Lean name.

* `Semantics`: the semantics categories of Section 2. Copy-discard and Markov categories come from
  Mathlib; this file adds functions (`Type`) as a Markov category and sharp states.
* `Model`: signatures, models of queries, compositional models, abstract queries (Section 3).
* `Abstraction`: type alignments, downward and upward abstractions, their composition, the
  natural-transformation reading, Propositions 17, 18 and 78 (Section 4, Appendix F.1).
* `Examples.Toy`: a downward abstraction between two tiny function models.
-/
