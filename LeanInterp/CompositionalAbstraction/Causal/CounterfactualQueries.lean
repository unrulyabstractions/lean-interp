import LeanInterp.CompositionalAbstraction.Causal.CounterfactualQueries.Basic
import LeanInterp.CompositionalAbstraction.Causal.CounterfactualQueries.Downward
import LeanInterp.CompositionalAbstraction.Causal.CounterfactualQueries.Upward

/-!
# Counterfactual abstraction as a downward and an upward abstraction (Lorenz and Tull, Section 5.4)

The paper is Lorenz and Tull, arXiv:2602.16612.

This file gathers the parts of Section 5.4.

* `CounterfactualQueries/Basic.lean`: the signature `L3(E)` of counterfactual queries, its models
  given by FCMs (Equation (30)), and the type alignment and query map (Equation (32)) of a cell
  alignment.
* `CounterfactualQueries/Downward.lean`: Proposition 36, a counterfactual abstraction is a
  downward abstraction; and Corollary 37, the upward abstraction between concrete queries.
* `CounterfactualQueries/Upward.lean`: Corollary 38, Q-τ consistency as an upward abstraction.
-/
