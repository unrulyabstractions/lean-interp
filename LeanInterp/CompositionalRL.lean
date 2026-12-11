import LeanInterp.CompositionalRL.FinDist
import LeanInterp.CompositionalRL.Category
import LeanInterp.CompositionalRL.SetPushout
import LeanInterp.CompositionalRL.Subprocess
import LeanInterp.CompositionalRL.Pushout
import LeanInterp.CompositionalRL.PushoutProps
import LeanInterp.CompositionalRL.PullbackDist
import LeanInterp.CompositionalRL.Pullback
import LeanInterp.CompositionalRL.StaticObstacles
import LeanInterp.CompositionalRL.Value
import LeanInterp.CompositionalRL.GlueOptimal
import LeanInterp.CompositionalRL.ZigZag
import LeanInterp.CompositionalRL.Symmetry
import LeanInterp.CompositionalRL.Embedding
import LeanInterp.CompositionalRL.MorphismValue
import LeanInterp.CompositionalRL.ExamplesZigZag
import LeanInterp.CompositionalRL.ExamplesObstacles
import LeanInterp.CompositionalRL.ExamplesPullback

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Categorical semantics of compositional reinforcement learning

Bakirtzis, Savvas and Topcu, *Categorical Semantics of Compositional Reinforcement Learning*,
JMLR 26 (2025), arXiv 2208.13687. Each file's module docstring names the paper section it
follows, and `CompositionalRL/STATUS.md` lists every claim with its status.

* `FinDist`, `Category`: finitely supported distributions and the category of MDPs (Definitions
  1 to 3, Proposition 5).
* `SetPushout`, `Subprocess`: pushouts of sets, subprocesses, the maximal subprocess and
  puncturing (Definition 6, Proposition 7, Definition 22).
* `Pushout`, `PushoutProps`: pushouts and finite colimits (Theorem 19, Proposition 20,
  Corollary 21).
* `PullbackDist`, `Pullback`, `StaticObstacles`: pullbacks and conditional independence
  (Theorem 8, Propositions 9, 11, 12, Definition 10, Proposition 24).
* `Value`, `GlueOptimal`, `ZigZag`: optimal values, gluing, zig-zags and Theorem 25.
* `Symmetry`: the quotient by a group of symmetries (Proposition 26).
* `Embedding`, `MorphismValue`: the shared finite MDP as a paper MDP, and values along morphisms.
* `Examples*`: concrete instances and counterexamples.

Bridges are in `LeanInterp/Bridges/CompositionalRL*.lean`.
-/
