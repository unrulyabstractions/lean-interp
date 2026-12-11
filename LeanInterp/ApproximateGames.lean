import LeanInterp.ApproximateGames.Basic
import LeanInterp.ApproximateGames.SelectionMap
import LeanInterp.ApproximateGames.Nash
import LeanInterp.ApproximateGames.OpenGame
import LeanInterp.ApproximateGames.Metric

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Approximate game theory

Ghani, *A Category Theoretic Approach to Compositional Approximation in Game Theory*
(arXiv 2509.20932, ACT 2024, EPTCS 429). See `ApproximateGames/STATUS.md` for the map from the
paper to Lean.

* `Basic`: selection functions, the approximation `T_ε`, its graded structure, and `T_ε argmax`.
* `SelectionMap`: short lenses, maps of selection functions, functoriality of `T_ε`.
* `Nash`: the Nash product, and `T_ε (G ⊗ H) = T_ε G ⊗ T_ε H`.
* `OpenGame`: open games, their approximation, the Nash tensor, sequential composition.
* `Metric`: the distance between selection functions and the Nash-product bound.
-/
