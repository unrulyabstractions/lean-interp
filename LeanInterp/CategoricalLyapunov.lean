import LeanInterp.CategoricalLyapunov.Posetal
import LeanInterp.CategoricalLyapunov.Setting
import LeanInterp.CategoricalLyapunov.Stability
import LeanInterp.CategoricalLyapunov.Converse

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Categorical Lyapunov theory

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows* (arXiv 2502.15276),
and Ames, Mattenet, Moeller, *Categorical Lyapunov Theory II: Stability of Systems*
(arXiv 2505.22968). See `STATUS.md` in this folder for the list of results and their status.

* `Posetal`: posetal objects and class K morphisms (Paper I, Section 2.2).
* `Setting`: settings for stability, norms, positive definite morphisms (Paper I, Section 2).
* `Stability`: flows, equilibria, stability, Lyapunov morphisms, and the categorical Lyapunov
  theorem (Paper I, Section 3).
* `Converse`: local suprema and the converse Lyapunov theorem (Paper I, Section 3.3).
-/
