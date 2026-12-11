import LeanInterp.CategoricalLyapunov.Posetal
import LeanInterp.CategoricalLyapunov.Setting
import LeanInterp.CategoricalLyapunov.Stability
import LeanInterp.CategoricalLyapunov.Converse
import LeanInterp.CategoricalLyapunov.TypeSetting
import LeanInterp.CategoricalLyapunov.Discrete
import LeanInterp.CategoricalLyapunov.DiscreteExample
import LeanInterp.CategoricalLyapunov.Classical
import LeanInterp.CategoricalLyapunov.ContinuousExample
import LeanInterp.CategoricalLyapunov.Errata
import LeanInterp.CategoricalLyapunov.Coalgebra
import LeanInterp.CategoricalLyapunov.MonoidalSetting
import LeanInterp.CategoricalLyapunov.ConverseSystems
import LeanInterp.CategoricalLyapunov.OpenResults
import LeanInterp.CategoricalLyapunov.DiscreteSystems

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
* `TypeSetting`: the setting in sets for a metric space, with time `ℕ` or `ℝ≥0` and stable object
  `ℝ≥0` (Paper I, Section 4.1).
* `Discrete`: discrete-time stability, Lemma 5 and Proposition 2 (Paper I, Section 4.2).
* `DiscreteExample`: a plane map where the norm is not a Lyapunov function but another one is.
* `Classical`, `ContinuousExample`: the vector field test `V̇ ≤ 0` for flows (Paper I,
  Proposition 3) and the flow of `ẋ = -x` with Lyapunov function `x²`.
* `Errata`: Lean counterexamples to statements of the papers that fail as written.
* `Coalgebra`: settings for dynamic stability, systems as Mathlib coalgebras, and the Lyapunov
  theorem on trajectories (Paper II, Sections 3 and 4).
* `MonoidalSetting`: the richer monoidal setting, solutions, and the Lyapunov theorem for systems
  (Paper II, Section 5).
* `ConverseSystems`: `T`-complete systems, the converse setting and the converse Lyapunov theorem
  for systems (Paper II, Sections 6.2 and 7).
* `OpenResults`: statements of Paper II (Section 6, Lemmas 7.4 and 7.5) that are not proved here.
* `DiscreteSystems`: discrete-time systems as coalgebras of the identity functor; all settings and
  theorems of Paper II instantiate there.
-/
