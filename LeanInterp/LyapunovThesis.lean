import LeanInterp.LyapunovThesis.PathComplete
import LeanInterp.LyapunovThesis.Stability
import LeanInterp.LyapunovThesis.Observer
import LeanInterp.LyapunovThesis.PathCompleteExample
import LeanInterp.LyapunovThesis.Conservativeness
import LeanInterp.LyapunovThesis.MinLift
import LeanInterp.LyapunovThesis.ExtremalLift
import LeanInterp.LyapunovThesis.FiniteSets

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Lyapunov theory done categorically (Mattenet's thesis)

Sébastien Mattenet, *Lyapunov theory done categorically*, PhD thesis, UCLouvain, 2026 (not
redistributed here). See `STATUS.md` in this folder for the list of results and their status.

* `PathComplete`, `Stability`, `Observer`, `PathCompleteExample`: Chapter 9, path-complete
  Lyapunov functions (switched systems, graphs, Theorem 9.0.1, stability, a two-matrix example).
* `Conservativeness`, `MinLift`, `ExtremalLift`: Chapter 9, the conservativeness order, the
  min-lift, extremal lifts and the key lemma.
* `FiniteSets`: Chapter 2, the skeleton of finite sets, its product and monoidal structure, and
  actions of cyclic monoids.
-/
