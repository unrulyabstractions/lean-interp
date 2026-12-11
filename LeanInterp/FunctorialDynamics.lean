import LeanInterp.FunctorialDynamics.Basic
import LeanInterp.FunctorialDynamics.Examples
import LeanInterp.FunctorialDynamics.Stochastic
import LeanInterp.FunctorialDynamics.Eventuality
import LeanInterp.FunctorialDynamics.Convergence
import LeanInterp.FunctorialDynamics.TypeNbhd
import LeanInterp.FunctorialDynamics.TopConvergence
import LeanInterp.FunctorialDynamics.Lyapunov
import LeanInterp.FunctorialDynamics.LyapunovExample

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Dynamical systems as functorial realisations of abstract evolution shapes

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455). See `STATUS.md` in this folder for the list of results and their status.

A closed dynamical system is a functor `X : S ⥤ C` from a small category `S` of abstract
evolutions into a coefficient category `C` of state spaces.

* `Basic`: systems, subsystems, invariant subsystems, equilibria, limits and orbits (Sections 2.1,
  3.1, 3.2).
* `Examples`: autonomous, semiflow, free-monoid, non-autonomous and switched systems (Sections 2.2
  to 2.4).
* `Stochastic`: Markov chains as functors into `DStoch`, stationary distributions as invariant
  states (Section 2.5).
* `Eventuality`: cosieves, eventuality filters, eventual absorption (Section 3.3).
* `Convergence`: neighbourhood filters and convergence (Definitions 3.14 to 3.17).
* `TypeNbhd`, `TopConvergence`: subobjects in `Type` and Example 3.18.
* `Lyapunov`: Lyapunov stability, bases, categorical Lyapunov functions, decay (Section 4).
* `LyapunovExample`: Example 4.12 on a concrete system.
-/
