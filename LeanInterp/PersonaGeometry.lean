import LeanInterp.PersonaGeometry.CastStatistics
import LeanInterp.PersonaGeometry.BehaviorMetrics
import LeanInterp.PersonaGeometry.Readings
import LeanInterp.PersonaGeometry.Rigidity
import LeanInterp.PersonaGeometry.Contraction
import LeanInterp.PersonaGeometry.Invariance
import LeanInterp.PersonaGeometry.Counterexamples
import LeanInterp.PersonaGeometry.RoleDecomposition
import LeanInterp.PersonaGeometry.Examples

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Breaking Character: persona geometry and behavior metrics

Rios-Sialer, *Breaking Character: Tracking Emergent Misalignment through Persona Space*
(IASEAI '27), and the LessWrong post *Persona Corruption and Role Miscasting in Emergent
Misalignment* (4 August 2026). See `STATUS.md` in this folder.

* `CastStatistics`: mean, variance, covariance, standard deviation and median over a cast of roles.
* `BehaviorMetrics`: the rates `M`, `B`, `C`, `U`, `G` of Eqs. 2 to 5 and their properties.
* `Readings`: the assistant axis (Eq. 1), drifts and the six readings (Eqs. 6 to 12), and the
  parameter-space cosines (Eq. 13).
* `Rigidity`: a translation gives the rigid values; rigid motions and the converse.
* `Contraction`: what the axial contraction measures, with an exact variance identity.
* `Invariance`: translations, isometries, scalings and common shifts.
* `Counterexamples`: a rotation, a shear, a common shift and a contraction on small casts.
* `RoleDecomposition`: the LessWrong post's decomposition into role elicitation and behavior per
  role.
* `Examples`: sanity checks for every theorem with a hypothesis.
-/
