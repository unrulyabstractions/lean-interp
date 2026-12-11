import LeanInterp.External.SLT.SubGaussian
import LeanInterp.External.RLTheory.Convergence
import LeanInterp.External.TorchLean.MDP

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Declarations ported from external Lean libraries

Each file here ports a few declarations from a library listed in `external/README.md`, adapted to
our Mathlib. The module docstring of each file names the original library, its license and what
changed. Files import only Mathlib.

* `SLT.SubGaussian`: sub-Gaussian random variables, from AI4SLT (Apache-2.0).
* `RLTheory.Convergence`: the Robbins-Siegmund theorem, from rl-theory-in-lean (MIT).
* `TorchLean.MDP`: discounted MDPs and Bellman operators, from TorchLean (MIT).
-/
