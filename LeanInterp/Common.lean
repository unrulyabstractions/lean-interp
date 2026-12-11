import LeanInterp.Common.DStoch
import LeanInterp.Common.Expectation
import LeanInterp.Common.LawvereMetric
import LeanInterp.Common.Information

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Shared foundations

Definitions used by more than one paper's formalization live here, so that each concept is
defined once. Files in `LeanInterp/Common/` import only Mathlib.

* `DStoch`: discrete stochastic maps, the Kleisli category of `PMF`, as a Markov category.
* `Expectation`: expected values under discrete distributions.
* `LawvereMetric`: Lawvere metric spaces (distances in `[0, ∞]` with the triangle inequality,
  symmetry optional), their links to Mathlib's extended metric spaces, the bijection
  `-ln : [0, 1] → [0, ∞]`, and the log-ratio distance with its Yoneda lemma.
* `Information`: Shannon, Tsallis, KL, Jensen-Shannon and total variation on finite
  distributions.
-/
