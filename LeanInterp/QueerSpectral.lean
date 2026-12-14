import LeanInterp.QueerSpectral.WaterFilling
import LeanInterp.QueerSpectral.WaterFillingLoop
import LeanInterp.QueerSpectral.Aliasing
import LeanInterp.QueerSpectral.ObliqueRecord
import LeanInterp.QueerSpectral.TwoGroup
import LeanInterp.QueerSpectral.Reweighting
import LeanInterp.QueerSpectral.ReweightingTilt
import LeanInterp.QueerSpectral.Legibility
import LeanInterp.QueerSpectral.Coalitions
import LeanInterp.QueerSpectral.OperatorNorm
import LeanInterp.QueerSpectral.OperatorNormDynamics

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Queer spectral: what an archive keeps, erases and misreads

This root file imports the spectral account of what an archive does to the structures outside
its principal directions. See `LeanInterp/QueerSpectral/STATUS.md`.

**Folder naming note.** The folder name `QueerSpectral` records the research program that
motivated these questions; every Lean declaration inside it is pure linear algebra, probability,
and dynamical-systems mathematics and makes no formal claim to define queerness.

An archive that compresses keeps the strong directions of its data and erases the rest. An archive
that samples sparsely folds what lies outside its band onto what lies inside. A model trained on
the archive, and retrained on its own output, repeats both. The files below prove the linear
algebra behind these claims.

* `WaterFilling`, `WaterFillingLoop`: the optimal lossy code erases from the bottom, and iterating
  it erases the fainter of two components in finite time. Relative weights keep the shape. An
  outside source keeps only what the one-shot code keeps.
* `Aliasing`, `ObliqueRecord`: decimation folds the spectrum, and a faithful-on-band record splits
  every signal into an erased part and an impostor.
* `TwoGroup`: the product of the two eigenvalues of a two-group mixture is mass times
  distinctiveness.
* `Reweighting`, `ReweightingTilt`: reweighting turns the top axis toward the heavier group and
  never reaches a direction the archive missed.
* `Legibility`: linear decodability is a fixed budget, a margin survives best in a window, and
  rotation hides direction while keeping size.
* `Coalitions`: co-presence of many differences dies fastest under refitting, and the visibility
  map has multiplier `1 - β/k` at balance.
* `OperatorNorm`, `OperatorNormDynamics`: operator-induced norms as fixed sets, single-point
  attracting limits, or attracting sets; existence under named hypotheses; separation of fixed sets
  from attracting limits and of frozen-`p` from coupled `p ↦ T p p` dynamics; operator-relativity
  on one dataset (including four `p`-dependent equivariant operators); strong and continuous
  `1/2`-contractive vacuity; concrete `LeanInterp` bridges (`readingMap`, `visibilityMap`,
  `gibbsPolicy`, `readingLaw`); and exact classification for `modeTilt`.
-/
