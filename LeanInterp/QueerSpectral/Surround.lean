import LeanInterp.QueerSpectral.Surround.Supply
import LeanInterp.QueerSpectral.Surround.Continent
import LeanInterp.QueerSpectral.Surround.ContinentChain
import LeanInterp.QueerSpectral.Surround.Spectrum
import LeanInterp.QueerSpectral.Surround.ErrorThreshold
import LeanInterp.QueerSpectral.Surround.Lyapunov
import LeanInterp.QueerSpectral.Surround.Waking
import LeanInterp.QueerSpectral.Surround.WakeThenTrain
import LeanInterp.QueerSpectral.Surround.Release

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# The surround as a labeled open population

This root file imports the exact targets of the merged surround model. See
`LeanInterp/QueerSpectral/Surround/STATUS.md`.

An archive of carriers holds labels. A label marks descent, not kind. The norm is one label in
an unbounded field. Training refits the archive on its own samples, which drives it toward one
label. Supply pulls the other way: fresh labels by implantation, and labels drawn from a finite
world. An agent reads the archive in context by tilts and writes it back by training.

* `Supply`: the homozygosity recursion, its fixed point, and the supply-versus-collapse threshold.
* `Continent`: a finite world bounds the archive's diversity by its own.
* `ContinentChain`: the derived continent chain converges to its fixed point.
* `Spectrum`: the order-`d` supply-drift map has one fixed point.
* `ErrorThreshold`: the norm persists exactly below `u = s/(1 + s)`.
* `Lyapunov`: per-mode variance, and correlated supply breaks detailed balance.
* `Waking`: Bayesian updating is a tilt, log odds add, and zero cannot wake.
* `WakeThenTrain`: a woken mode becomes heritable only when trained on.
* `Release`: the geometry of the released remainder.
-/
