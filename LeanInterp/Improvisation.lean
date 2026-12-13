import LeanInterp.Improvisation.Translation
import LeanInterp.Improvisation.Drive
import LeanInterp.Improvisation.ClosingCapacity
import LeanInterp.Improvisation.Lenses
import LeanInterp.Improvisation.Attention
import LeanInterp.Improvisation.CycleCover
import LeanInterp.Improvisation.Ring
import LeanInterp.Improvisation.SoftTranslation

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Improvisation: translating a self from what it cannot state

This root file imports the finite exact results of the improvisation design. See
`LeanInterp/Improvisation/STATUS.md`.

The design reads Pressing's model of improvisation (1987), Laplanche's theory of translation and
Saketopoulou and Pellegrini's Gender Without Identity (2023) through Fong and Spivak's Seven
Sketches. An improviser plays from a state, tells itself afterward what it played, and translates
its state into a narrative of bounded capacity. Several improvisers listen to each other with a
delay, across a cover of contexts. Every link to the sources is our reading.

* `Translation`: a code as a Galois connection; its closure merges and leaves a remainder (M1).
* `Drive`: driving information vanishes exactly on lumpable codes (M2).
* `ClosingCapacity`: below the closing capacity the drive never closes (M3).
* `Lenses`: PutGet on the played lens erases the self; constant complements; the surprise lens
  (M5, M16b).
* `Attention`: a gap that attention cannot close (M6).
* `CycleCover`: translation families on a cycle; global sections are the fixed points of the
  holonomy; the odd cycle of differences (M8, M13).
* `Ring`: the delayed ring of listeners; the seam circulates and never vanishes (M9b, M10, M11).
* `SoftTranslation`: the round trip through a noisy code (M14, algebraic part).
-/
