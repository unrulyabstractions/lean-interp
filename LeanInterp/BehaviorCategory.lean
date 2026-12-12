import LeanInterp.BehaviorCategory.Basic
import LeanInterp.BehaviorCategory.Invariants
import LeanInterp.BehaviorCategory.Alteration
import LeanInterp.BehaviorCategory.Instances
import LeanInterp.BehaviorCategory.Bridge

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# The category of behavior characterizations

One object recurs across the library: a behavior characterization `B : Y → [0, 1]^n`. This
folder makes it the object of a category whose morphisms re-encode the axes, and uses the
category to unify results. See `STATUS.md` in this folder.

* `Basic`: the category `CharCat Y`, the re-encodings (permute, duplicate, negate, halve, any
  affine map into `[0, 1]`), isomorphisms as bijective re-encodings, naturality of the default
  behavior, and pullback along a map of response spaces.
* `Invariants`: a statistic is invariant under a class of morphisms exactly when it factors
  through the quotient; the invariance table of deviance, profile entropy, covariance rank and
  whitened deviance.
* `Alteration`: one theorem, axis shift `≤ TV ≤ √(KL/2)`, and its pushforward along Lipschitz
  morphisms.
* `Instances`: four alteration bounds of the library proved from the one theorem.
* `Bridge`: the characterizations of Homogenization, covert differential treatment and swarm
  collusion as objects, with example morphisms.
-/
