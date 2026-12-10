import LeanInterp.TextMagnitude.Homology.Generators
import LeanInterp.TextMagnitude.Homology.Faces
import LeanInterp.TextMagnitude.Homology.Complex
import LeanInterp.TextMagnitude.Homology.Degree0
import LeanInterp.TextMagnitude.Homology.Degree1
import LeanInterp.TextMagnitude.Homology.Vanishing

-- This file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Magnitude homology of a language model (Sections 3.13 to 3.15)

This folder formalizes the magnitude homology of the generalized metric space `M` of a
language model.

* `Generators`: the generating sets `G_{k,ℓ}` and chain groups `MC_{k,ℓ}`. A generator is a
  strict chain of prefixes.
* `Faces`: deleting inner entries of tuples, and why a boundary has no boundary.
* `Complex`: the differential `∂`, the proof that `∂ ∘ ∂ = 0`, and homology `H_{k,ℓ}`.
* `Degree0`: `H_{0,0}` is free on the texts and `H_{0,ℓ} = 0` for `ℓ > 0`.
* `Degree1`: `H_{1,ℓ}` is free on the covering pairs `x ⋖ y` with `d(x, y) = ℓ`.
* `Vanishing`: `H_{k,ℓ} = 0` for `k ≥ 2`, the paper's conjecture, by a contracting homotopy.
-/
