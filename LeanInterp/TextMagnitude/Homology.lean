import LeanInterp.TextMagnitude.Homology.Generators
import LeanInterp.TextMagnitude.Homology.Faces
import LeanInterp.TextMagnitude.Homology.Complex
import LeanInterp.TextMagnitude.Homology.ChainComplex
import LeanInterp.TextMagnitude.Homology.Degree0
import LeanInterp.TextMagnitude.Homology.Degree1
import LeanInterp.TextMagnitude.Homology.Vanishing
import LeanInterp.TextMagnitude.Homology.EulerCharacteristic
import LeanInterp.TextMagnitude.Homology.Examples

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
* `ChainComplex`: the complex at each length as a Mathlib `ChainComplex (ModuleCat ℤ) ℕ`.
* `Degree0`: `H_{0,0}` is free on the texts and `H_{0,ℓ} = 0` for `ℓ > 0`.
* `Degree1`: `H_{1,ℓ}` is free on the covering pairs `x ⋖ y` with `d(x, y) = ℓ`.
* `Vanishing`: `H_{k,ℓ} = 0` for `k ≥ 2`, the paper's conjecture, by a contracting homotopy.
* `EulerCharacteristic`: the magnitude function as a weighted sum of Euler characteristics
  (Proposition 3.14) and Equation 14.
* `Examples`: sanity checks on the random model with two tokens and cutoff `3`: a nonzero
  `H_1`, a nonzero `MC_2` with `H_2 = 0`, and a nonzero `H_{0,0}`.

Remark 3.15 opens with commentary: Proposition 3.14 links entropy to topological invariants,
as in other cited work. That paragraph states no result, so there is nothing to formalize. The
rest of Remark 3.15 is formalized: items 1 and 2 (`Degree0`, `Degree1`), Equation 14
(`EulerCharacteristic`) and the closing conjecture (`Vanishing`).
-/
