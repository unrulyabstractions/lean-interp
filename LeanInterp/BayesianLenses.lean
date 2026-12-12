import LeanInterp.BayesianLenses.Inversion
import LeanInterp.BayesianLenses.Composition
import LeanInterp.BayesianLenses.Deterministic
import LeanInterp.BayesianLenses.Lens
import LeanInterp.BayesianLenses.Games
import LeanInterp.BayesianLenses.Examples
import LeanInterp.BayesianLenses.ChainRule

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Bayesian lenses (Smithe)

Formalization of the core of Toby St Clere Smithe, *Mathematical Foundations for a Compositional
Account of the Bayesian Brain* (thesis, arXiv:2212.12538), Chapter 4, and of the companion paper
*Bayesian Updates Compose Optically* (arXiv:2006.01631). See `BayesianLenses/STATUS.md`.

* `Inversion`: Bayesian inversion of a channel in `DStoch`, almost-equality, uniqueness up to
  almost-equality, the canonical inversion.
* `Composition`: Bayesian updates compose optically, `(d ∘ c)†_π ∼ c†_π ∘ d†_{c ∘ π}`.
* `Deterministic`: inverting a function conditions the prior on a fibre.
* `Lens`: the category of state-dependent lenses and of exact Bayesian lenses, and the almost
  sure section from channels.
* `Games`: the relative-entropy loss of an approximate inversion, zero exactly at the exact one.
* `Examples`: a noisy channel on `Bool` as a non-degenerate instance.
* `ChainRule`: the loss of a composite lens is at most the sum of the losses, for inversions of
  full support, and not without.
-/
