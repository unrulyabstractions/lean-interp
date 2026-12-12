import LeanInterp.Coherence.Basic
import LeanInterp.Coherence.Information
import LeanInterp.Coherence.Martingale
import LeanInterp.Coherence.Moments
import LeanInterp.Coherence.Kleisli

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Coherence with Mathlib

The repository defines several standard objects on its own, as finite sums on finite sets.
Mathlib defines the same objects with measures and integrals. Each file here proves that a
home-made definition agrees with its Mathlib counterpart, or proves the exact relation and a
counterexample where the conventions differ.

* `Basic`: finite distributions as Mathlib measures. Weights, integrals as weighted sums, and
  absolute continuity as an inclusion of zero sets.
* `Information`: our KL divergence is Mathlib's `InformationTheory.klDiv` when `P ≪ Q`; Mathlib's
  is `∞` otherwise, where ours can even be negative. Mathlib's `tvDist` is twice our total
  variation.
* `Martingale`: our conditional expectation on a prefix filtration is a version of Mathlib's
  `condExp`; our martingales are exactly Mathlib's; our supermartingales are Mathlib's, and the
  converse needs full support.
* `Moments`: our expectation, variance, covariance and product laws are Mathlib's integral,
  `variance`, `covariance` and `Measure.pi`. Our Shannon entropy is the formula of the PFR
  project's `measureEntropy`.
* `Kleisli`: the category of channels `DStoch` is Mathlib's `KleisliCat PMF`.
-/
