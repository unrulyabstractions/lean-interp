import LeanInterp.SpectralIdentifiability.Basic
import LeanInterp.SpectralIdentifiability.Matching
import LeanInterp.SpectralIdentifiability.Spectrum
import LeanInterp.SpectralIdentifiability.Realisation
import LeanInterp.SpectralIdentifiability.RealisationExamples
import LeanInterp.SpectralIdentifiability.Averaged
import LeanInterp.SpectralIdentifiability.Estimator
import LeanInterp.SpectralIdentifiability.Perturbation
import LeanInterp.SpectralIdentifiability.Identifiability
import LeanInterp.SpectralIdentifiability.IdentifiabilityRate
import LeanInterp.SpectralIdentifiability.MatchingCounterexample
import LeanInterp.SpectralIdentifiability.MatchingCounterexampleSimple
import LeanInterp.SpectralIdentifiability.Minimax
import LeanInterp.SpectralIdentifiability.MedianOfMeans
import LeanInterp.SpectralIdentifiability.HeavyTailed
import LeanInterp.SpectralIdentifiability.Dissociation
import LeanInterp.SpectralIdentifiability.DissociationConverse
import LeanInterp.SpectralIdentifiability.DissociationExamples

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Spectral identifiability for mechanistic interpretability

Dhor and Chen, *Intrinsic Structure: Spectral Identifiability for Mechanistic Interpretability*
(arXiv 2608.10172). See `STATUS.md` in this folder for the list of results and their status.

A transformer's forward pass is a controlled dynamical system with depth as time. A finite
dictionary of observables that is invariant under the Koopman operator turns it into a linear
recurrence `Ψ(x_{ℓ+1}) = A Ψ(x_ℓ) + B u_ℓ`. The spectrum of `A` does not depend on the choice of
coordinates, can be estimated from calibration data, and, when `A` is not normal, is carried by
directions that differ from the principal directions of the activations.

* `Basic`: the depth recurrence, the Koopman operator, invariant dictionaries, finite
  realisations (Section 4).
* `Matching`, `Spectrum`: eigenvalue tuples, the optimal matching distance, the class
  `A(Δ, κ₀)` (Sections 3 and 6).
* `Realisation`, `RealisationExamples`, `Averaged`: uniqueness of the realisation, invariance
  under change of coordinates, the averaged Koopman operator (Section 5).
* `Estimator`: EDMDc and exact recovery (Section 4.3).
* `Perturbation`: least-squares stability and Bauer–Fike (Section 6.4 and 6.5).
* `Identifiability`, `IdentifiabilityRate`: Theorems 6.1 and 6.8, conditional on three named
  classical results; `MatchingCounterexample`, `MatchingCounterexampleSimple`: the uniqueness
  claim of Lemma 6.5 is false, also when the eigenvalues of `Â` are distinct.
* `Minimax`, `MedianOfMeans`, `HeavyTailed`: Theorems 7.1 and 7.2 (Section 7).
* `Dissociation`, `DissociationConverse`, `DissociationExamples`: Theorem 8.1, its converse
  under white noise, and counterexamples (Section 8).
-/
