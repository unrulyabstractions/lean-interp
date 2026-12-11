import LeanInterp.AbstractionNetworks.GaussianMixture
import LeanInterp.AbstractionNetworks.MCM
import LeanInterp.AbstractionNetworks.CLCA
import LeanInterp.AbstractionNetworks.Interlacing
import LeanInterp.AbstractionNetworks.NetworkSheaf
import LeanInterp.AbstractionNetworks.CAN
import LeanInterp.AbstractionNetworks.Components
import LeanInterp.AbstractionNetworks.Examples
import LeanInterp.AbstractionNetworks.Counterexamples
import LeanInterp.AbstractionNetworks.Diffusion
import LeanInterp.AbstractionNetworks.ConstantSheaf
import LeanInterp.AbstractionNetworks.MeanConvergenceSpectral
import LeanInterp.AbstractionNetworks.MeanConvergence
import LeanInterp.AbstractionNetworks.Theorem25Counterexample
import LeanInterp.AbstractionNetworks.Theorem25Covariance
import LeanInterp.AbstractionNetworks.Bridge
import LeanInterp.AbstractionNetworks.CK
import LeanInterp.AbstractionNetworks.CKExamples
import LeanInterp.AbstractionNetworks.Theorem17
import LeanInterp.AbstractionNetworks.Smoothness
import LeanInterp.AbstractionNetworks.Learning
import LeanInterp.AbstractionNetworks.Wasserstein
import LeanInterp.AbstractionNetworks.Sanity

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Networks of causal abstractions (D'Acunto, Di Lorenzo and Barbarossa, arXiv:2509.25236)

The paper connects many causal models of one phenomenon, each at its own level of detail, into a
network. Each node is an agent with a mixture causal model; each edge is a constructive linear
causal abstraction between two agents. The network becomes a network sheaf, and the agents'
causal knowledge diffuses over it towards a global section.

Read `AbstractionNetworks/STATUS.md` first. The files, in reading order:

* `GaussianMixture`: Gaussian mixtures by their parameters, and how mixture moments transform
  under a linear map (Section 4, Equation 78).
* `MCM`: mixture causal models (Definition 1), their category-theoretic form (Definitions 2 and 4).
* `CLCA`: constructive linear causal abstraction, the Stiefel condition, Lemmas 6 and 22,
  Corollary 24.
* `NetworkSheaf`: network sheaves with real stalks, the coboundary, the sheaf Laplacian and its
  spectrum (Section 6.3, in general).
* `CAN`: the causal abstraction network as a network sheaf (Sections 6.1 to 6.5).
* `Examples`: small networks with explicit matrices, including networks that show where
  Theorems 16 and 17 need Definition 7 and the wedge behind the failure of Theorem 20.
* `Diffusion`: heat diffusion and the step-size criterion, convergence of the mean dynamics to the
  projection onto the global sections, and the counterexample to Theorem 25 (Sections 6.5, 6.6).
* `ConstantSheaf`: the weighted graph of a network, and the constant sheaf, whose sheaf Laplacian
  and normalized Laplacian (Equation 37) are the shared graph Laplacians of
  `LeanInterp/Common/GraphLaplacian.lean`.
* `CK`: diffusion of causal knowledge as probability measures (Equations 19 to 22 and 28), Lemma 18,
  Theorem 19 and the failure of Theorem 20 as stated.
* `Smoothness`: the precise claims of Section 6.7 and the smoothness functional of Section 6.8
  (Remark 26).
* `Learning`: the definitions and structural claims of Section 7 (couplings, Problem (P1),
  compositionality).
* `Bridge`: CLCA against the linear constructive abstraction of Zhu et al.; the paper's CLCA on
  laws does not determine interventions.
* `Sanity`: the hypotheses of the main theorems hold in non-degenerate examples.
-/
