import LeanInterp.Common.DStoch
import LeanInterp.Common.Expectation
import LeanInterp.Common.LawvereMetric
import LeanInterp.Common.Information
import LeanInterp.Common.Spectral
import LeanInterp.Common.GraphLaplacian
import LeanInterp.Common.LinearSCM
import LeanInterp.Common.MDP
import LeanInterp.Common.MDPEpisodic
import LeanInterp.Common.LanguageModel

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Shared foundations

Definitions used by more than one paper's formalization live here, so that each concept is
defined once. Files in `LeanInterp/Common/` import only Mathlib.

* `DStoch`: discrete stochastic maps, the Kleisli category of `PMF`, as a Markov category.
* `Expectation`: expected values under discrete distributions.
* `LawvereMetric`: Lawvere metric spaces (distances in `[0, ∞]` with the triangle inequality,
  symmetry optional), their links to Mathlib's extended metric spaces, the bijection
  `-ln : [0, 1] → [0, ∞]`, and the log-ratio distance with its Yoneda lemma.
* `Information`: Shannon, Tsallis, KL, Jensen-Shannon and total variation on finite
  distributions.
* `Spectral`: eigenvalues of symmetric operators and matrices. Courant–Fischer counting, Cauchy
  interlacing, the spectrum of a real symmetric matrix as a multiset, eigenvalue bounds from
  positive semidefinite gaps.
* `GraphLaplacian`: finite weighted graphs, their combinatorial and normalized Laplacians, and
  coarsening along a map of vertices. Agrees with Mathlib's `SimpleGraph.lapMatrix`.
* `LinearSCM`: linear structural causal models `x = A x + n`, their solutions, hard and soft
  interventions, and Stiefel matrices for linear abstraction maps.
* `MDP`: finite Markov decision processes: policies, discounted value and Q functions, the Bellman
  equations, the occupancy measure, and expected return as `⟨occupancy, reward⟩`.
  `MDPDiscounted` holds the discounted-series analysis behind it, and `MDPEpisodic` the undiscounted
  value of an absorbed (episodic) policy.
* `LanguageModel`: a transformer as a residual stream with layers and a softmax readout
  (`ResidualLM`), its causal masking and the decomposition of its logits into layer writes.
-/
