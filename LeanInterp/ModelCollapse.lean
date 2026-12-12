import LeanInterp.ModelCollapse.Discrete
import LeanInterp.ModelCollapse.AbsorbingChain
import LeanInterp.ModelCollapse.Framework
import LeanInterp.ModelCollapse.GaussianMoments
import LeanInterp.ModelCollapse.TwoPoint
import LeanInterp.ModelCollapse.TwoPointDistance

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Model collapse: the theory of Shumailov et al.

This root file imports the formalization of the theory in Shumailov et al., *The Curse of
Recursion: Training on Generated Data Makes Models Forget* (arXiv 2305.17493v3), and its Nature
2024 version, *AI models collapse when trained on recursively generated data*. See
`LeanInterp/ModelCollapse/STATUS.md`.

* `Discrete`: Section 4.1, a discrete law refitted exactly to its own samples. It builds on the
  retraining chain of `BehaviorDynamics/Retraining.lean`.
* `AbsorbingChain`: Appendix A.1, the block powers of an absorbing chain, and a chain with an
  absorbing state that it never reaches.
* `Framework`: the mixing step of Section 4, the arXiv parameter choice, and footnote 3 against
  Laplace smoothing.
* `GaussianMoments`: Sections 4.2, 4.3 and Appendix A.2, the exact moment recursions of
  recursive mean-and-variance fitting.
* `TwoPoint`, `TwoPointDistance`: a finite fit-and-sample chain that meets the assumptions of
  Section 4.3, with exact moments, collapse, and a bounded mean distance.
-/
