import LeanInterp.FunctorDebiasing.Objective
import LeanInterp.FunctorDebiasing.Morphisms
import LeanInterp.FunctorDebiasing.KyFan
import LeanInterp.FunctorDebiasing.Properties
import LeanInterp.FunctorDebiasing.Counterexamples
import LeanInterp.FunctorDebiasing.Open

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Functor-based debiasing (Ranjan, Grover and Polyzou, arXiv 2603.07368v1)

The position paper *LLMs Must Use Functor-Based and RAG-Driven Bias Mitigation for Fairness*
proposes to debias concept embeddings with a projection `P` that minimizes demographic distances
plus `λ` times occupational distances (Section 4 and Appendix D). This folder formalizes the
mathematics of that proposal.

* `Morphisms`: Eqs. 1 to 3. The weight of Eq. 1 as printed is always `1`, and the action of
  Eq. 3 on morphisms is not functorial for matrix morphisms.
* `Objective`: Eqs. 4 to 7 and 9 to 17, the scatter matrices and the trace form.
* `KyFan`: Eq. 8 and Eqs. 18 to 36. The projection onto the `d_u` smallest eigenvectors is
  optimal (Ky Fan's minimum, with the step the paper omits).
* `Properties`: Properties 1 to 5 of Appendix D.2, in the form that is true.
* `Counterexamples`: the claimed demographic invariance, occupational preservation, Property 1,
  the conclusion of Property 2 and the heading of Property 5 fail.
* `Open`: two sharpened statements left open.

The retrieval-augmented generation half of the paper has no mathematical content to formalize.
See `STATUS.md`.
-/
