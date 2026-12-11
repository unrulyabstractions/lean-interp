import LeanInterp.EnrichedLanguage.Closed
import LeanInterp.EnrichedLanguage.Copresheaf
import LeanInterp.EnrichedLanguage.Limits
import LeanInterp.EnrichedLanguage.Implication
import LeanInterp.EnrichedLanguage.Metric
import LeanInterp.EnrichedLanguage.SubtextOrder
import LeanInterp.EnrichedLanguage.SyntaxCategory

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# An enriched category theory of language (Bradley, Terilla and Vlassopoulos, arXiv:2106.07890)

This is the root of the formalization. See `LeanInterp/EnrichedLanguage/STATUS.md` for the
paper-to-Lean table. The bridges are in `LeanInterp/Bridges/EnrichedLanguage*.lean`.

* `Closed`: the unit interval is monoidal closed, `[a, b] = min {b / a, 1}` (Section 2.1).
* `Copresheaf`: copresheaves, the semantic category and the enriched Yoneda lemma (Section 3).
* `Limits`: weighted products and coproducts (Section 4.1 to 4.3).
* `Implication`: enriched implication, and the failure of the claimed Cartesian closure
  (Section 4.4).
* `Metric`: the metric interpretation and the tropical structure (Section 5).
* `SubtextOrder`, `SyntaxCategory`: the syntax category `L` (Section 2.2) from a language model.
-/
