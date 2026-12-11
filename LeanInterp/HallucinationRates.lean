import LeanInterp.HallucinationRates.Basic
import LeanInterp.HallucinationRates.AllInfinite
import LeanInterp.HallucinationRates.TreeRateZero
import LeanInterp.HallucinationRates.TreeAdversary
import LeanInterp.HallucinationRates.TreeSanity
import LeanInterp.HallucinationRates.NoRepetition
import LeanInterp.HallucinationRates.KMCountable
import LeanInterp.HallucinationRates.KMCountableProof
import LeanInterp.HallucinationRates.BreadthDefs
import LeanInterp.HallucinationRates.BreadthAdversary
import LeanInterp.HallucinationRates.BreadthSeparation
import LeanInterp.HallucinationRates.NoRepetitionBreadth
import LeanInterp.HallucinationRates.HierarchyDef
import LeanInterp.HallucinationRates.HierarchyUpper
import LeanInterp.HallucinationRates.HierarchyAdversary
import LeanInterp.HallucinationRates.HierarchyShape
import LeanInterp.HallucinationRates.HierarchyLower

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Hallucination rates in language generation

Panigrahi, Wei and Zhang, "Hallucination Rates in Language Generation" (arXiv 2607.23361).
See `LeanInterp/HallucinationRates/STATUS.md` for what is proved and what is open.
-/
