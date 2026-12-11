import LeanInterp.Hallucination.Setting
import LeanInterp.Hallucination.Reduction
import LeanInterp.Hallucination.ReductionSanity
import LeanInterp.Hallucination.ArbitraryFacts
import LeanInterp.Hallucination.SingletonRate
import LeanInterp.Hallucination.SingletonRateSanity
import LeanInterp.Hallucination.StepAverage
import LeanInterp.Hallucination.PoorModels
import LeanInterp.Hallucination.Trigram
import LeanInterp.Hallucination.BinaryGrading
import LeanInterp.Hallucination.ConfidenceTarget

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Why language models hallucinate (Kalai, Nachum, Vempala, Zhang)

Formalization of arXiv:2509.04664. See `LeanInterp/Hallucination/STATUS.md`.
-/
