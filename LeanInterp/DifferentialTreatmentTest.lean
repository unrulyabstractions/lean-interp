import LeanInterp.DifferentialTreatmentTest.FinDist
import LeanInterp.DifferentialTreatmentTest.Randomization
import LeanInterp.DifferentialTreatmentTest.MonteCarlo
import LeanInterp.DifferentialTreatmentTest.MaxT
import LeanInterp.DifferentialTreatmentTest.Registered
import LeanInterp.DifferentialTreatmentTest.Naming
import LeanInterp.DifferentialTreatmentTest.TwoGroups
import LeanInterp.DifferentialTreatmentTest.Exchangeability
import LeanInterp.DifferentialTreatmentTest.BaselineFree
import LeanInterp.DifferentialTreatmentTest.ContextContrast
import LeanInterp.DifferentialTreatmentTest.RankTests
import LeanInterp.DifferentialTreatmentTest.Sanity
import LeanInterp.DifferentialTreatmentTest.NoiseRobustnessValidity
import LeanInterp.DifferentialTreatmentTest.NoiseRobustnessAxes
import LeanInterp.DifferentialTreatmentTest.WrongGroup
import LeanInterp.DifferentialTreatmentTest.WrongGroupLeak
import LeanInterp.DifferentialTreatmentTest.WrongGroupCounterexample
import LeanInterp.DifferentialTreatmentTest.WrongGroupLeaveOneOut
import LeanInterp.DifferentialTreatmentTest.WrongGroupSanity
import LeanInterp.DifferentialTreatmentTest.IdentifiedGroup
import LeanInterp.DifferentialTreatmentTest.SignedStatistic
import LeanInterp.DifferentialTreatmentTest.IdentifiedGroupExamples
import LeanInterp.DifferentialTreatmentTest.SignedStatisticExamples
import LeanInterp.DifferentialTreatmentTest.PipelineLaw
import LeanInterp.DifferentialTreatmentTest.PipelineCells
import LeanInterp.DifferentialTreatmentTest.Pipeline
import LeanInterp.DifferentialTreatmentTest.PipelineNull
import LeanInterp.DifferentialTreatmentTest.PipelineModels
import LeanInterp.DifferentialTreatmentTest.PipelineSharedReaction
import LeanInterp.DifferentialTreatmentTest.PipelineElicitation
import LeanInterp.DifferentialTreatmentTest.PipelineReference
import LeanInterp.DifferentialTreatmentTest.PipelineGroupFree
import LeanInterp.DifferentialTreatmentTest.PipelineThreeGroups
import LeanInterp.DifferentialTreatmentTest.PipelineModelExchange
import LeanInterp.DifferentialTreatmentTest.PipelineSanity
import LeanInterp.DifferentialTreatmentTest.PipelineFrozen

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# A randomization test for group-differential treatment against a baseline model

Root of the formalization of the registered test of Section 4.1, its signed variant, the earlier
and the current naming rule, the baseline-free alternatives of Appendix G, the exchangeability
conditions behind validity, and the audit pipeline end to end, from the draft paper *Towards
Discovering Covert Differential Treatment in Language Models Against a Baseline*. All sample spaces
are finite. See `LeanInterp/DifferentialTreatmentTest/STATUS.md` for the map from the paper's claims
to Lean names, and `SUMMARY.md` for a prose account.
-/
