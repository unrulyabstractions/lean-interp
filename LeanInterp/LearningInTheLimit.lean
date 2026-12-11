import LeanInterp.LearningInTheLimit.Basic
import LeanInterp.LearningInTheLimit.Contrastive
import LeanInterp.LearningInTheLimit.Criteria
import LeanInterp.LearningInTheLimit.Closure
import LeanInterp.LearningInTheLimit.NonUniform
import LeanInterp.LearningInTheLimit.Generation
import LeanInterp.LearningInTheLimit.Witnesses
import LeanInterp.LearningInTheLimit.Examples
import LeanInterp.LearningInTheLimit.Angluin
import LeanInterp.LearningInTheLimit.Robust
import LeanInterp.LearningInTheLimit.Rates
import LeanInterp.LearningInTheLimit.BlockClass
import LeanInterp.LearningInTheLimit.Progress
import LeanInterp.LearningInTheLimit.GenerationCountable
import LeanInterp.LearningInTheLimit.Adversary619
import LeanInterp.LearningInTheLimit.Defects
import LeanInterp.LearningInTheLimit.Charging
import LeanInterp.LearningInTheLimit.TheoremFive2
import LeanInterp.LearningInTheLimit.NecessityTellTale
import LeanInterp.LearningInTheLimit.FinIdentification
import LeanInterp.LearningInTheLimit.RobustTellTales
import LeanInterp.LearningInTheLimit.TwoHypotheses
import LeanInterp.LearningInTheLimit.UnknownBudget
import LeanInterp.LearningInTheLimit.SharedCorrupted
import LeanInterp.LearningInTheLimit.Identification
import LeanInterp.LearningInTheLimit.Diamond

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Learning in the limit

Li, Han, Jiang, Gao, "Contrastive Identification and Generation in the Limit" (arXiv 2605.06211),
with the classical definitions of Gold, Angluin, and Kleinberg and Mullainathan.
See `LeanInterp/LearningInTheLimit/STATUS.md`.
-/
