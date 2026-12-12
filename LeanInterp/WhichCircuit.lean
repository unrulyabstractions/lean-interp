import LeanInterp.WhichCircuit.Scores
import LeanInterp.WhichCircuit.Symmetry
import LeanInterp.WhichCircuit.Granularity
import LeanInterp.WhichCircuit.OneHidden
import LeanInterp.WhichCircuit.TwoHidden
import LeanInterp.WhichCircuit.Agreement
import LeanInterp.WhichCircuit.Net
import LeanInterp.WhichCircuit.XorNet
import LeanInterp.WhichCircuit.EdgeVariants
import LeanInterp.WhichCircuit.XorGranularity
import LeanInterp.WhichCircuit.Interventional
import LeanInterp.WhichCircuit.Domain

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Which circuit is it?

The LessWrong sequence "Which Circuit is it?" (four posts: non-identifiability of explanations,
observational, interventional and counterfactual faithfulness) and the code of its toy study.
See `LeanInterp/WhichCircuit/STATUS.md`.
-/
