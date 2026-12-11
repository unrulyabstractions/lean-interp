import LeanInterp.Identifiability.Circuit
import LeanInterp.Identifiability.MLP
import LeanInterp.Identifiability.Mapping
import LeanInterp.Identifiability.Interchange
import LeanInterp.Identifiability.Strategies
import LeanInterp.Identifiability.Perceptron
import LeanInterp.Identifiability.XorNetwork
import LeanInterp.Identifiability.XorCircuits
import LeanInterp.Identifiability.XorInterpretations
import LeanInterp.Identifiability.XorAlignments
import LeanInterp.Identifiability.LiteralConsistency
import LeanInterp.Identifiability.Composition

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Identifiability of mechanistic interpretability

Méloux, Maniu, Portet and Peyrard, "Everything, Everywhere, All at Once: Is Mechanistic
Interpretability Identifiable?" (ICLR 2025, arXiv 2502.20914).
See `LeanInterp/Identifiability/STATUS.md`.
-/
