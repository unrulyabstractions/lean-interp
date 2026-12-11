import LeanInterp.Common.DStoch
import LeanInterp.Common.Expectation

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Shared foundations

Definitions used by more than one paper's formalization live here, so that each concept is
defined once. Files in `LeanInterp/Common/` import only Mathlib.
-/
