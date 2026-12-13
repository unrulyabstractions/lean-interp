import LeanInterp.AppliedCategoryTheory.Pregroup
import LeanInterp.AppliedCategoryTheory.PregroupCategory
import LeanInterp.AppliedCategoryTheory.MonotoneMaps
import LeanInterp.AppliedCategoryTheory.FreePregroup
import LeanInterp.AppliedCategoryTheory.FreePregroupAlgebra
import LeanInterp.AppliedCategoryTheory.FreePregroupUnits
import LeanInterp.AppliedCategoryTheory.VectorDuals
import LeanInterp.AppliedCategoryTheory.DisCoCat
import LeanInterp.AppliedCategoryTheory.PrellerCollapse
import LeanInterp.AppliedCategoryTheory.PrellerZero
import LeanInterp.AppliedCategoryTheory.GroupRepresentation

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# What is applied category theory? (Bradley, arXiv:1809.05923)

This is the root of the formalization. See `LeanInterp/AppliedCategoryTheory/STATUS.md` for the
paper-to-Lean table. The bridge to the enriched category of language is in
`LeanInterp/Bridges/AppliedCategoryTheoryEnrichedLanguage.lean`.

* `Pregroup`: pregroups (Section 3.2), residuation, uniqueness of duals.
* `PregroupCategory`: a pregroup is a compact closed (rigid) thin category (Definition 2.1).
* `MonotoneMaps`: Example 3.4, monotone unbounded maps on `ℤ` and their Galois connections.
* `FreePregroup`, `FreePregroupAlgebra`: Example 3.5, the free pregroup and the reduction of
  "bananas are fruit".
* `FreePregroupUnits`: evaluation of words, and the empty word is the only unit.
* `VectorDuals`: the unit and counit of `FVect`, the yanking equations, Definition 2.2.
* `DisCoCat`: the toy computation, "bananas are fruit" means `1074`.
* `PrellerCollapse`, `PrellerZero`: Preller's collapse in exact form, and both of its cases.
* `GroupRepresentation`: the standard representation of `D₃` (Section 1.1).
-/
