import LeanInterp.Bridges.CompositionalWanderings.Basic
import LeanInterp.Bridges.CompositionalWanderings.Consistency
import LeanInterp.Bridges.CompositionalWanderings.Approximate
import LeanInterp.Bridges.CompositionalWanderings.Composition
import LeanInterp.Bridges.CompositionalWanderings.Shape
import LeanInterp.Bridges.CompositionalWanderings.ShapeExamples

-- This file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Bridge: Lorenz and Tull's abstractions and the Wanderings interpretations

This bridge connects two formalizations.

* Lorenz and Tull, *Causal and Compositional Abstraction* (arXiv:2602.16612), in
  `LeanInterp/CompositionalAbstraction`. A model answers queries; an abstraction reads
  low-level values as high-level values by maps `τ` and asks that answers agree
  (Equation (15)).
* Rios-Sialer, *Category-Theoretic Wanderings into Interpretability*, Sections 5 to 7, in
  `LeanInterp/Wanderings`. An explanation is a diagram of categories; an interpretation
  transports one explanation to another and records the gaps.

The two meet in one square: "run low, then read off" against "read off, then run high". L-T
ask the square to commute. Wanderings allow a gap in it and measure the gap.

Read the modules in this order.

* `Basic`: thin and codiscrete categories, and metrics that separate points.
* `Consistency`: every L-T abstraction gives a Wanderings interpretation, strict exactly when
  the abstraction is exact.
* `Approximate`: the size of the gap is a consistency defect; size zero means exact, when the
  metric separates points.
* `Composition`: the bridge respects composition, exactly and with a quantitative bound.
* `Shape`: an explanation is an L-T model of the shape signature in `Cat`, and a strict
  interpretation with epic transports is an L-T downward abstraction.
* `ShapeExamples`: where the frameworks differ.

`LeanInterp/Bridges/STATUS.md` lists every claim with its Lean name.
-/
