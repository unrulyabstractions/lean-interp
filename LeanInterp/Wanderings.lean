import LeanInterp.Wanderings.Understandability
import LeanInterp.Wanderings.Explanation
import LeanInterp.Wanderings.Interpretation
import LeanInterp.Wanderings.Diagram
import LeanInterp.Wanderings.Oplax
import LeanInterp.Wanderings.Metric
import LeanInterp.Wanderings.JensenShannon
import LeanInterp.Wanderings.JensenShannonMetric
import LeanInterp.Wanderings.Spectral
import LeanInterp.Wanderings.Locality
import LeanInterp.Wanderings.Lossiness
import LeanInterp.Wanderings.Observational
import LeanInterp.Wanderings.Interventional
import LeanInterp.Wanderings.Counterfactual
import LeanInterp.Wanderings.CodiscreteStates
import LeanInterp.Wanderings.Causal
import LeanInterp.Wanderings.Production
import LeanInterp.Wanderings.SideQuest
import LeanInterp.Wanderings.Composition
import LeanInterp.Wanderings.CircuitTracing

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Category-theoretic wanderings into interpretability (Rios-Sialer, 2025), sections 5 to 7

This is the root of the formalization. Each module covers part of the paper.

Section 5, framing interpretability:

* `Understandability`: Equations 5.1 and 6.2.
* `Explanation`: Figure 6, Equations 5.2 and 5.3.
* `Interpretation`: Figure 7, Equations 5.6 to 5.17.
* `Diagram`: the shape of an explanation. Equations 5.4, 5.5, 5.12, 5.17, footnote 32.
* `Oplax`: footnote 32 proved. Every interpretation is an oplax transformation of diagrams.

Section 6, decomposing faithfulness:

* `Metric`: Lawvere metrics and the size of a gap. KL, total variation, footnote 41.
* `JensenShannon`: the square root of the Jensen-Shannon divergence obeys the triangle
  inequality (Endres and Schindelin). Self-contained, imports only Mathlib.
* `JensenShannonMetric`: the Jensen-Shannon distance as a Lawvere metric.
* `Spectral`: the spectral distance on quotient graphs, with the minimal piece of Section 4
  it needs (Equations 4.5 to 4.8).
* `Locality`: Equations 6.3 to 6.5.
* `Lossiness`: Equation 6.6.
* `Observational`: Equations 6.7 to 6.9.
* `Interventional`: Equations 6.10 to 6.25.
* `Counterfactual`: Equations 6.26 to 6.36.
* `CodiscreteStates`: with codiscrete proxy states, the pasting axiom 6.18 always holds.
* `Causal`: causal and mechanistic faithfulness.
* `Production`: the production model as an explanation, Equation 6.1.
* `SideQuest`: the appendix on mechanistic sameness.

Section 7, interpreting circuit tracing:

* `Composition`: composing interpretations, Equation 7.15.
* `CircuitTracing`: Equations 7.1 to 7.14, Figures 9 to 12.

See `LeanInterp/Wanderings/STATUS.md` for a map from the paper to the Lean names.
-/
