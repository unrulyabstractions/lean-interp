import LeanInterp.Wanderings.Interpretation
import LeanInterp.Wanderings.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Observational faithfulness and perturbational robustness
(Section 6; Equations 6.7, 6.8 and 6.9)

Section 6 works under the Basic Approximation (Equation 5.16). Target and proxy share the
index category `ℐ`, the input category `𝒳` and the evaluation `𝕏`. An interpretation is a
`BasicInterpretation`: an observation transport `𝘐𝕐` and a mechanism gap
`φ𝕄 : 𝘐𝕐 ∘ 𝕄_t ⇒ 𝕄_p`.

**Observational faithfulness.** The observational residual is the size of the observation
gap, `r_o = ‖φ𝕐‖ = sup_i d(𝘐𝕐(𝕄_t(𝕏 i)), 𝕄_p(𝕏 i))`. The interpretation is
`ε`-observationally faithful when `r_o ≤ ε`.

**Perturbational robustness.** Write `r_o(x)` for the residual at a single input `x`. Add
noise `ζ` drawn from a perturbation kernel `Ν` and average how much the residual moves:
`r_P(x) = E_{ζ∼Ν} |r_o(x + ζ) - r_o(x)|`. The interpretation is `ε`-robust around `x`
when `r_P(x) ≤ ε`.

Main declarations:

* `BasicInterpretation.observationalResidual`, `IsObservationallyFaithful`.
* `BasicInterpretation.observationalResidual_eq_zero_of_perfect`.
* `BasicInterpretation.observationalResidual_restrict_le`: a local explanation is at least
  as faithful as the global one on its cases (Section 6, Locality).
* `BasicInterpretation.pointwiseResidual`, `perturbationResidual`, `IsRobustAround`.
* `BasicInterpretation.isRobustAround_of_perfect`.
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor MeasureTheory
open scoped ENNReal

variable {Index : Type*} [Category Index] {Input : Type*} [Category Input]
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]
  {mechanismT : Input ⥤ Yt} {mechanismP : Input ⥤ Yp}

namespace BasicInterpretation

variable (I : BasicInterpretation mechanismT mechanismP) (d : LawvereMetric Yp)

/-- **The observational residual** `r_o = ‖φ𝕐‖` (Equation 6.7). Under the Basic
Approximation `φ𝕐 = φ𝕄 ∗ id_𝕏`, so this is the largest distance, over the evaluated cases,
between the transported target observation and the proxy observation. -/
def observationalResidual (evaluation : Index ⥤ Input) : ℝ≥0∞ :=
  d.gapSize ((evaluation ⋙ mechanismT) ⋙ I.observationTransport) (evaluation ⋙ mechanismP)

/-- The observational residual is the size of the observation gap `φ𝕐` of Equation 5.16. -/
theorem observationalResidual_eq_size (evaluation : Index ⥤ Input) :
    I.observationalResidual d evaluation = d.size (I.observationGap evaluation) := rfl

/-- The residual spelled out case by case: `r_o ≤ ε` exactly when every evaluated case has
`d(𝘐𝕐(𝕄_t(𝕏 i)), 𝕄_p(𝕏 i)) ≤ ε`. -/
theorem observationalResidual_le_iff (evaluation : Index ⥤ Input) (ε : ℝ≥0∞) :
    I.observationalResidual d evaluation ≤ ε ↔
      ∀ i, d.dist (I.observationTransport.obj (mechanismT.obj (evaluation.obj i)))
        (mechanismP.obj (evaluation.obj i)) ≤ ε :=
  d.supDist_le_iff

/-- **`ε`-observational faithfulness** (Equation 6.8): `r_o ≤ ε`. -/
def IsObservationallyFaithful (evaluation : Index ⥤ Input) (ε : ℝ≥0∞) : Prop :=
  I.observationalResidual d evaluation ≤ ε

/-- **Perfect transport gives zero residual** (Section 5, after Equation 5.17). If the
transported target mechanism is the proxy mechanism on the nose, `r_o = 0`, so the
interpretation is `ε`-observationally faithful for every `ε`. -/
theorem observationalResidual_eq_zero_of_perfect
    (perfect : mechanismT ⋙ I.observationTransport = mechanismP) (evaluation : Index ⥤ Input) :
    I.observationalResidual d evaluation = 0 := by
  unfold observationalResidual
  rw [Functor.assoc, perfect]
  exact d.gapSize_self _

/-- **Locality and residuals** (Section 6, Locality). Restricting the evaluation along
`ι : 𝒦 → ℐ` can only lower the observational residual. A local explanation that fits on its
cases says nothing about the others. -/
theorem observationalResidual_restrict_le {K : Type*} [Category K] (evaluation : Index ⥤ Input)
    (ι : K ⥤ Index) :
    I.observationalResidual d (ι ⋙ evaluation) ≤ I.observationalResidual d evaluation :=
  d.gapSize_restrict_le ι ((evaluation ⋙ mechanismT) ⋙ I.observationTransport)
    (evaluation ⋙ mechanismP)

/-! ### Perturbational robustness (Equation 6.9) -/

/-- **The residual at a single input** `r_o(x) = d(𝘐𝕐 𝕄_t(x), 𝕄_p(x))` (Section 6,
Perturbational Robustness): the size of `φ𝕄` at `x`. -/
def pointwiseResidual (x : Input) : ℝ≥0∞ :=
  d.dist (I.observationTransport.obj (mechanismT.obj x)) (mechanismP.obj x)

/-- The absolute difference of two extended non-negative reals, `|a - b|`. -/
def absDiff (a b : ℝ≥0∞) : ℝ≥0∞ := max (a - b) (b - a)

/-- A value differs from itself by zero. -/
@[simp] lemma absDiff_self (a : ℝ≥0∞) : absDiff a a = 0 := by simp [absDiff]

/-- **The perturbation residual** `r_P(x) = E_{ζ∼Ν} |r_o(x + ζ) - r_o(x)|` (Equation 6.9).
Inputs must be addable, and `noise` is the perturbation kernel `Ν`, a measure on inputs.
We use the lower Lebesgue integral, which is defined for every function. -/
def perturbationResidual [Add Input] [MeasurableSpace Input] (noise : Measure Input)
    (x : Input) : ℝ≥0∞ :=
  ∫⁻ ζ, absDiff (I.pointwiseResidual d (x + ζ)) (I.pointwiseResidual d x) ∂noise

/-- **`ε`-robustness around `x`** (Section 6): `r_P(x) ≤ ε`. -/
def IsRobustAround [Add Input] [MeasurableSpace Input] (noise : Measure Input) (x : Input)
    (ε : ℝ≥0∞) : Prop :=
  I.perturbationResidual d noise x ≤ ε

/-- If small perturbations of `x` never change the residual, the perturbation residual is
zero. -/
theorem perturbationResidual_eq_zero [Add Input] [MeasurableSpace Input]
    (noise : Measure Input) (x : Input)
    (stable : ∀ ζ, I.pointwiseResidual d (x + ζ) = I.pointwiseResidual d x) :
    I.perturbationResidual d noise x = 0 := by
  simp [perturbationResidual, stable]

/-- **Perfect transport is robust.** If the transported target mechanism is the proxy
mechanism on the nose, the interpretation is `ε`-robust around every input for every `ε`
and every noise kernel. -/
theorem isRobustAround_of_perfect [Add Input] [MeasurableSpace Input]
    (perfect : mechanismT ⋙ I.observationTransport = mechanismP) (noise : Measure Input)
    (x : Input) (ε : ℝ≥0∞) : I.IsRobustAround d noise x ε := by
  have zero : ∀ y, I.pointwiseResidual d y = 0 := fun y => by
    unfold pointwiseResidual
    rw [← Functor.comp_obj, perfect]
    exact d.dist_self _
  unfold IsRobustAround
  rw [perturbationResidual_eq_zero I d noise x (fun ζ => by rw [zero, zero])]
  exact zero_le

end BasicInterpretation

end Wanderings
