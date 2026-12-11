import LeanInterp.Wanderings.Metric
import LeanInterp.Wanderings.JensenShannon
import Mathlib.Basic.NNReal.Basic

/-!
# The Jensen-Shannon distance as a Lawvere metric (Section 6, "Observational Faithfulness")

Section 6 needs a distance on observations with the triangle inequality, so that a gap has a
size. The paper notes that KL divergence fails the triangle inequality, and that "Total
Variation and Jensen-Shannon Distance can play that role". Total variation is in `Metric`.

This file covers the Jensen-Shannon distance `√JS(p, q)` on nonnegative vectors over a finite
set of outcomes. Its triangle inequality is the theorem of Endres and Schindelin (2003),
proved in `JensenShannon`.

Main declarations:

* `jensenShannonDistance`: the Jensen-Shannon distance as a Lawvere metric.
* `jensenShannonDistance_symm`, `jensenShannonDistance_eq_zero_iff`: it is symmetric and
  separates points, so it is a genuine metric and not only a Lawvere metric.
* `jensenShannonEMetricSpace`: the same distance as a Mathlib `EMetricSpace`.
-/

noncomputable section

namespace Wanderings

open scoped ENNReal NNReal

variable (A : Type*) [Fintype A]

/-- **The Jensen-Shannon distance** on nonnegative vectors over a finite set of outcomes `A`
(Section 6: "Jensen-Shannon Distance can play that role"). The distance from `p` to `q` is
`√JS(p, q)`, the square root of the Jensen-Shannon divergence. The triangle inequality is the
theorem of Endres and Schindelin, `JensenShannon.sqrt_jsDivergence_triangle`. -/
def jensenShannonDistance : LawvereMetric (A → ℝ≥0) where
  dist p q := ENNReal.ofReal √(JensenShannon.jsDivergence (fun a => (p a : ℝ)) fun a => q a)
  dist_self p := by simp
  triangle p q r := by
    rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (JensenShannon.sqrt_jsDivergence_triangle _ _ _
      (fun a => (p a).coe_nonneg) (fun a => (q a).coe_nonneg)
      (fun a => (r a).coe_nonneg))

variable {A}

/-- The Jensen-Shannon distance is symmetric. -/
theorem jensenShannonDistance_symm (p q : A → ℝ≥0) :
    (jensenShannonDistance A).dist p q = (jensenShannonDistance A).dist q p := by
  simp only [jensenShannonDistance, JensenShannon.jsDivergence_comm]

/-- The Jensen-Shannon distance is zero only between equal vectors. -/
theorem jensenShannonDistance_eq_zero_iff (p q : A → ℝ≥0) :
    (jensenShannonDistance A).dist p q = 0 ↔ p = q := by
  have hp : ∀ a, 0 ≤ (p a : ℝ) := fun a => (p a).coe_nonneg
  have hq : ∀ a, 0 ≤ (q a : ℝ) := fun a => (q a).coe_nonneg
  simp only [jensenShannonDistance, ENNReal.ofReal_eq_zero]
  rw [(Real.sqrt_nonneg _).ge_iff_eq', Real.sqrt_eq_zero',
    (JensenShannon.jsDivergence_nonneg hp hq).ge_iff_eq',
    JensenShannon.jsDivergence_eq_zero_iff hp hq]
  constructor
  · intro h
    funext a
    exact NNReal.coe_injective (congrFun h a)
  · rintro rfl
    rfl

/-- **The Jensen-Shannon distance is an extended metric** in Mathlib's sense
(`EMetricSpace`), with `edist p q = √JS(p, q)`. It is a definition, not an instance, so it
does not compete with the sup metric that Mathlib puts on function types. -/
abbrev jensenShannonEMetricSpace : EMetricSpace (A → ℝ≥0) :=
  (jensenShannonDistance A).toEMetricSpace jensenShannonDistance_symm
    fun p q => (jensenShannonDistance_eq_zero_iff p q).1

end Wanderings
