import LeanInterp.Wanderings.Interventional
import LeanInterp.Homogenization.AppendixB
import LeanInterp.Homogenization.Examples

/-!
# Bridge: Wanderings' mean and max statistics are default behaviors of the residuals

Rios-Sialer's *Wanderings* (Eq. 6.25) summarizes the defect residuals of a finite set of arms by a
statistic `T`, usually the **mean** or the **max**. *The Homogenization Problem* (Section 4.2 and
Appendix B.5) says the default behavior is a choice of statistic too: the mean is the escort power
mean with `(q, r) = (1, 1)`, and the max over the support is the one with `(q, r) = (∞, 1)`.

Both papers are by the same author, and they meet here. Read the residual of an arm as the score of
one behavior axis `B(arm) = r(arm)`, with every residual at most `1`. Draw the arm uniformly. Then:

* The mean statistic is the default behavior (`meanStatistic_eq_defaultBehavior`).
* The max statistic is the maximum over the support, the `(∞, 1)` default of Appendix B.5
  (`maxStatistic_eq_maxOverSupport`).
* The mean never exceeds the max (`default_le_maxOverSupport`).
* The two statistics agree exactly when the expected deviance is zero: when every arm has the same
  residual, the faithfulness reading does not depend on the statistic
  (`mean_eq_max_iff_expectedDeviance_eq_zero`).
* The gap bounds the spread: `E[∂] ≤ 2 (max − mean)` (`expectedDeviance_le_two_mul_gap`).

So the choice between the mean and the max in Wanderings matters exactly when the residuals are
spread out, and the paper's expected deviance measures that spread.

## Main declarations

* `residualCharacterization`: the one-axis characterization `B(arm) = r(arm)`.
* `maxOverSupport`: the `(∞, 1)` default behavior.
* The five results above, and `two_arm_example`, a non-degenerate instance (residuals `0` and
  `1`: mean `1/2`, max `1`, expected deviance `1/2 ≤ 2 · 1/2`).
-/

namespace LeanInterp.Bridges

open Finset ENNReal
open LeanInterp LeanInterp.Homogenization

variable {Arm : Type*} [Fintype Arm] [Nonempty Arm]

/-- **A residual family as a behavior axis.** The one axis scores the arm by its defect residual,
which is at most `1` by assumption. -/
noncomputable def residualCharacterization (r : Arm → ℝ≥0∞) (hr : ∀ a, r a ≤ 1) :
    BehaviorCharacterization Arm 1 where
  score a _ := (r a).toReal
  score_mem a _ :=
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hr a)⟩

/-- **The `(q, r) = (∞, 1)` default behavior of Appendix B.5.** The largest value that `f` takes
on a response of positive probability. -/
noncomputable def maxOverSupport {Y : Type*} (P : PMF Y) (f : Y → ℝ) : ℝ :=
  ⨆ y : {y // P y ≠ 0}, f y

/-- The expectation is monotone when the inequality holds on the support only. -/
theorem expectation_mono_support {Y : Type*} [Finite Y] (P : PMF Y) {f g : Y → ℝ}
    (h : ∀ y, P y ≠ 0 → f y ≤ g y) : expectation P f ≤ expectation P g := by
  have := Fintype.ofFinite Y
  rw [expectation_eq_sum, expectation_eq_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : P y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (h y hy) ENNReal.toReal_nonneg

section General

variable {Y : Type*} [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y 1)

/-- **The mean never exceeds the max.** The default behavior of a one-axis characterization is at
most its maximum over the support (the `(∞, 1)` default). -/
theorem default_le_maxOverSupport :
    defaultBehavior P B 0 ≤ maxOverSupport P (fun y => B.score y 0) := by
  refine expectation_le_of_support P fun y hy => ?_
  exact le_ciSup (Set.finite_range fun y : {y // P y ≠ 0} => B.score y 0).bddAbove ⟨y, hy⟩

/-- **The spread is bounded by the gap.** `E[∂] ≤ 2 (max − mean)`: pointwise
`|z − μ| ≤ 2 (M − μ) − (z − μ)` on the support, and the last term has mean zero. -/
theorem expectedDeviance_le_two_mul_gap :
    expectedDeviance P B ≤
      2 * (maxOverSupport P (fun y => B.score y 0) - defaultBehavior P B 0) := by
  set M := maxOverSupport P (fun y => B.score y 0)
  set μ := defaultBehavior P B 0
  have hM : ∀ y, P y ≠ 0 → B.score y 0 ≤ M := fun y hy =>
    le_ciSup (Set.finite_range fun y : {y // P y ≠ 0} => B.score y 0).bddAbove ⟨y, hy⟩
  have hμM : μ ≤ M := default_le_maxOverSupport P B
  have hpt : ∀ y, P y ≠ 0 →
      localDeviance P B y ≤ (2 * (M - μ) + μ) + (-1) * B.score y 0 := by
    intro y hy
    rw [localDeviance, deviance_one_axis]
    have := hM y hy
    rw [abs_le]; constructor <;> linarith
  have hE : expectation P (fun y => (2 * (M - μ) + μ) + (-1) * B.score y 0) =
      2 * (M - μ) := by
    rw [expectation_add', expectation_const, expectation_const_mul]
    simp only [μ, defaultBehavior]
    ring
  calc expectedDeviance P B ≤ _ := expectation_mono_support P hpt
    _ = _ := hE

/-- **Mean and max agree exactly at zero expected deviance.** -/
theorem maxOverSupport_eq_default_iff :
    maxOverSupport P (fun y => B.score y 0) = defaultBehavior P B 0 ↔
      expectedDeviance P B = 0 := by
  constructor
  · intro h
    have h1 := expectedDeviance_le_two_mul_gap P B
    have h2 := (expectedDeviance_mem_Icc P B).1
    rw [h] at h1
    linarith
  · intro h
    have hall := (expectedDeviance_eq_zero_iff P B one_pos).1 h
    have hsupp : ∀ y : {y // P y ≠ 0}, B.score y 0 = defaultBehavior P B 0 := fun y =>
      congrFun (hall y y.property) 0
    obtain ⟨y₀, hy₀⟩ := P.support_nonempty
    have : Nonempty {y // P y ≠ 0} := ⟨⟨y₀, (PMF.mem_support_iff P y₀).1 hy₀⟩⟩
    simp only [maxOverSupport, hsupp, ciSup_const]

end General

variable {Arm : Type*} [Fintype Arm] [Nonempty Arm]

/-- Every arm has positive probability under the uniform distribution. -/
private theorem uniform_support (a : Arm) : uniformResponses Arm a ≠ 0 := by
  intro h
  have h1 := IsProbabilityVector.toPMF_toReal
    (uniformVector_isProbabilityVector (A := Arm)) a
  have h2 := uniformVector_pos (A := Arm) a
  rw [← uniformResponses, h] at h1
  simp at h1
  linarith

/-- **The mean statistic is the default behavior.** Draw an arm uniformly and score it by its
residual. The default behavior is Wanderings' mean statistic (Eq. 6.25 with `T = mean`). -/
theorem meanStatistic_eq_defaultBehavior (r : Arm → ℝ≥0∞) (hr : ∀ a, r a ≤ 1) :
    (Wanderings.meanStatistic r).toReal =
      defaultBehavior (uniformResponses Arm) (residualCharacterization r hr) 0 := by
  simp only [defaultBehavior, expectation_uniformResponses, residualCharacterization,
    Wanderings.meanStatistic]
  rw [ENNReal.toReal_div, ENNReal.toReal_sum fun a _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hr a), ENNReal.toReal_natCast]

/-- **The max statistic is the maximum over the support.** Under the uniform arm distribution the
support is every arm, and the max statistic of Wanderings (Eq. 6.25 with `T = max`) is the
`(∞, 1)` default behavior of Appendix B.5. -/
theorem maxStatistic_eq_maxOverSupport (r : Arm → ℝ≥0∞) (hr : ∀ a, r a ≤ 1) :
    (Wanderings.maxStatistic r).toReal =
      maxOverSupport (uniformResponses Arm)
        (fun a => (residualCharacterization r hr).score a 0) := by
  rw [Wanderings.maxStatistic, ENNReal.toReal_iSup fun a =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hr a)]
  exact ((Equiv.subtypeUnivEquiv (uniform_support (Arm := Arm))).iSup_comp
    (g := fun a => (r a).toReal)).symm

/-- **The mean is at most the max** (Wanderings' two statistics, as real numbers). -/
theorem meanStatistic_le_maxStatistic (r : Arm → ℝ≥0∞) (hr : ∀ a, r a ≤ 1) :
    Wanderings.meanStatistic r ≤ Wanderings.maxStatistic r := by
  have hmax : Wanderings.maxStatistic r ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le hr)
  have hmean : Wanderings.meanStatistic r ≠ ∞ := by
    refine ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun a _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (hr a)) ?_
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← ENNReal.toReal_le_toReal hmean hmax, meanStatistic_eq_defaultBehavior r hr,
    maxStatistic_eq_maxOverSupport r hr]
  exact default_le_maxOverSupport _ _

/-- **The two statistics agree exactly when the residuals are homogeneous.** Wanderings' mean
and max coincide if and only if the expected deviance of the residuals is zero, that is, every arm
has the same residual. -/
theorem mean_eq_max_iff_expectedDeviance_eq_zero (r : Arm → ℝ≥0∞) (hr : ∀ a, r a ≤ 1) :
    Wanderings.meanStatistic r = Wanderings.maxStatistic r ↔
      expectedDeviance (uniformResponses Arm) (residualCharacterization r hr) = 0 := by
  have hmax : Wanderings.maxStatistic r ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le hr)
  have hmean : Wanderings.meanStatistic r ≠ ∞ := by
    refine ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun a _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (hr a)) ?_
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← ENNReal.toReal_eq_toReal_iff' hmean hmax, meanStatistic_eq_defaultBehavior r hr,
    maxStatistic_eq_maxOverSupport r hr, eq_comm]
  exact maxOverSupport_eq_default_iff _ _

/-- **The expected deviance of residuals is at most twice the gap between max and mean.** -/
theorem expectedDeviance_le_two_mul_gap_statistics (r : Arm → ℝ≥0∞) (hr : ∀ a, r a ≤ 1) :
    expectedDeviance (uniformResponses Arm) (residualCharacterization r hr) ≤
      2 * ((Wanderings.maxStatistic r).toReal - (Wanderings.meanStatistic r).toReal) := by
  rw [meanStatistic_eq_defaultBehavior r hr, maxStatistic_eq_maxOverSupport r hr]
  exact expectedDeviance_le_two_mul_gap _ _

/-- **Sanity: two arms with residuals `0` and `1`.** The mean is `1/2`, the max is `1`, the two
differ, and the expected deviance is `1/2`, which is at most `2 (1 − 1/2) = 1`. -/
theorem two_arm_example :
    ∃ (r : Bool → ℝ≥0∞) (hr : ∀ a, r a ≤ 1),
      (Wanderings.meanStatistic r).toReal = 1 / 2 ∧ (Wanderings.maxStatistic r).toReal = 1 ∧
      Wanderings.meanStatistic r ≠ Wanderings.maxStatistic r ∧
      expectedDeviance (uniformResponses Bool) (residualCharacterization r hr) = 1 / 2 := by
  let r : Bool → ℝ≥0∞ := fun b => if b then 1 else 0
  have hr : ∀ a, r a ≤ 1 := fun a => by cases a <;> simp [r]
  have hchar : residualCharacterization r hr = evenSplit := by
    unfold residualCharacterization evenSplit
    congr 1
    funext a _
    cases a <;> simp [r]
  have hmean : (Wanderings.meanStatistic r).toReal = 1 / 2 := by
    rw [meanStatistic_eq_defaultBehavior r hr, hchar, evenSplit_default]
  have hE : expectedDeviance (uniformResponses Bool) (residualCharacterization r hr) = 1 / 2 := by
    rw [hchar, split_expectedDeviance]
  have hmax : (Wanderings.maxStatistic r).toReal = 1 := by
    have : Wanderings.maxStatistic r = 1 := by
      unfold Wanderings.maxStatistic
      rw [iSup_bool_eq]
      simp [r]
    rw [this]; simp
  refine ⟨r, hr, hmean, hmax, fun h => ?_, hE⟩
  rw [mean_eq_max_iff_expectedDeviance_eq_zero r hr, hE] at h
  norm_num at h

end LeanInterp.Bridges
