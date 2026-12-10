import Mathlib

/-!
# Auditing versus editing (Zhu, Garrido Mejia and Janzing, Section 7)

Section 7 applies the framework to neural networks. A hidden activation `h` is the micro state,
a probe `G` reads a macro variable `x̄ = G(h)`, and the macro effect variable is the network
output `Y(h)` itself. A **macro readout model** predicts the output from the macro variable,
`Y = m(x̄) + q`. Its macro noise is the residual `q(h) = Y(h) - m(G(h))`. In Section 7.1 the
readout is affine, `m(x̄) = b + Ā x̄`; in Section 7.2 it is a spline `b + C φ(x̄)`. We allow any
function `m`.

The paper's distinction is this. **Auditing** fixes the readout from naturally occurring changes of
the input; **editing** picks interventions that reach a desired effect. An edit is an
implementation for a readout model when it keeps that model's residual fixed. So an edit can be
a valid implementation for an editing model and an invalid one for the auditing model. The paper
uses this to resolve the "interpretability illusion" of Makelov et al.: an edit along a direction
can change the output a lot while the audited effect of the same macro variable is negligible.

* `output_change_decomposition`: every change of the output is the readout's predicted change plus
  the change of the residual.
* `effect_of_residualPreserving`: an edit that keeps the residual fixed changes the output exactly
  as the readout predicts, whatever the edit (implementation invariance).
* `residual_change_of_other_model`, `not_preserving_of_effects_differ`: an edit that is valid for
  one readout changes the residual of another by the difference of their predictions.
* `Illusion`: a two-neuron model of the illusion, with an auditing readout that sees no effect,
  an editing direction with a large effect, and an editing readout under which that edit is valid.
* `LeastSquares`: the paper says least squares with intercept makes the residual have zero
  conditional mean. We prove the normal equations (zero mean, zero correlation with `x̄`), prove
  zero conditional mean when `x̄` takes two values, and give a three-value counterexample.

The experiments of Section 7 (RoBERTa on Bias-in-Bios, GPT-2 on IOI) are empirical and out of
scope.
-/

namespace ConstructiveAbstraction

namespace AuditEdit

/-! ## Readout models and their residuals -/

section Readout

variable {H Xbar Y : Type*} [AddCommGroup Y]

/-- The **residual** of a macro readout model `m`: the macro noise
`q(h) = Y(h) - m(G(h))`. With `m(x̄) = b̂ + Ā x̄` this is the formula of Section 7.1. -/
def residual (output : H → Y) (probe : H → Xbar) (m : Xbar → Y) (h : H) : Y :=
  output h - m (probe h)

variable {output : H → Y} {probe : H → Xbar}

/-- Every output is the readout prediction plus the residual: `Y(h) = m(G(h)) + q(h)`. -/
theorem output_eq_readout_add_residual (m : Xbar → Y) (h : H) :
    output h = m (probe h) + residual output probe m h := by
  simp [residual]

/-- An edit `h ↦ h'` **preserves the residual** of the readout `m` when `q(h') = q(h)`. Together
with the macro target `G(h') = ī(G(h))`, this is Definition 3 for the readout model. -/
def PreservesResidual (m : Xbar → Y) (h h' : H) : Prop :=
  residual output probe m h' = residual output probe m h

/-- **The output change decomposes.** For any edit `h ↦ h'` and any readout `m`, the output change
is the readout's predicted change plus the change of the residual. -/
theorem output_change_decomposition (m : Xbar → Y) (h h' : H) :
    output h' - output h = (m (probe h') - m (probe h)) +
      (residual output probe m h' - residual output probe m h) := by
  simp only [residual]
  abel

/-- **Implementations have the predicted effect.** An edit that keeps the residual of `m` fixed
changes the output by exactly `m(G(h')) - m(G(h))`. Any two such edits that reach the same macro
value therefore have the same effect on the output. -/
theorem effect_of_residualPreserving {m : Xbar → Y} {h h' : H}
    (hq : PreservesResidual (output := output) (probe := probe) m h h') :
    output h' - output h = m (probe h') - m (probe h) := by
  rw [output_change_decomposition m h h', hq, sub_self, add_zero]

/-- **Auditing versus editing.** If an edit keeps the residual of the editing readout `mₑ` fixed,
then it moves the residual of the auditing readout `mₐ` by the difference of the two predicted
effects. -/
theorem residual_change_of_other_model {mAudit mEdit : Xbar → Y} {h h' : H}
    (hq : PreservesResidual (output := output) (probe := probe) mEdit h h') :
    residual output probe mAudit h' - residual output probe mAudit h =
      (mEdit (probe h') - mEdit (probe h)) - (mAudit (probe h') - mAudit (probe h)) := by
  have := effect_of_residualPreserving hq
  simp only [residual] at this ⊢
  rw [← this]
  abel

/-- **A valid edit is invalid for the audit when the models disagree.** If an edit keeps the
residual of the editing readout fixed, and the two readouts predict different effects for it,
then the edit changes the auditing residual: it is not an implementation for the auditing
model. -/
theorem not_preserving_of_effects_differ {mAudit mEdit : Xbar → Y} {h h' : H}
    (hq : PreservesResidual (output := output) (probe := probe) mEdit h h')
    (hne : mEdit (probe h') - mEdit (probe h) ≠ mAudit (probe h') - mAudit (probe h)) :
    ¬ PreservesResidual (output := output) (probe := probe) mAudit h h' := by
  intro ha
  apply hne
  have := residual_change_of_other_model (mAudit := mAudit) hq
  rw [ha, sub_self] at this
  exact (sub_eq_zero.1 this.symm)

end Readout

/-! ## The interpretability illusion in two neurons -/

namespace Illusion

/-- Two hidden neurons. The first one varies with the input and lies in the kernel of the output
map. The second one moves the output but stays at zero on natural inputs: a dormant pathway. -/
abbrev Hidden := Fin 2 → ℝ

/-- The output reads only the dormant neuron. -/
def output (h : Hidden) : ℝ := h 1

/-- The macro variable is the coordinate along the patching direction `v = (1, 1)`:
`x̄ = ⟨v, h⟩`. -/
def probe (h : Hidden) : ℝ := h 0 + h 1

/-- Natural inputs keep the dormant neuron at zero. -/
def IsNatural (h : Hidden) : Prop := h 1 = 0

/-- The auditing readout: the audited effect of `x̄` on the output is zero, `m(x̄) = 0`. -/
def auditReadout : ℝ → ℝ := fun _ ↦ 0

/-- The editing readout: along `v`, the output moves by half the change of `x̄`,
`m(x̄) = x̄ / 2`. -/
noncomputable def editReadout : ℝ → ℝ := fun x ↦ x / 2

/-- The edit along `v` that raises `x̄` by one: `h ↦ h + v / ‖v‖² = h + (1/2, 1/2)`. -/
noncomputable def editAlongV (h : Hidden) : Hidden := h + ![1 / 2, 1 / 2]

/-- A natural change that raises `x̄` by one: it moves only the first neuron. -/
def naturalShift (h : Hidden) : Hidden := h + ![1, 0]

/-- On natural inputs the auditing readout is exact: the auditing residual is zero. -/
theorem audit_exact_on_natural {h : Hidden} (hh : IsNatural h) :
    residual output probe auditReadout h = 0 := by
  simp only [IsNatural, Fin.isValue, residual, output, auditReadout, sub_zero] at hh ⊢
  exact hh

/-- Both edits raise the macro variable by one. -/
theorem probe_edits (h : Hidden) :
    probe (editAlongV h) = probe h + 1 ∧ probe (naturalShift h) = probe h + 1 := by
  simp only [probe, editAlongV, naturalShift, Pi.add_apply]
  constructor <;> simp <;> ring

/-- **The audit sees no effect.** The natural shift keeps the auditing residual fixed and leaves the
output unchanged: the audited effect of raising `x̄` is zero. -/
theorem natural_shift_no_effect (h : Hidden) :
    PreservesResidual (output := output) (probe := probe) auditReadout h (naturalShift h) ∧
      output (naturalShift h) - output h = 0 := by
  simp [PreservesResidual, residual, output, auditReadout, naturalShift]

/-- **The edit has a large effect.** The edit along `v` raises the output by `1/2`. -/
theorem edit_effect (h : Hidden) : output (editAlongV h) - output h = 1 / 2 := by
  simp [output, editAlongV]

/-- **The illusion is a change of the auditing residual.** The edit along `v` changes the auditing
residual by `1/2`, which is its whole effect on the output. So it is not an implementation of
"raise `x̄` by one" for the auditing model. -/
theorem edit_changes_audit_residual (h : Hidden) :
    residual output probe auditReadout (editAlongV h) - residual output probe auditReadout h =
      1 / 2 ∧
      ¬ PreservesResidual (output := output) (probe := probe) auditReadout h (editAlongV h) := by
  have hres : residual output probe auditReadout (editAlongV h) -
      residual output probe auditReadout h = 1 / 2 := by
    simp [residual, output, auditReadout, editAlongV]
  refine ⟨hres, fun hp ↦ ?_⟩
  rw [PreservesResidual] at hp
  rw [hp, sub_self] at hres
  norm_num at hres

/-- **The edit is valid for the editing model.** The edit along `v` keeps the editing residual
`Y - x̄ / 2` fixed. So the same edit is an implementation for the editing readout and not for the
auditing readout: auditing and editing are different questions, and their answers (no effect,
effect `1/2`) do not contradict each other. -/
theorem edit_valid_for_edit_model (h : Hidden) :
    PreservesResidual (output := output) (probe := probe) editReadout h (editAlongV h) := by
  simp only [PreservesResidual, residual, output, probe, editReadout, editAlongV, Pi.add_apply]
  simp
  ring

end Illusion

/-! ## Least squares and the conditional mean of the residual -/

namespace LeastSquares

open Finset

variable {m : ℕ}

/-- The sum of squared residuals of the affine readout `y ≈ b + a g` on `m` data points. -/
def sse (g y : Fin m → ℝ) (b a : ℝ) : ℝ := ∑ i, (y i - b - a * g i) ^ 2

/-- `(b, a)` is a **least-squares fit with intercept**: no other affine readout has a smaller sum
of squared residuals. This is the fit of Section 7.1, for one output coordinate. -/
def IsLeastSquaresFit (g y : Fin m → ℝ) (b a : ℝ) : Prop :=
  ∀ b' a', sse g y b a ≤ sse g y b' a'

/-- The residuals `rᵢ = yᵢ - b - a gᵢ` of an affine readout. -/
def resid (g y : Fin m → ℝ) (b a : ℝ) (i : Fin m) : ℝ := y i - b - a * g i

/-- **First-order condition.** If moving the residuals along a direction `d` never lowers the sum
of squares, the residuals are orthogonal to `d`. -/
theorem sum_mul_eq_zero_of_min {r d : Fin m → ℝ}
    (h : ∀ t : ℝ, ∑ i, r i ^ 2 ≤ ∑ i, (r i - t * d i) ^ 2) : ∑ i, r i * d i = 0 := by
  have expand : ∀ t : ℝ, ∑ i, (r i - t * d i) ^ 2 =
      ∑ i, r i ^ 2 - 2 * t * ∑ i, r i * d i + t ^ 2 * ∑ i, d i ^ 2 := by
    intro t
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  set S := ∑ i, r i * d i
  set Q := ∑ i, d i ^ 2
  have hQ : 0 ≤ Q := sum_nonneg fun i _ ↦ sq_nonneg _
  have key : ∀ t : ℝ, 2 * t * S ≤ t ^ 2 * Q := fun t ↦ by linarith [h t, expand t]
  -- Take `t = S / (Q + 1)`, so that `S = t (Q + 1)`.
  have hpos : 0 < Q + 1 := by linarith
  set t := S / (Q + 1)
  have hSt : S = t * (Q + 1) := by rw [div_mul_cancel₀ _ hpos.ne']
  have key' := key t
  rw [hSt] at key'
  -- Then `2 t² (Q + 1) ≤ t² Q`, so `t² (Q + 2) ≤ 0` and `t = 0`.
  have ht : t ^ 2 * (Q + 2) ≤ 0 := by nlinarith
  have ht0 : t = 0 := by nlinarith [sq_nonneg t]
  rw [hSt, ht0, zero_mul]

/-- **The normal equations.** The residuals of a least-squares fit with intercept sum to zero
(zero mean) and are orthogonal to the macro variable (zero correlation). -/
theorem normal_equations {g y : Fin m → ℝ} {b a : ℝ} (hfit : IsLeastSquaresFit g y b a) :
    ∑ i, resid g y b a i = 0 ∧ ∑ i, resid g y b a i * g i = 0 := by
  constructor
  · have := sum_mul_eq_zero_of_min (r := resid g y b a) (d := fun _ ↦ 1) fun t ↦
      calc ∑ i, resid g y b a i ^ 2 = sse g y b a := rfl
        _ ≤ sse g y (b + t) a := hfit _ _
        _ = ∑ i, (resid g y b a i - t * 1) ^ 2 :=
            sum_congr rfl fun i _ ↦ by simp only [resid]; ring
    simpa using this
  · exact sum_mul_eq_zero_of_min (r := resid g y b a) (d := g) fun t ↦
      calc ∑ i, resid g y b a i ^ 2 = sse g y b a := rfl
        _ ≤ sse g y b (a + t) := hfit _ _
        _ = ∑ i, (resid g y b a i - t * g i) ^ 2 :=
            sum_congr rfl fun i _ ↦ by simp only [resid]; ring

/-- **Zero conditional mean for a two-valued macro variable.** If the macro variable takes only the
values `u ≠ w`, the residuals of a least-squares fit sum to zero within each of the two groups. -/
theorem conditional_mean_zero_of_two_values {g y : Fin m → ℝ} {b a u w : ℝ} (huw : u ≠ w)
    (hg : ∀ i, g i = u ∨ g i = w) (hfit : IsLeastSquaresFit g y b a) :
    ∑ i ∈ univ.filter (fun i ↦ g i = w), resid g y b a i = 0 ∧
      ∑ i ∈ univ.filter (fun i ↦ g i = u), resid g y b a i = 0 := by
  obtain ⟨h0, h1⟩ := normal_equations hfit
  set r := resid g y b a
  have split : ∀ f : Fin m → ℝ, ∑ i, f i =
      ∑ i ∈ univ.filter (fun i ↦ g i = w), f i + ∑ i ∈ univ.filter (fun i ↦ ¬ g i = w), f i :=
    fun f ↦ (sum_filter_add_sum_filter_not _ _ _).symm
  have hnot : univ.filter (fun i ↦ ¬ g i = w) = univ.filter (fun i ↦ g i = u) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rcases hg i with hi | hi <;> simp [hi, huw, Ne.symm huw]
  have hw : ∑ i ∈ univ.filter (fun i ↦ g i = w), r i * g i =
      w * ∑ i ∈ univ.filter (fun i ↦ g i = w), r i := by
    rw [mul_sum]; exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]; ring
  have hu : ∑ i ∈ univ.filter (fun i ↦ g i = u), r i * g i =
      u * ∑ i ∈ univ.filter (fun i ↦ g i = u), r i := by
    rw [mul_sum]; exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]; ring
  rw [split, hnot] at h0
  rw [split (fun i ↦ r i * g i), hnot, hw, hu] at h1
  have hsub : (w - u) * ∑ i ∈ univ.filter (fun i ↦ g i = w), r i = 0 := by
    linear_combination h1 - u * h0
  have hwu : w - u ≠ 0 := sub_ne_zero.2 (Ne.symm huw)
  have hW := (mul_eq_zero.1 hsub).resolve_left hwu
  exact ⟨hW, by linarith⟩

/-- The three-point data set of the counterexample: `x̄ = (-1, 0, 1)` and `y = (1, 0, 1)`. -/
def gData : Fin 3 → ℝ := ![-1, 0, 1]

/-- The outputs of the counterexample: `y = x̄²`. -/
def yData : Fin 3 → ℝ := ![1, 0, 1]

/-- The flat readout `y ≈ 2/3` is a least-squares fit of the three-point data. -/
theorem counterexample_fit : IsLeastSquaresFit gData yData (2 / 3) 0 := by
  intro b' a'
  simp only [sse, Fin.sum_univ_three, gData, yData]
  norm_num
  nlinarith [sq_nonneg a', sq_nonneg (b' - 2 / 3)]

/-- **Least squares need not give zero conditional mean.** For the data `x̄ = (-1, 0, 1)`,
`y = (1, 0, 1)`, every least-squares fit with intercept has residual `-2/3` at the point `x̄ = 0`,
the only point with that value. So the residual's mean given `x̄ = 0` is `-2/3`, not zero. A fit
exists (`counterexample_fit`), so the statement is not vacuous. -/
theorem conditional_mean_counterexample {b a : ℝ} (hfit : IsLeastSquaresFit gData yData b a) :
    resid gData yData b a 1 = -2 / 3 := by
  obtain ⟨h0, h1⟩ := normal_equations hfit
  simp only [resid, Fin.sum_univ_three, gData, yData] at h0 h1 ⊢
  norm_num at h0 h1 ⊢
  linarith

end LeastSquares

end AuditEdit

end ConstructiveAbstraction
