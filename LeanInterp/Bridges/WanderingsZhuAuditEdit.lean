import LeanInterp.Bridges.WanderingsGeiger
import LeanInterp.Wanderings.Counterfactual
import LeanInterp.ConstructiveAbstraction.AuditEdit

/-!
# Bridge: auditing and editing as observational and counterfactual faithfulness

This file relates Zhu et al., Section 7, to Wanderings, Section 6.

Zhu, Garrido Mejia and Janzing read a probe `x̄ = G(h)` on a hidden state `h` with a **readout
model** `Y ≈ m(x̄)`, whose macro noise is the residual `q(h) = Y(h) - m(G(h))`. **Auditing** fixes
the readout from natural changes; **editing** picks interventions with a desired effect. An edit
`h ↦ h'` implements the macro intervention `ī` for the readout `m` when it hits the macro target
`G(h') = ī(G(h))` and keeps the residual fixed (Definition 3 for the readout model).

**The dictionary.** Cases are hidden states. The target explanation observes the output `Y(h)`
of the hidden state. The proxy explanation observes the readout `m(G(h))` of the probe. The state
alignment is the probe `G`, and observations are transported by the identity
(`readoutInterpretation`). An edit `e` paired with `ī` is a study arm (`readoutArm`). The effect
map reads the output value.

**The results.**

* `observationalResidual_eq_zero_iff`: the observational residual vanishes on a set of cases
  exactly when the readout's residual `q` vanishes there. So an exact audit on natural states is
  observational faithfulness on natural states.
* `effectResidual_eq`: when the edit hits the macro target, the counterfactual effect residual
  `r_cf` (Equation 6.34) is the change of the residual, `‖q(e h) - q(h)‖`.
* `isImplementation_iff`: an edit is an implementation for the readout model exactly when the arm
  has zero defect (Equation 6.19) and zero effect residual at every case.
* `Illusion.audit_faithful_observationally`: the interpretability illusion. The auditing readout
  has zero observational residual on natural states, and effect residual `1/2` for the edit
  along `v`.
* `Illusion.edit_faithful_counterfactually`: the editing readout has zero effect residual for
  the same edit, and a nonzero observational residual on natural states. So neither notion of
  faithfulness implies the other.
-/

noncomputable section

namespace Bridges.WanderingsZhu

open CategoryTheory Wanderings Bridges.WanderingsGeiger ConstructiveAbstraction.AuditEdit
open scoped ENNReal

variable {H Xbar Y : Type*} [NormedAddCommGroup Y]

/-! ### The readout interpretation and its arms -/

/-- **The hidden explanation.** The case `h` reaches the hidden state `h`, and we observe the
network output `Y(h)`. -/
def hiddenRuns (output : H → Y) : StatefulMechanism (Discrete H) (Codiscrete H) (Codiscrete Y)
    where
  state := Discrete.functor Codiscrete.mk
  readout := Codiscrete.functorOfFun output

/-- **The readout explanation.** The case `h` reaches the probe value `G(h)`, and we observe the
readout `m(G(h))`. -/
def readoutRuns (probe : H → Xbar) (m : Xbar → Y) :
    StatefulMechanism (Discrete H) (Codiscrete Xbar) (Codiscrete Y) where
  state := Discrete.functor fun h => Codiscrete.mk (probe h)
  readout := Codiscrete.functorOfFun m

/-- **The interpretation of a network by a readout model.** The state alignment is the probe `G`
and observations are transported by the identity. Every gap is the unique arrow of a codiscrete
category. -/
def readoutInterpretation (output : H → Y) (probe : H → Xbar) (m : Xbar → Y) :
    StatefulInterpretation (hiddenRuns output) (readoutRuns probe m) where
  stateTransport := Codiscrete.functorOfFun probe
  observationTransport := 𝟭 _
  stateGap := Codiscrete.natTrans
  readoutGap := Codiscrete.natTrans

/-- **The arm of an edit** `e` paired with a macro intervention `ī` (Equation 6.22). The target
edit moves the hidden state; the proxy edit moves the probe value. -/
def readoutArm (output : H → Y) (probe : H → Xbar) (m : Xbar → Y) (e : H → H)
    (ibar : Xbar → Xbar) : StudyArm (readoutInterpretation output probe m) where
  pairing :=
    { targetEdit := Codiscrete.functorOfFun e
      proxyEdit := Codiscrete.functorOfFun ibar }
  intervened :=
    { stateTransport := Codiscrete.functorOfFun probe
      observationTransport := 𝟭 _
      stateGap := Codiscrete.natTrans
      readoutGap := Codiscrete.natTrans }
  defect := Codiscrete.natTrans

/-- **The effect map** `Ξ` (Equation 6.32): read the output value. -/
def outputEffect : Codiscrete Y → Y := Codiscrete.as

/-- **The cases in a set** `P` of hidden states, for example the natural ones. -/
def casesIn (P : H → Prop) : Discrete {h // P h} ⥤ Discrete H :=
  Discrete.functor fun h => ⟨h.val⟩

section General

variable {output : H → Y} {probe : H → Xbar} {m : Xbar → Y} {e : H → H} {ibar : Xbar → Xbar}

/-! ### Auditing is observational faithfulness -/

/-- **An exact audit is zero observational residual.** Under the discrete metric on outputs, the
observational residual (Equation 6.7) on the cases in `P` is zero exactly when the readout's
residual `q(h) = Y(h) - m(G(h))` is zero at every `h` in `P`. -/
theorem observationalResidual_eq_zero_iff (P : H → Prop) :
    (readoutInterpretation output probe m).toBasic.observationalResidual
        ((discreteMetric Y).comap Codiscrete.as) (casesIn P) = 0 ↔
      ∀ h, P h → residual output probe m h = 0 := by
  change (discreteMetric Y).supDist (fun h : Discrete {h // P h} => output h.as.val)
    (fun h => m (probe h.as.val)) = 0 ↔ _
  rw [discreteMetric_supDist_eq_zero_iff]
  simp only [ConstructiveAbstraction.AuditEdit.residual, sub_eq_zero]
  exact ⟨fun hall h hP => hall ⟨⟨h, hP⟩⟩, fun hall h => hall h.as.val h.as.property⟩

/-! ### Editing is counterfactual faithfulness -/

/-- The effect residual (Equation 6.34) spelled out: the readout's predicted change minus the
output's actual change. -/
theorem effectResidual_eq_sub (h : H) :
    (readoutArm output probe m e ibar).effectResidual (𝟭 _) ⟨h⟩ outputEffect =
      ‖(m (ibar (probe h)) - m (probe h)) - (output (e h) - output h)‖ := rfl

/-- **The effect residual is the change of the residual.** If the edit hits the macro target at
`h`, `G(e h) = ī(G(h))`, then `r_cf(h) = ‖q(e h) - q(h)‖`. -/
theorem effectResidual_eq {h : H} (target : probe (e h) = ibar (probe h)) :
    (readoutArm output probe m e ibar).effectResidual (𝟭 _) ⟨h⟩ outputEffect =
      ‖residual output probe m (e h) - residual output probe m h‖ := by
  rw [effectResidual_eq_sub, ← target, ← norm_neg]
  congr 1
  simp only [ConstructiveAbstraction.AuditEdit.residual]
  abel

/-- **Preserving the residual is perfect counterfactual transport.** If the edit hits the macro
target at `h`, it keeps the readout's residual fixed exactly when `r_cf(h) = 0`. -/
theorem preservesResidual_iff {h : H} (target : probe (e h) = ibar (probe h)) :
    PreservesResidual (output := output) (probe := probe) m h (e h) ↔
      (readoutArm output probe m e ibar).effectResidual (𝟭 _) ⟨h⟩ outputEffect = 0 := by
  rw [effectResidual_eq target, norm_eq_zero, sub_eq_zero]
  rfl

omit [NormedAddCommGroup Y] in
/-- **Zero defect is the macro target.** Under the discrete metric on probe values, the arm has
zero defect residual (Equation 6.19) exactly when `G(e h) = ī(G(h))` at every hidden state. -/
theorem residual_eq_zero_iff :
    (readoutArm output probe m e ibar).residual ((discreteMetric Xbar).comap Codiscrete.as)
        (𝟭 _) = 0 ↔
      ∀ h, probe (e h) = ibar (probe h) := by
  change (discreteMetric Xbar).supDist (fun h : Discrete H => probe (e h.as))
    (fun h => ibar (probe h.as)) = 0 ↔ _
  rw [discreteMetric_supDist_eq_zero_iff]
  exact ⟨fun hall h => hall ⟨h⟩, fun hall h => hall h.as⟩

/-- **Definition 3 for a readout model is zero defect plus zero effect residual.** The edit `e`
hits the macro target and keeps the residual of `m` fixed at every hidden state exactly when its
arm has zero defect residual and zero effect residual at every case. -/
theorem isImplementation_iff :
    ((∀ h, probe (e h) = ibar (probe h)) ∧
        ∀ h, PreservesResidual (output := output) (probe := probe) m h (e h)) ↔
      (readoutArm output probe m e ibar).residual ((discreteMetric Xbar).comap Codiscrete.as)
          (𝟭 _) = 0 ∧
        ∀ h, (readoutArm output probe m e ibar).effectResidual (𝟭 _) ⟨h⟩ outputEffect = 0 := by
  rw [residual_eq_zero_iff]
  constructor
  · rintro ⟨target, preserves⟩
    exact ⟨target, fun h => (preservesResidual_iff (target h)).1 (preserves h)⟩
  · rintro ⟨target, zero⟩
    exact ⟨target, fun h => (preservesResidual_iff (target h)).2 (zero h)⟩

end General

/-! ### The interpretability illusion -/

namespace Illusion

open ConstructiveAbstraction.AuditEdit.Illusion

/-- The macro intervention "raise `x̄` by one". -/
def raiseByOne : ℝ → ℝ := fun x => x + 1

/-- The edit along `v` hits the macro target "raise `x̄` by one" at every hidden state. -/
theorem editAlongV_target (h : Hidden) : probe (editAlongV h) = raiseByOne (probe h) :=
  (probe_edits h).1

/-- **The illusion: observationally faithful, counterfactually not.** The auditing readout
`m = 0` has zero observational residual on natural states. Yet for the edit along `v`, which
hits the macro target, its effect residual is `1/2` at every hidden state. -/
theorem audit_faithful_observationally :
    (readoutInterpretation output probe auditReadout).toBasic.observationalResidual
        ((discreteMetric ℝ).comap Codiscrete.as) (casesIn IsNatural) = 0 ∧
      ∀ h, (readoutArm output probe auditReadout editAlongV raiseByOne).effectResidual (𝟭 _) ⟨h⟩
        outputEffect = 1 / 2 := by
  refine ⟨(observationalResidual_eq_zero_iff IsNatural).2 fun h hh => audit_exact_on_natural hh,
    fun h => ?_⟩
  rw [effectResidual_eq (editAlongV_target h), (edit_changes_audit_residual h).1]
  norm_num

/-- **The editing readout: counterfactually faithful, observationally not.** For the edit along
`v`, the editing readout `m(x̄) = x̄ / 2` has zero effect residual at every hidden state. Yet its
observational residual on natural states is nonzero: at `h = (2, 0)` it predicts `1` where the
output is `0`. So neither notion of faithfulness implies the other. -/
theorem edit_faithful_counterfactually :
    (∀ h, (readoutArm output probe editReadout editAlongV raiseByOne).effectResidual (𝟭 _) ⟨h⟩
        outputEffect = 0) ∧
      (readoutInterpretation output probe editReadout).toBasic.observationalResidual
        ((discreteMetric ℝ).comap Codiscrete.as) (casesIn IsNatural) ≠ 0 := by
  refine ⟨fun h => (preservesResidual_iff (editAlongV_target h)).1
    (edit_valid_for_edit_model h), fun hzero => ?_⟩
  have natural : IsNatural ![2, 0] := rfl
  have atTwo := (observationalResidual_eq_zero_iff IsNatural).1 hzero ![2, 0] natural
  simp only [ConstructiveAbstraction.AuditEdit.residual, output, probe, editReadout] at atTwo
  norm_num at atTwo

/-- Both arms of the illusion have zero defect: the edit along `v` hits the macro target, so the
two readouts differ only in their effect residuals. -/
theorem defects_zero (m : ℝ → ℝ) :
    (readoutArm output probe m editAlongV raiseByOne).residual
      ((discreteMetric ℝ).comap Codiscrete.as) (𝟭 _) = 0 :=
  residual_eq_zero_iff.2 editAlongV_target

end Illusion

end Bridges.WanderingsZhu
