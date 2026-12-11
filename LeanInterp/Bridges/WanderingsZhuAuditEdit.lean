import LeanInterp.Bridges.WanderingsGeiger
import LeanInterp.Wanderings.Counterfactual
import LeanInterp.ConstructiveAbstraction.AuditEdit

/-!
# Bridge: auditing and editing as observational and counterfactual faithfulness

This file relates Zhu et al., Section 7, to Wanderings, Section 6.

Zhu, Garrido Mejia and Janzing study a hidden state `h`, a probe `G` that reads a macro variable
`x̄ = G(h)`, and a **readout model** `m` that predicts the output, `Y ≈ m(x̄)`. Its macro noise is
the residual `q(h) = Y(h) - m(G(h))`. **Auditing** fits the readout to natural changes of the
input. **Editing** picks interventions with a desired effect. An edit `h ↦ h'` implements the
macro intervention `ī` for the readout `m` when it hits the macro target `G(h') = ī(G(h))` and
keeps the residual fixed. This is Zhu's Definition 3 with aggregation map `p = G` and macro noise
the residual of `m`.

**The dictionary.** In Wanderings the **target** is the system being explained and the **proxy**
is its explanation. Cases are hidden states. The target is the network: case `h` reaches state
`h`, and we observe `Y(h)`. The proxy is the readout model: case `h` reaches the probe value
`G(h)`, and we observe `m(G(h))`. The state alignment (the map from target states to proxy
states) is the probe `G`. Observations are transported by the identity
(`readoutInterpretation`). A **study arm** (Equation 6.22) pairs an edit `e` of hidden states
with a macro intervention `ī` (`readoutArm`). The effect map reads the output value. The gaps
carry no data: a codiscrete category has exactly one arrow between any two objects.

**The results.**

* `observationalResidual_eq_zero_iff`, `isObservationallyFaithful_zero_iff`: the observational
  residual vanishes on a set of cases exactly when the readout's residual `q` vanishes there.
  So an exact audit on natural states is `0`-observational faithfulness (Equation 6.8) on them.
* `effectResidual_eq`, `preservesResidual_iff`: when the edit hits the macro target, the effect
  residual `r_cf` (Equation 6.34) is the change of the residual, `‖q(e h) - q(h)‖`.
* `isCounterfactuallyFaithful_zero_iff`: an edit on the macro target keeps the residual fixed
  everywhere exactly when its arm is `0`-counterfactually faithful (Equation 6.36).
* `macroTarget_and_preserves_iff`: an edit is an implementation for the readout model exactly
  when the arm has zero defect (Equation 6.19) and zero effect residual at every case.
* `Illusion`: the interpretability illusion of Makelov et al., as Zhu et al. discuss it in
  Section 7. The edit along `v = (1, 1)` raises `x̄` by one. Both readouts have zero defect for
  it (`Illusion.defects_zero`). The auditing readout is observationally but not
  counterfactually faithful (`Illusion.audit_observational_not_counterfactual`). The editing
  readout is counterfactually but not observationally faithful
  (`Illusion.edit_counterfactual_not_observational`). So, in this example, neither kind of
  faithfulness implies the other (`Illusion.faithfulness_independent`).
-/

noncomputable section

namespace Bridges.WanderingsZhu

open CategoryTheory Wanderings Bridges.WanderingsGeiger ConstructiveAbstraction.AuditEdit
open scoped ENNReal

variable {H Xbar Y : Type*} [NormedAddCommGroup Y]

/-! ### The readout interpretation and its arms -/

/-- **The target: the network.** The case `h` reaches the hidden state `h`, and we observe the
network output `Y(h)`. -/
def hiddenRuns (output : H → Y) : StatefulMechanism (Discrete H) (Codiscrete H) (Codiscrete Y)
    where
  state := Discrete.functor Codiscrete.mk
  readout := Codiscrete.functorOfFun output

/-- **The proxy: the readout model.** The case `h` reaches the probe value `G(h)`, and we observe
the readout `m(G(h))`. -/
def readoutRuns (probe : H → Xbar) (m : Xbar → Y) :
    StatefulMechanism (Discrete H) (Codiscrete Xbar) (Codiscrete Y) where
  state := Discrete.functor fun h => Codiscrete.mk (probe h)
  readout := Codiscrete.functorOfFun m

/-- **The interpretation of a network by a readout model.** The state alignment is the probe `G`
and observations are transported by the identity. The gaps carry no data: a codiscrete category
has exactly one arrow between any two objects. -/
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
  -- After the edit, the alignment is still the probe `G`.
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

/-! ### Auditing and observational faithfulness -/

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

/-- **An exact audit is `0`-observational faithfulness** (Equation 6.8) on the cases in `P`. -/
theorem isObservationallyFaithful_zero_iff (P : H → Prop) :
    (readoutInterpretation output probe m).toBasic.IsObservationallyFaithful
        ((discreteMetric Y).comap Codiscrete.as) (casesIn P) 0 ↔
      ∀ h, P h → residual output probe m h = 0 := by
  rw [BasicInterpretation.IsObservationallyFaithful, nonpos_iff_eq_zero]
  exact observationalResidual_eq_zero_iff P

/-! ### Editing and counterfactual faithfulness -/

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
theorem defectResidual_eq_zero_iff :
    (readoutArm output probe m e ibar).residual ((discreteMetric Xbar).comap Codiscrete.as)
        (𝟭 _) = 0 ↔
      ∀ h, probe (e h) = ibar (probe h) := by
  change (discreteMetric Xbar).supDist (fun h : Discrete H => probe (e h.as))
    (fun h => ibar (probe h.as)) = 0 ↔ _
  rw [discreteMetric_supDist_eq_zero_iff]
  exact ⟨fun hall h => hall ⟨h⟩, fun hall h => hall h.as⟩

/-- **A residual-preserving edit is `0`-counterfactual faithfulness.** If the edit hits the macro
target everywhere, it keeps the residual of `m` fixed at every hidden state exactly when its arm,
as a one-arm study, is `0`-counterfactually faithful under the max statistic (Equation 6.36). -/
theorem isCounterfactuallyFaithful_zero_iff (target : ∀ h, probe (e h) = ibar (probe h)) :
    (∀ h, PreservesResidual (output := output) (probe := probe) m h (e h)) ↔
      IsCounterfactuallyFaithful (fun _ : Unit => readoutArm output probe m e ibar) (𝟭 _)
        outputEffect maxStatistic 0 := by
  unfold IsCounterfactuallyFaithful maxStatistic
  rw [nonpos_iff_eq_zero, ENNReal.iSup_eq_zero]
  constructor
  · rintro preserves ⟨_, ⟨h⟩⟩
    rw [(preservesResidual_iff (target h)).1 (preserves h), ENNReal.ofReal_zero]
  · intro zero h
    have atH := zero ((), ⟨h⟩)
    rw [ENNReal.ofReal_eq_zero] at atH
    exact (preservesResidual_iff (target h)).2 (le_antisymm atH (norm_nonneg _))

/-- **Definition 3 for a readout model is zero defect plus zero effect residual.** The edit `e`
hits the macro target and keeps the residual of `m` fixed at every hidden state exactly when its
arm has zero defect residual and zero effect residual at every case. -/
theorem macroTarget_and_preserves_iff :
    ((∀ h, probe (e h) = ibar (probe h)) ∧
        ∀ h, PreservesResidual (output := output) (probe := probe) m h (e h)) ↔
      (readoutArm output probe m e ibar).residual ((discreteMetric Xbar).comap Codiscrete.as)
          (𝟭 _) = 0 ∧
        ∀ h, (readoutArm output probe m e ibar).effectResidual (𝟭 _) ⟨h⟩ outputEffect = 0 := by
  rw [defectResidual_eq_zero_iff]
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

/-- Both arms of the illusion have zero defect, because the edit along `v` hits the macro target.
So the defect residual does not tell the two readouts apart. -/
theorem defects_zero (m : ℝ → ℝ) :
    (readoutArm output probe m editAlongV raiseByOne).residual
      ((discreteMetric ℝ).comap Codiscrete.as) (𝟭 _) = 0 :=
  defectResidual_eq_zero_iff.2 editAlongV_target

/-- **The illusion: zero observational residual, nonzero effect residual.** The auditing readout
`m = 0` has zero observational residual on natural states. Yet for the edit along `v`, which
hits the macro target, its effect residual is `1/2` at every hidden state. -/
theorem audit_observational_not_counterfactual :
    (readoutInterpretation output probe auditReadout).toBasic.observationalResidual
        ((discreteMetric ℝ).comap Codiscrete.as) (casesIn IsNatural) = 0 ∧
      ∀ h, (readoutArm output probe auditReadout editAlongV raiseByOne).effectResidual (𝟭 _) ⟨h⟩
        outputEffect = 1 / 2 := by
  refine ⟨(observationalResidual_eq_zero_iff IsNatural).2 fun h hh => audit_exact_on_natural hh,
    fun h => ?_⟩
  rw [effectResidual_eq (editAlongV_target h), (edit_changes_audit_residual h).1]
  norm_num

/-- **The editing readout: zero effect residual, nonzero observational residual.** For the edit
along `v`, the editing readout `m(x̄) = x̄ / 2` has zero effect residual at every hidden state.
Yet its observational residual on natural states is nonzero: at `h = (2, 0)` it predicts `1`
where the output is `0`. -/
theorem edit_counterfactual_not_observational :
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

/-- **Neither kind of faithfulness implies the other, in this example.** The auditing readout is
`0`-observationally faithful on natural states (Equation 6.8) but not `0`-counterfactually
faithful for the edit along `v` (Equation 6.36). The editing readout is the other way round. -/
theorem faithfulness_independent :
    ((readoutInterpretation output probe auditReadout).toBasic.IsObservationallyFaithful
        ((discreteMetric ℝ).comap Codiscrete.as) (casesIn IsNatural) 0 ∧
      ¬ IsCounterfactuallyFaithful
        (fun _ : Unit => readoutArm output probe auditReadout editAlongV raiseByOne) (𝟭 _)
        outputEffect maxStatistic 0) ∧
    (IsCounterfactuallyFaithful
        (fun _ : Unit => readoutArm output probe editReadout editAlongV raiseByOne) (𝟭 _)
        outputEffect maxStatistic 0 ∧
      ¬ (readoutInterpretation output probe editReadout).toBasic.IsObservationallyFaithful
        ((discreteMetric ℝ).comap Codiscrete.as) (casesIn IsNatural) 0) := by
  have audit := audit_observational_not_counterfactual
  have edit := edit_counterfactual_not_observational
  refine ⟨⟨le_of_eq audit.1, fun faithful => ?_⟩, ⟨?_, fun faithful => ?_⟩⟩
  · have preserves := (isCounterfactuallyFaithful_zero_iff editAlongV_target).2 faithful 0
    have zero := (preservesResidual_iff (editAlongV_target 0)).1 preserves
    rw [audit.2 0] at zero
    norm_num at zero
  · exact (isCounterfactuallyFaithful_zero_iff editAlongV_target).1 fun h =>
      (preservesResidual_iff (editAlongV_target h)).2 (edit.1 h)
  · exact edit.2 (nonpos_iff_eq_zero.1 faithful)

end Illusion

end Bridges.WanderingsZhu
