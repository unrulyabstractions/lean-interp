import LeanInterp.Wanderings.Observational

/-!
# Interventional faithfulness (Section 6, "Interventional Faithfulness"; Equations 6.10 to 6.25)

Observational faithfulness compares outputs. Interventional faithfulness edits both worlds
and asks whether the edited behaviors still match.

**States.** An edit acts inside the mechanism. So we factor the mechanism through a state
category `𝒲`: `𝕄 = 𝕆 ∘ 𝕎` with a state functor `𝕎 : 𝒳 → 𝒲` and a readout `𝕆 : 𝒲 → 𝒴`.

**Interventions.** An intervention is an endofunctor `𝘑𝒲 : 𝒲 → 𝒲` on states. It changes the
mechanism on the nose: `edit(𝕎) = 𝘑𝒲 ∘ 𝕎` and `edit(𝕄) = 𝕆 ∘ edit(𝕎)` (Equation 6.10).

**Interpretations with states.** An interpretation now also carries a state alignment
`𝘐𝒲 : 𝒲_t → 𝒲_p` with gaps `φ𝕎 : 𝘐𝒲 ∘ 𝕎_t ⇒ 𝕎_p` and `φ𝕆 : 𝘐𝕐 ∘ 𝕆_t ⇒ 𝕆_p ∘ 𝘐𝒲`. These
paste into the mechanism gap `φ𝕄`.

**The defect.** Edit the target with `𝘑_t` and the proxy with `𝘑_p`. The intervened
interpretation `𝕀^𝑱` relates the two edited explanations. The defect
`δ𝒲 : 𝘐𝒲^𝑱 ∘ 𝘑_t ⇒ 𝘑_p ∘ 𝘐𝒲` compares "edit, then interpret" with "interpret, then edit"
(Equations 6.16, 6.17). Its size on the states the target reaches is the defect residual.

Main declarations:

* `StatefulMechanism`, `StatefulMechanism.edit`: Equations 6.10 and 6.11.
* `StatefulInterpretation`, `StatefulInterpretation.toBasic`: the state alignment and the
  pasting into `φ𝕄`.
* `InterventionalPairing`: Equation 6.14.
* `Defect`, `StatefulInterpretation.pastedStateGap`, `IsPastingOf`: Equations 6.16 to 6.18.
* `defectResidual`: Equations 6.19 and 6.20.
* `stateResidual_intervened_le`: the bound
  `‖φ𝕎^𝑱 ∘ 𝕏‖ ≤ Lip(𝘑_p) · ‖φ𝕎 ∘ 𝕏‖ + r_δ` stated after Equation 6.19.
* `defectResidual_eq_zero_of_perfect`: Equation 6.21.
* `StudyArm`, `StudyArm.compose`, `StudyArm.residual_compose_le`: Equations 6.22 to 6.24,
  and a bound for composite arms that the paper does not state.
* `proxyOnlyDefectResidual`, `proxyOnlyDefectResidual_close`: footnote 43, running the proxy
  on its own states.
* `IsInterventionallyFaithful`, `maxStatistic`, `meanStatistic`: Equation 6.25.
* `IsMonotoneSubadditive`: the property of the max and the mean that the counterfactual bound
  needs.
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor
open scoped ENNReal

universe u v

/-! ### Mechanisms with states and their edits (Equations 6.10, 6.11) -/

/-- **A mechanism factored through states** (Section 6): `𝕄 = 𝕆 ∘ 𝕎`. The state functor
`𝕎` runs the mechanism up to the place where we edit. The readout `𝕆` finishes the
computation. -/
structure StatefulMechanism (Input : Type*) [Category Input] (State : Type*) [Category State]
    (Obs : Type*) [Category Obs] where
  /-- The state functor `𝕎 : 𝒳 → 𝒲`. -/
  state : Input ⥤ State
  /-- The readout functor `𝕆 : 𝒲 → 𝒴`. -/
  readout : State ⥤ Obs

namespace StatefulMechanism

variable {Input : Type*} [Category Input] {State : Type*} [Category State]
  {Obs : Type*} [Category Obs] (S : StatefulMechanism Input State Obs)

/-- The mechanism `𝕄 = 𝕆 ∘ 𝕎`. -/
def mechanism : Input ⥤ Obs := S.state ⋙ S.readout

/-- **The edited mechanism** (Equation 6.10). An intervention is a state endofunctor `𝘑𝒲`.
It changes the state functor to `edit(𝕎) = 𝘑𝒲 ∘ 𝕎` and leaves the readout alone, so
`edit(𝕄) = 𝕆 ∘ edit(𝕎)`. The evaluation is untouched, `𝘑𝕏 = id`. -/
def edit (J : State ⥤ State) : StatefulMechanism Input State Obs where
  state := S.state ⋙ J
  readout := S.readout

/-- Equation 6.10 holds on the nose: `edit(𝕄) = 𝕆 ∘ 𝘑𝒲 ∘ 𝕎`. -/
theorem edit_mechanism (J : State ⥤ State) :
    (S.edit J).mechanism = S.state ⋙ J ⋙ S.readout := rfl

/-- The empty edit changes nothing. -/
@[simp] theorem edit_id : S.edit (𝟭 State) = S := rfl

/-- Editing twice is editing once with the composite edit (used for composite study arms,
Equation 6.24). -/
@[simp] theorem edit_edit (J₁ J₂ : State ⥤ State) : (S.edit J₁).edit J₂ = S.edit (J₁ ⋙ J₂) :=
  rfl

/-- **The edited explanation** `edit(𝔼) = (edit(𝕄), 𝕏, edit(𝕐))` (Equation 6.11). Its
observation is `edit(𝕐) = edit(𝕄) ∘ 𝕏`, as Equation 6.10 requires. -/
def editedExplanation {Index : Type*} [Category Index] (evaluation : Index ⥤ Input)
    (J : State ⥤ State) : Explanation Index Input Obs Obs :=
  Explanation.ofMechanism evaluation (S.edit J).mechanism

end StatefulMechanism

/-! ### Interpretations with a state alignment -/

variable {Index : Type*} [Category Index] {Input : Type*} [Category Input]
  {Wt : Type*} [Category Wt] {Wp : Type*} [Category Wp]
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]

/-- **An interpretation with a state alignment** (Section 6, Interventional Faithfulness).
Under the working assumptions it has: a state alignment `𝘐𝒲 : 𝒲_t → 𝒲_p`, an observation
transport `𝘐𝕐`, a state gap `φ𝕎 : 𝘐𝒲 ∘ 𝕎_t ⇒ 𝕎_p` and a readout gap
`φ𝕆 : 𝘐𝕐 ∘ 𝕆_t ⇒ 𝕆_p ∘ 𝘐𝒲`. -/
structure StatefulInterpretation (St : StatefulMechanism Input Wt Yt)
    (Sp : StatefulMechanism Input Wp Yp) where
  /-- The state alignment `𝘐𝒲 : 𝒲_t → 𝒲_p`. -/
  stateTransport : Wt ⥤ Wp
  /-- The observation transport `𝘐𝕐 : 𝒴_t → 𝒴_p`. -/
  observationTransport : Yt ⥤ Yp
  /-- The state gap `φ𝕎 : 𝘐𝒲 ∘ 𝕎_t ⇒ 𝕎_p`. -/
  stateGap : St.state ⋙ stateTransport ⟶ Sp.state
  /-- The readout gap `φ𝕆 : 𝘐𝕐 ∘ 𝕆_t ⇒ 𝕆_p ∘ 𝘐𝒲`. -/
  readoutGap : St.readout ⋙ observationTransport ⟶ stateTransport ⋙ Sp.readout

namespace StatefulInterpretation

variable {St : StatefulMechanism Input Wt Yt} {Sp : StatefulMechanism Input Wp Yp}
  (I : StatefulInterpretation St Sp)

/-- **The state and readout gaps paste into the mechanism gap** (Section 6). Run the readout
gap on target states, then the proxy readout on the state gap:
`φ𝕄 = (𝕆_p ∘ φ𝕎) · (φ𝕆 ∘ 𝕎_t) : 𝘐𝕐 ∘ 𝕆_t ∘ 𝕎_t ⇒ 𝕆_p ∘ 𝕎_p`. -/
def toBasic : BasicInterpretation St.mechanism Sp.mechanism where
  observationTransport := I.observationTransport
  mechanismGap := whiskerLeft St.state I.readoutGap ≫ whiskerRight I.stateGap Sp.readout

/-- The **state residual** `‖φ𝕎 ∘ 𝕏‖`: the size of the state gap over the evaluated cases,
measured with a Lawvere metric `dW` on proxy states. -/
def stateResidual (dW : LawvereMetric Wp) (evaluation : Index ⥤ Input) : ℝ≥0∞ :=
  dW.gapSize (evaluation ⋙ St.state ⋙ I.stateTransport) (evaluation ⋙ Sp.state)

end StatefulInterpretation

/-! ### Interventional pairings, the intervened interpretation and the defect -/

/-- **An interventional pairing** `𝑱 = (𝕁_t, 𝕁_p)` (Equations 6.12 to 6.14). One state edit
for the target and one for the proxy. -/
structure InterventionalPairing (Wt : Type*) [Category Wt] (Wp : Type*) [Category Wp] where
  /-- The target edit `𝘑_t𝒲 : 𝒲_t → 𝒲_t`. -/
  targetEdit : Wt ⥤ Wt
  /-- The proxy edit `𝘑_p𝒲 : 𝒲_p → 𝒲_p`. -/
  proxyEdit : Wp ⥤ Wp

/-- **The intervened interpretation** `𝕀^𝑱 : edit_t(𝔼_t) → edit_p(𝔼_p)` (Equation 6.15): an
interpretation between the two edited explanations. It has its own state alignment
`𝘐𝒲^𝑱` and its own observation transport `𝘐𝕐^𝑱`. -/
abbrev IntervenedInterpretation (St : StatefulMechanism Input Wt Yt)
    (Sp : StatefulMechanism Input Wp Yp) (J : InterventionalPairing Wt Wp) :=
  StatefulInterpretation (St.edit J.targetEdit) (Sp.edit J.proxyEdit)

/-- **The defect transform on states** `δ𝒲 : 𝘐𝒲^𝑱 ∘ 𝘑_t ⇒ 𝘑_p ∘ 𝘐𝒲` (Equations 6.16 and
6.17). It compares "edit in the target, then interpret with `𝕀^𝑱`" with "interpret with `𝕀`,
then edit in the proxy". -/
abbrev Defect (originalAlignment intervenedAlignment : Wt ⥤ Wp)
    (J : InterventionalPairing Wt Wp) :=
  J.targetEdit ⋙ intervenedAlignment ⟶ originalAlignment ⋙ J.proxyEdit

namespace StatefulInterpretation

variable {St : StatefulMechanism Input Wt Yt} {Sp : StatefulMechanism Input Wp Yp}

/-- **The pasting of Equation 6.18** on states:
`φ𝕎^𝑱 = (𝘑_p ∘ φ𝕎) · (δ𝒲 ∘ 𝕎_t) : 𝘐𝒲^𝑱 ∘ 𝘑_t ∘ 𝕎_t ⇒ 𝘑_p ∘ 𝕎_p`. -/
def pastedStateGap (I : StatefulInterpretation St Sp) (J : InterventionalPairing Wt Wp)
    {intervenedAlignment : Wt ⥤ Wp} (δ : Defect I.stateTransport intervenedAlignment J) :
    (St.state ⋙ J.targetEdit) ⋙ intervenedAlignment ⟶ Sp.state ⋙ J.proxyEdit :=
  whiskerLeft St.state δ ≫ whiskerRight I.stateGap J.proxyEdit

/-- **Equation 6.18 as an axiom.** The state gap of the intervened interpretation is the
pasting of the original state gap and the defect: `φ∙^𝑱 = (𝕁_p ∘ φ∙) · (δ∙ ∘ 𝔻_t)`. The paper
reads this as the axiom of a modification. -/
def IsPastingOf (I : StatefulInterpretation St Sp) {J : InterventionalPairing Wt Wp}
    (IJ : IntervenedInterpretation St Sp J) (δ : Defect I.stateTransport IJ.stateTransport J) :
    Prop :=
  IJ.stateGap = I.pastedStateGap J δ

/-- Build the intervened interpretation from a defect, so that Equation 6.18 holds by
construction. -/
def intervenedOfDefect (I : StatefulInterpretation St Sp) (J : InterventionalPairing Wt Wp)
    (intervenedAlignment : Wt ⥤ Wp) (δ : Defect I.stateTransport intervenedAlignment J)
    (intervenedTransport : Yt ⥤ Yp)
    (readoutGap : St.readout ⋙ intervenedTransport ⟶ intervenedAlignment ⋙ Sp.readout) :
    IntervenedInterpretation St Sp J where
  stateTransport := intervenedAlignment
  observationTransport := intervenedTransport
  stateGap := I.pastedStateGap J δ
  readoutGap := readoutGap

/-- **The pasting axiom holds for the intervened interpretation built from a defect**
(Equation 6.18): its state gap is the pasting of the original state gap with the defect. -/
theorem intervenedOfDefect_isPastingOf (I : StatefulInterpretation St Sp)
    (J : InterventionalPairing Wt Wp) (intervenedAlignment : Wt ⥤ Wp)
    (δ : Defect I.stateTransport intervenedAlignment J) (intervenedTransport : Yt ⥤ Yp)
    (readoutGap : St.readout ⋙ intervenedTransport ⟶ intervenedAlignment ⋙ Sp.readout) :
    I.IsPastingOf (I.intervenedOfDefect J intervenedAlignment δ intervenedTransport readoutGap)
      δ := rfl

end StatefulInterpretation

/-! ### The defect residual and the triangle bound (Equations 6.19 to 6.21) -/

/-- **The defect residual** `r_δ = ‖δ∙ ∘ 𝔻_t‖` (Equations 6.19 and 6.20). For each case `i`
take the target state `w_t = 𝕎_t(𝕏(i))` and measure the distance between the two routes out
of it: `r_δ = sup_i d(𝘐𝒲^𝑱(𝘑_t(w_t)), 𝘑_p(𝘐𝒲(w_t)))`. Like every size in the paper it depends
only on the two routes, not on the components of `δ`. -/
def defectResidual (dW : LawvereMetric Wp) (evaluation : Index ⥤ Input)
    (targetState : Input ⥤ Wt) (originalAlignment intervenedAlignment : Wt ⥤ Wp)
    (J : InterventionalPairing Wt Wp) : ℝ≥0∞ :=
  dW.gapSize (evaluation ⋙ targetState ⋙ J.targetEdit ⋙ intervenedAlignment)
    (evaluation ⋙ targetState ⋙ originalAlignment ⋙ J.proxyEdit)

/-- Equation 6.20 spelled out: `r_δ ≤ ε` exactly when every reached target state has its
two routes within `ε`. -/
theorem defectResidual_le_iff (dW : LawvereMetric Wp) (evaluation : Index ⥤ Input)
    (targetState : Input ⥤ Wt) (originalAlignment intervenedAlignment : Wt ⥤ Wp)
    (J : InterventionalPairing Wt Wp) (ε : ℝ≥0∞) :
    defectResidual dW evaluation targetState originalAlignment intervenedAlignment J ≤ ε ↔
      ∀ i, let w := targetState.obj (evaluation.obj i)
        dW.dist (intervenedAlignment.obj (J.targetEdit.obj w))
          (J.proxyEdit.obj (originalAlignment.obj w)) ≤ ε :=
  dW.supDist_le_iff

/-- **Perfect interventional transport gives zero defect** (Equation 6.21). If
`𝕀^𝑱 ∘ 𝕁_t = 𝕁_p ∘ 𝕀` on the nose, then `r_δ = 0`. -/
theorem defectResidual_eq_zero_of_perfect (dW : LawvereMetric Wp) (evaluation : Index ⥤ Input)
    (targetState : Input ⥤ Wt) {originalAlignment intervenedAlignment : Wt ⥤ Wp}
    {J : InterventionalPairing Wt Wp}
    (perfect : J.targetEdit ⋙ intervenedAlignment = originalAlignment ⋙ J.proxyEdit) :
    defectResidual dW evaluation targetState originalAlignment intervenedAlignment J = 0 := by
  unfold defectResidual
  rw [perfect]
  exact dW.gapSize_self _

/-- **The triangle bound for intervened interpretations** (Section 6, after Equation 6.19).
Through the middle route of the pasting,
`‖φ𝕎^𝑱 ∘ 𝕏‖ ≤ Lip(𝘑_p) · ‖φ𝕎 ∘ 𝕏‖ + r_δ`.

The proof uses only the triangle inequality and the Lipschitz bound. It does not use the
pasting axiom 6.18, so the bound holds for every intervened interpretation. -/
theorem stateResidual_intervened_le {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input Wp Yp} (I : StatefulInterpretation St Sp)
    {J : InterventionalPairing Wt Wp} (IJ : IntervenedInterpretation St Sp J)
    (dW : LawvereMetric Wp) {L : ℝ≥0∞}
    (lipschitz : LawvereMetric.IsLipschitz dW dW L J.proxyEdit.obj)
    (evaluation : Index ⥤ Input) :
    IJ.stateResidual dW evaluation ≤
      L * I.stateResidual dW evaluation +
        defectResidual dW evaluation St.state I.stateTransport IJ.stateTransport J := by
  have middle := dW.gapSize_triangle
    (evaluation ⋙ St.state ⋙ J.targetEdit ⋙ IJ.stateTransport)
    (evaluation ⋙ St.state ⋙ I.stateTransport ⋙ J.proxyEdit)
    (evaluation ⋙ Sp.state ⋙ J.proxyEdit)
  have stretch := dW.gapSize_comp_le J.proxyEdit lipschitz
    (evaluation ⋙ St.state ⋙ I.stateTransport) (evaluation ⋙ Sp.state)
  calc IJ.stateResidual dW evaluation
      ≤ defectResidual dW evaluation St.state I.stateTransport IJ.stateTransport J +
          dW.gapSize (evaluation ⋙ St.state ⋙ I.stateTransport ⋙ J.proxyEdit)
            (evaluation ⋙ Sp.state ⋙ J.proxyEdit) := middle
    _ ≤ defectResidual dW evaluation St.state I.stateTransport IJ.stateTransport J +
          L * I.stateResidual dW evaluation := add_le_add le_rfl stretch
    _ = _ := add_comm _ _

/-! ### Running the proxy on its own states (footnote 43) -/

/-- **The proxy-only defect residual** (footnote 43). "If we can only run the proxy on its
own states, we use `𝕎_p` in place of `𝘐𝒲 ∘ 𝕎_t`." The second route of the defect then
starts from the proxy's own state `𝕎_p(𝕏(i))` instead of the aligned target state:
`sup_i d(𝘐𝒲^𝑱(𝘑_t(𝕎_t(𝕏 i))), 𝘑_p(𝕎_p(𝕏 i)))`. -/
def proxyOnlyDefectResidual {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input Wp Yp} {J : InterventionalPairing Wt Wp}
    (IJ : IntervenedInterpretation St Sp J) (dW : LawvereMetric Wp)
    (evaluation : Index ⥤ Input) : ℝ≥0∞ :=
  dW.gapSize (evaluation ⋙ St.state ⋙ J.targetEdit ⋙ IJ.stateTransport)
    (evaluation ⋙ Sp.state ⋙ J.proxyEdit)

/-- The proxy-only defect residual is the state residual `‖φ𝕎^𝑱 ∘ 𝕏‖` of the intervened
interpretation. So the bound of `stateResidual_intervened_le` controls it. -/
theorem proxyOnlyDefectResidual_eq_stateResidual {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input Wp Yp} {J : InterventionalPairing Wt Wp}
    (IJ : IntervenedInterpretation St Sp J) (dW : LawvereMetric Wp)
    (evaluation : Index ⥤ Input) :
    proxyOnlyDefectResidual IJ dW evaluation = IJ.stateResidual dW evaluation := rfl

/-- **Footnote 43, our precise reading: "That requires a small residual for the state
alignment."** The proxy-only residual and the defect residual `r_δ` differ by at most
`Lip(𝘑_p)` times a state residual, one in each direction:

* proxy-only `≤ Lip(𝘑_p) · ‖φ𝕎 ∘ 𝕏‖ + r_δ`;
* `r_δ ≤` proxy-only `+ Lip(𝘑_p) · sup_i d(𝕎_p(𝕏 i), 𝘐𝒲(𝕎_t(𝕏 i)))`.

The second state residual measures the state alignment in the reverse direction. For a
symmetric metric the two state residuals agree. So when the state alignment has a small
residual, the proxy-only residual is a faithful stand-in for `r_δ`. -/
theorem proxyOnlyDefectResidual_close {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input Wp Yp} (I : StatefulInterpretation St Sp)
    {J : InterventionalPairing Wt Wp} (IJ : IntervenedInterpretation St Sp J)
    (dW : LawvereMetric Wp) {L : ℝ≥0∞}
    (lipschitz : LawvereMetric.IsLipschitz dW dW L J.proxyEdit.obj)
    (evaluation : Index ⥤ Input) :
    proxyOnlyDefectResidual IJ dW evaluation ≤
        L * I.stateResidual dW evaluation +
          defectResidual dW evaluation St.state I.stateTransport IJ.stateTransport J ∧
      defectResidual dW evaluation St.state I.stateTransport IJ.stateTransport J ≤
        proxyOnlyDefectResidual IJ dW evaluation +
          L * dW.gapSize (evaluation ⋙ Sp.state) (evaluation ⋙ St.state ⋙ I.stateTransport) := by
  refine ⟨stateResidual_intervened_le I IJ dW lipschitz evaluation, ?_⟩
  have throughProxyStates := dW.gapSize_triangle
    (evaluation ⋙ St.state ⋙ J.targetEdit ⋙ IJ.stateTransport)
    (evaluation ⋙ Sp.state ⋙ J.proxyEdit)
    (evaluation ⋙ St.state ⋙ I.stateTransport ⋙ J.proxyEdit)
  have stretch := dW.gapSize_comp_le J.proxyEdit lipschitz
    (evaluation ⋙ Sp.state) (evaluation ⋙ St.state ⋙ I.stateTransport)
  exact throughProxyStates.trans (add_le_add le_rfl stretch)

/-- A sanity check that the Lipschitz hypothesis above can hold for a genuine metric: the
identity edit is `1`-Lipschitz for every Lawvere metric. -/
theorem isLipschitz_id_edit {W : Type*} [Category W] (dW : LawvereMetric W) :
    LawvereMetric.IsLipschitz dW dW 1 (𝟭 W).obj := fun a b => by simp

/-! ### Interventional studies (Equations 6.22 to 6.25) -/

/-- **An interventional study arm** `𝔸 = (𝕀, 𝑱, …)` of an interpretation `𝕀` (Equation 6.22).
It carries the pairing `𝑱`, the intervened interpretation `𝕀^𝑱` and the defect `δ`. -/
structure StudyArm {St : StatefulMechanism Input Wt Yt} {Sp : StatefulMechanism Input Wp Yp}
    (I : StatefulInterpretation St Sp) where
  /-- The interventional pairing `𝑱 = (𝕁_t, 𝕁_p)`. -/
  pairing : InterventionalPairing Wt Wp
  /-- The intervened interpretation `𝕀^𝑱`. -/
  intervened : IntervenedInterpretation St Sp pairing
  /-- The defect `δ∙ : 𝕀^𝑱 ∘ 𝕁_t ⇒ 𝕁_p ∘ 𝕀`. -/
  defect : Defect I.stateTransport intervened.stateTransport pairing

namespace StudyArm

variable {St : StatefulMechanism Input Wt Yt} {Sp : StatefulMechanism Input Wp Yp}
  {I : StatefulInterpretation St Sp}

/-- The defect residual `r_δ` of a study arm (Equation 6.19). -/
def residual (A : StudyArm I) (dW : LawvereMetric Wp) (evaluation : Index ⥤ Input) : ℝ≥0∞ :=
  defectResidual dW evaluation St.state I.stateTransport A.intervened.stateTransport A.pairing

/-- **Composing study arms** (Equation 6.24). First apply arm `α`, then an arm `β` of the
interpretation `𝕀^α`. The composite edits are `𝕁^β ∘ 𝕁^α` in each world. The composite defect
`δ^{β∘α} : 𝕀^{βα} ∘ 𝕁_t^β ∘ 𝕁_t^α ⇒ 𝕁_p^β ∘ 𝕁_p^α ∘ 𝕀` pastes the two defects. -/
def compose (α : StudyArm I) (β : StudyArm α.intervened) : StudyArm I where
  pairing :=
    { targetEdit := α.pairing.targetEdit ⋙ β.pairing.targetEdit
      proxyEdit := α.pairing.proxyEdit ⋙ β.pairing.proxyEdit }
  intervened := β.intervened
  defect := whiskerLeft α.pairing.targetEdit β.defect ≫ whiskerRight α.defect β.pairing.proxyEdit

/-- **A bound for composite arms** (not in the paper). The composite defect residual is at
most the defect of `β`, measured on the states that the target reaches after edit `α`, plus
the defect of `α` stretched by the Lipschitz constant of the proxy edit `𝘑_p^β`:
`r_δ^{β∘α} ≤ r_δ^β(after α) + Lip(𝘑_p^β) · r_δ^α`.
So a study whose single arms have small defects also controls its composite arms. -/
theorem residual_compose_le (α : StudyArm I) (β : StudyArm α.intervened)
    (dW : LawvereMetric Wp) {L : ℝ≥0∞}
    (lipschitz : LawvereMetric.IsLipschitz dW dW L β.pairing.proxyEdit.obj)
    (evaluation : Index ⥤ Input) :
    (α.compose β).residual dW evaluation ≤
      defectResidual dW evaluation (St.state ⋙ α.pairing.targetEdit)
          α.intervened.stateTransport β.intervened.stateTransport β.pairing +
        L * α.residual dW evaluation := by
  have middle := dW.gapSize_triangle
    (evaluation ⋙ St.state ⋙ (α.pairing.targetEdit ⋙ β.pairing.targetEdit) ⋙
      β.intervened.stateTransport)
    (evaluation ⋙ (St.state ⋙ α.pairing.targetEdit) ⋙ α.intervened.stateTransport ⋙
      β.pairing.proxyEdit)
    (evaluation ⋙ St.state ⋙ I.stateTransport ⋙ (α.pairing.proxyEdit ⋙ β.pairing.proxyEdit))
  have stretch := dW.gapSize_comp_le β.pairing.proxyEdit lipschitz
    (evaluation ⋙ St.state ⋙ α.pairing.targetEdit ⋙ α.intervened.stateTransport)
    (evaluation ⋙ St.state ⋙ I.stateTransport ⋙ α.pairing.proxyEdit)
  exact middle.trans (add_le_add le_rfl stretch)

end StudyArm

/-- **`ε`-interventional faithfulness** (Equation 6.25). An interventional study is a family
of arms `𝕊 = {𝔸_α, 𝔸_β, …}` (Equation 6.23), indexed here by a type `Arm`. Its residuals are
`𝑹_𝕊`. The interpretation is `ε`-interventionally faithful under `𝕊` when a chosen statistic
`T` of the residuals (such as the mean or the max) is at most `ε`. -/
def IsInterventionallyFaithful {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input Wp Yp} {I : StatefulInterpretation St Sp} {Arm : Type*}
    (study : Arm → StudyArm I) (dW : LawvereMetric Wp) (evaluation : Index ⥤ Input)
    (statistic : (Arm → ℝ≥0∞) → ℝ≥0∞) (ε : ℝ≥0∞) : Prop :=
  statistic (fun a => (study a).residual dW evaluation) ≤ ε

/-- The max statistic `T(𝑹) = sup_{r ∈ 𝑹} r`. -/
def maxStatistic {Arm : Type*} (residuals : Arm → ℝ≥0∞) : ℝ≥0∞ := ⨆ a, residuals a

/-- Under the max statistic, `ε`-interventional faithfulness means every arm has defect
residual at most `ε`. -/
theorem isInterventionallyFaithful_max_iff {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input Wp Yp} {I : StatefulInterpretation St Sp} {Arm : Type*}
    (study : Arm → StudyArm I) (dW : LawvereMetric Wp) (evaluation : Index ⥤ Input)
    (ε : ℝ≥0∞) :
    IsInterventionallyFaithful study dW evaluation maxStatistic ε ↔
      ∀ a, (study a).residual dW evaluation ≤ ε :=
  iSup_le_iff

/-! ### Statistics of residuals -/

/-- The mean statistic `T(𝑹) = (1 / |𝑹|) ∑_{r ∈ 𝑹} r` over a finite family of residuals
(Equation 6.25). The mean of an empty family is `0`. -/
def meanStatistic {Arm : Type*} [Fintype Arm] (residuals : Arm → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ a, residuals a) / Fintype.card Arm

/-- A statistic is **monotone and subadditive** when raising residuals never lowers it, and
the statistic of a sum is at most the sum of the statistics. Both statistics the paper names
after Equation 6.25, the max and the mean, have these two properties. They are all that the
counterfactual bound after Equation 6.36 needs. -/
structure IsMonotoneSubadditive {Arm : Type*} (statistic : (Arm → ℝ≥0∞) → ℝ≥0∞) : Prop where
  /-- Raising every residual cannot lower the statistic. -/
  mono : ∀ ⦃f g : Arm → ℝ≥0∞⦄, f ≤ g → statistic f ≤ statistic g
  /-- The statistic of a sum is at most the sum of the statistics. -/
  add_le : ∀ f g : Arm → ℝ≥0∞, statistic (f + g) ≤ statistic f + statistic g

/-- The max statistic is monotone and subadditive. -/
theorem maxStatistic_isMonotoneSubadditive {Arm : Type*} :
    IsMonotoneSubadditive (maxStatistic (Arm := Arm)) where
  mono _ _ hfg := iSup_mono hfg
  add_le f g := iSup_le fun a => add_le_add (le_iSup f a) (le_iSup g a)

/-- The mean statistic is monotone and subadditive. -/
theorem meanStatistic_isMonotoneSubadditive {Arm : Type*} [Fintype Arm] :
    IsMonotoneSubadditive (meanStatistic (Arm := Arm)) where
  mono _ _ hfg := ENNReal.div_le_div_right (Finset.sum_le_sum fun a _ => hfg a) _
  add_le f g := by
    simp only [meanStatistic, Pi.add_apply, Finset.sum_add_distrib, ENNReal.add_div, le_rfl]

/-- The mean of a family that ignores its first coordinate is the mean over the second
coordinate alone, provided the first coordinate ranges over a nonempty type. -/
theorem meanStatistic_snd {Arm Case : Type*} [Fintype Arm] [Nonempty Arm] [Fintype Case]
    (residuals : Case → ℝ≥0∞) :
    meanStatistic (fun p : Arm × Case => residuals p.2) = meanStatistic residuals := by
  have armCount : (Fintype.card Arm : ℝ≥0∞) ≠ 0 := by simp
  have sumOverPairs : ∑ p : Arm × Case, residuals p.2 = Fintype.card Arm * ∑ c, residuals c := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [meanStatistic, meanStatistic, sumOverPairs, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_div_mul_left _ _ armCount (ENNReal.natCast_ne_top _)]

/-- If, for every arm, the mean over cases is at most `ε`, then the mean over all pairs
(arm, case) is at most `ε`. -/
theorem meanStatistic_prod_le {Arm Case : Type*} [Fintype Arm] [Fintype Case]
    (residuals : Arm → Case → ℝ≥0∞) {ε : ℝ≥0∞} (h : ∀ a, meanStatistic (residuals a) ≤ ε) :
    meanStatistic (fun p : Arm × Case => residuals p.1 p.2) ≤ ε := by
  have perArm : ∀ a, ∑ c, residuals a c ≤ ε * Fintype.card Case := fun a => by
    rcases eq_or_ne (Fintype.card Case) 0 with empty | nonempty
    · have : IsEmpty Case := Fintype.card_eq_zero_iff.mp empty
      simp
    · exact (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast nonempty))
        (Or.inl (ENNReal.natCast_ne_top _))).mp (h a)
  have total : ∑ p : Arm × Case, residuals p.1 p.2 ≤ ε * Fintype.card (Arm × Case) :=
    calc ∑ p : Arm × Case, residuals p.1 p.2
        = ∑ a, ∑ c, residuals a c := Fintype.sum_prod_type _
      _ ≤ ∑ _a : Arm, ε * Fintype.card Case := Finset.sum_le_sum fun a _ => perArm a
      _ = ε * Fintype.card (Arm × Case) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
        ring
  exact ENNReal.div_le_of_le_mul total

/-- A sanity check that the mean is not the max: the mean of `0` and `2` is `1`. -/
theorem meanStatistic_zero_two : meanStatistic ![(0 : ℝ≥0∞), 2] = 1 := by
  have sum : ∑ i, ![(0 : ℝ≥0∞), 2] i = 2 := by simp [Fin.sum_univ_two]
  rw [meanStatistic, sum, Fintype.card_fin]
  exact ENNReal.div_self (by norm_num) (by norm_num)

end Wanderings
