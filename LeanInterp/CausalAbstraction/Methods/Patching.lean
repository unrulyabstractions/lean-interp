import LeanInterp.CausalAbstraction.Interchange

/-!
# Patching activations with interchange interventions (Geiger et al., Section 3.4)

An **activation patch** runs a network on a base input while some hidden variables take the
values they had on a source input. In the language of causal abstraction this is exactly an
interchange intervention combined with the base input (`activationPatch`).

**Causal mediation analysis** (Section 3.4.1, Definition 52) measures how the effect of changing
the input from `x` to `x'` on an output is carried by a mediator `Z`.
* The **total effect** compares the outputs on `x'` and on `x`.
* The **direct effect** runs `x'` while the mediator keeps its value from `x`.
* The **indirect effect** runs `x` while the mediator takes its value from `x'`.

Remark 53 says that the mediator `Z` completely mediates the effect exactly when the high-level
model is the chain `X → Z → Y`, with no direct edge from `X` to `Y`. We formalize one direction,
with "no direct edge" replaced by a behavioral condition: once `Z` is fixed, changing the input
does not change the output (`NoDirectEffect`). Under this condition the indirect effect equals the
total effect and the direct effect is zero (`indirectEffect_eq_totalEffect`,
`directEffect_eq_zero`). The condition is close to the conclusion, so these results are short. We
do not formalize the structural condition on the graph or the converse direction; the converse
can fail when direct and indirect effects cancel.

**Path patching** (Section 3.4.2) is a recursive interchange intervention: receivers take the value
they would have when senders take their source values and frozen variables keep their base
values (`pathPatch`).

## Main declarations

* `activationPatch`, `activationPatch_eq`: activation patching is interchange intervention.
* `totalEffect`, `directEffect`, `indirectEffect`: Definition 52.
* `NoDirectEffect`, `indirectEffect_eq_totalEffect`, `directEffect_eq_zero`: Remark 53.
* `pathPatch`: Section 3.4.2.
-/

namespace CausalAbstraction

universe u v w

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)]

/-- The targets function for a single target set `S`: every variable of `S` belongs to the only
source. -/
noncomputable def singleTarget (S : Set V) : V → Option (Fin 1) :=
  open Classical in fun X ↦ if X ∈ S then some 0 else none

open Classical in
/-- The values that the variables in `hidden` take on the input `source`. -/
noncomputable def sourceValues (M : CausalModel Val) (source : PartialSetting Val)
    (hidden : Set V) : PartialSetting Val :=
  fun X ↦ if X ∈ hidden then some ((M.intervene (hard source)).solve X) else none

/-- **Activation patching** (Section 3.4): run the base input `base`, but give each variable in
`hidden` the value it takes on the input `source`. -/
noncomputable def activationPatch (M : CausalModel Val) (base source : PartialSetting Val)
    (hidden : Set V) : PartialSetting Val :=
  base * sourceValues M source hidden

/-- **Activation patching is interchange intervention**: the patch is the base input followed by
the interchange intervention with one source and the hidden variables as targets. -/
theorem activationPatch_eq (M : CausalModel Val) (base source : PartialSetting Val)
    (hidden : Set V) :
    activationPatch M base source hidden =
      base * interchangeIntervention M (fun _ ↦ source) (singleTarget hidden) := by
  classical
  unfold activationPatch
  congr 1
  funext X
  by_cases h : X ∈ hidden
  · simp [sourceValues, interchangeIntervention, singleTarget, h]
  · simp [sourceValues, interchangeIntervention, singleTarget, h]

/-! ## Causal mediation (Definition 52) -/

section Mediation

variable {G : Type w} [AddCommGroup G] (M : CausalModel Val) (readout : TotalSetting Val → G)

/-- **Total effect** (Definition 52): how much the output readout changes when the input changes
from `x` to `x'`. The readout plays the role of `Proj_Y`, with values in an additive group so that
differences make sense. -/
noncomputable def totalEffect (x x' : PartialSetting Val) : G :=
  readout (M.intervene (hard x')).solve - readout (M.intervene (hard x)).solve

/-- **Direct effect** (Definition 52): run the new input `x'`, but keep the mediator `Z` at the
value it has on the old input `x`. -/
noncomputable def directEffect (x x' : PartialSetting Val) (Z : Set V) : G :=
  readout (M.intervene
      (hard (x' * interchangeIntervention M (fun _ ↦ x) (singleTarget Z)))).solve -
    readout (M.intervene (hard x)).solve

/-- **Indirect effect** (Definition 52): run the old input `x`, but give the mediator `Z` the value
it has on the new input `x'`. -/
noncomputable def indirectEffect (x x' : PartialSetting Val) (Z : Set V) : G :=
  readout (M.intervene
      (hard (x * interchangeIntervention M (fun _ ↦ x') (singleTarget Z)))).solve -
    readout (M.intervene (hard x)).solve

/-- **No direct effect** of the inputs on the output around the mediator `Z` (the chain
`X → Z → Y` of Remark 53): for any two inputs in `inputs`, once `Z` is fixed to the value it takes
on some input in `inputs`, the output readout no longer depends on which input is given. -/
def NoDirectEffect (inputs : Set (PartialSetting Val)) (Z : Set V) : Prop :=
  ∀ x₁ ∈ inputs, ∀ x₂ ∈ inputs, ∀ s ∈ inputs,
    readout (M.intervene
        (hard (x₁ * interchangeIntervention M (fun _ ↦ s) (singleTarget Z)))).solve =
      readout (M.intervene
        (hard (x₂ * interchangeIntervention M (fun _ ↦ s) (singleTarget Z)))).solve

variable {M readout}

/-- Patching the mediator with its own value on the same input changes nothing. -/
theorem solve_patch_self (hM : M.IsRecursive) (x : PartialSetting Val) (Z : Set V) :
    (M.intervene (hard (x * interchangeIntervention M (fun _ ↦ x) (singleTarget Z)))).solve =
      (M.intervene (hard x)).solve :=
  solve_interchange_self _ ((hM.hard x).existsUnique_solution)
    ((hM.hard _).existsUnique_solution)

/-- **Remark 53.** If the mediator `Z` leaves no direct path from the inputs to the output, then
the indirect effect through `Z` is the whole effect. -/
theorem indirectEffect_eq_totalEffect (hM : M.IsRecursive) {inputs : Set (PartialSetting Val)}
    {Z : Set V} (h : NoDirectEffect M readout inputs Z) {x x' : PartialSetting Val}
    (hx : x ∈ inputs) (hx' : x' ∈ inputs) :
    indirectEffect M readout x x' Z = totalEffect M readout x x' := by
  unfold indirectEffect totalEffect
  rw [h x hx x' hx' x' hx', solve_patch_self hM]

/-- **Remark 53.** Under the same condition, the direct effect is zero. -/
theorem directEffect_eq_zero (hM : M.IsRecursive) {inputs : Set (PartialSetting Val)}
    {Z : Set V} (h : NoDirectEffect M readout inputs Z) {x x' : PartialSetting Val}
    (hx : x ∈ inputs) (hx' : x' ∈ inputs) :
    directEffect M readout x x' Z = 0 := by
  unfold directEffect
  rw [h x' hx' x hx x hx, solve_patch_self hM, sub_self]

/-- Total effect splits into direct and indirect effect when there is no direct effect. -/
theorem totalEffect_eq_direct_add_indirect (hM : M.IsRecursive)
    {inputs : Set (PartialSetting Val)} {Z : Set V} (h : NoDirectEffect M readout inputs Z)
    {x x' : PartialSetting Val} (hx : x ∈ inputs) (hx' : x' ∈ inputs) :
    totalEffect M readout x x' =
      directEffect M readout x x' Z + indirectEffect M readout x x' Z := by
  rw [directEffect_eq_zero hM h hx hx', indirectEffect_eq_totalEffect hM h hx hx', zero_add]

end Mediation

/-! ## Path patching (Section 3.4.2) -/

/-- **Path patching** (Section 3.4.2). Each receiver `R` takes the value it has when the senders
take their values on the source input `s` and the frozen variables other than `R` keep their
values on the base input `b`. This is a recursive interchange intervention: the receivers are the
targets, the base `b` is the source of every receiver, and the inner intervention of each receiver
is the interchange intervention `IntInv(M, ⟨s, b⟩, ⟨senders, frozen \ {R}⟩)`.

We index the receivers by `Fin k`. The base input is applied on top by the caller: the patched run
is `M_{b ◦ pathPatch …}`. -/
noncomputable def pathPatch (M : CausalModel Val) (b s : PartialSetting Val) (senders : Set V)
    (frozen : Set V) {k : ℕ} (receivers : Fin k → V) [DecidableEq V] : PartialSetting Val :=
  recursiveInterchange M (fun _ ↦ b)
    (fun X ↦ open Classical in
      if h : ∃ j, receivers j = X then some h.choose else none)
    (fun j ↦ interchangeIntervention M ![s, b]
      (fun X ↦ open Classical in
        if X ∈ senders then some 0 else if X ∈ frozen ∧ X ≠ receivers j then some 1 else none))

/-- Path patching is a recursive interchange intervention of depth one. -/
theorem pathPatch_isRecursiveInterchange (M : CausalModel Val) (b s : PartialSetting Val)
    (senders frozen : Set V) {k : ℕ} (receivers : Fin k → V) [DecidableEq V] :
    IsRecursiveInterchange M 1 (pathPatch M b s senders frozen receivers) :=
  .step _ _ _ fun _ ↦ .base _ _

end CausalAbstraction
