import LeanInterp.CompositionalAbstraction.Causal.Distributed

/-!
# Model induction applies to models with a real input (sanity check for Definition 42)

Proposition 43 assumes that `ρ` respects the model (`OpenModel.Respects`). An earlier reading of
that hypothesis could only hold when every input had a single value, which made Proposition 43
vacuous. This file guards against that kind of vacuity: it gives a model with a Boolean input
that takes both values, shows that the identity respects it, and computes that the induced model
copies its input to its output.

The model has two Boolean variables. `false` is the input. `true` is the output, and its
mechanism copies the input.

## Main declarations

* `copyModel`: the two-variable model.
* `copyModel_respects`: the identity respects `copyModel` (Definition 42).
* `induced_copies_input`: the induced model sends input `b` to output `b`, for both values of `b`.
-/

namespace CompositionalAbstraction.Causal.Examples.InductionSanity

open CausalAbstraction OpenModel

/-- Two variables, `false` (the input) and `true` (the output), each with Boolean values. -/
abbrev Val : Bool → Type := fun _ ↦ Bool

/-- The order in which the model is computed: the input `false` comes before the output `true`. -/
def before (Y X : Bool) : Prop := Y = false ∧ X = true

/-- The order `before` is well-founded: `false` has no predecessor, and `true` has only `false`. -/
theorem before_wf : WellFounded before := by
  have hfalse : Acc before false := ⟨_, fun _ h ↦ absurd h.2 (by simp)⟩
  refine ⟨fun X ↦ ⟨_, fun Y h ↦ ?_⟩⟩
  rw [h.1]
  exact hfalse

/-- The mechanisms: the output `true` copies the input `false`; the input's mechanism is the
constant `false`, which no run reads. -/
def copyMechanisms : CausalModel Val := ⟨fun X v ↦ if X then v false else false⟩

/-- The model with input `false` and output `true`, whose output copies its input. -/
def copyModel : OpenModel Val where
  model := copyMechanisms
  inputs := {false}
  outputs := {true}
  recursive := ⟨before, before_wf, fun X v w h ↦ by
    cases X
    · rfl
    · exact h false ⟨rfl, rfl⟩⟩

/-- The identity splits along the input sets `{false}` and `{false}` (Equation (41)). -/
def idSplit : SplitIso ({false} : Set Bool) ({false} : Set Bool)
    (Equiv.refl (TotalSetting Val)) where
  rhoIn := Equiv.refl _
  rhoOut := Equiv.refl _
  split_in _ := rfl
  split_out _ := rfl

/-- **The hypothesis of Proposition 43 holds for a model with a Boolean input.** The identity
respects `copyModel` (Definition 42): the induced model is recursive, with the input before the
output. -/
theorem copyModel_respects : copyModel.Respects (Equiv.refl _) idSplit := by
  refine ⟨rfl, before, before_wf, fun X v w h ↦ ?_⟩
  cases X
  · simp [inducedModel]
  · have hv := h false ⟨rfl, rfl⟩
    simp [inducedModel, inducedChannel, parallel, copyModel, copyMechanisms, hv]

/-- The induced model copies its input: with the input set to `b`, the output is `b`. Both values
of `b` occur, so the input of the induced model is not trivial. -/
theorem induced_copies_input (b : Bool) :
    (copyModel.induce copyModel_respects).run (fix {false} fun _ ↦ b) true = b := by
  set N := copyModel.induce copyModel_respects
  have hin : N.run (fix {false} fun _ ↦ b) false = b :=
    N.run_eq_of_fix (fix_of_mem _ (Set.mem_singleton false))
  have hnone : (fix ({false} : Set Bool) (fun _ ↦ b) : PartialSetting Val) true = none :=
    fix_of_not_mem _ (by simp)
  rw [N.run_eq_mech hnone]
  change (copyModel.inducedModel (Equiv.refl _) {false}).mech true _ = b
  rw [inducedModel_mech_of_not_mem _ _ (by simp)]
  simpa [inducedChannel, parallel, copyModel, copyMechanisms] using hin

/-- Proposition 43 applies to `copyModel` with the identity, at every input. -/
theorem prop43_applies (i : Setting Val ({false} : Set Bool)) :
    idSplit.rhoOut (copyModel.ioChannel {false} {false}ᶜ i) =
      (copyModel.induce copyModel_respects).ioChannel {false} {false}ᶜ (idSplit.rhoIn i) :=
  copyModel.induce_ioChannel copyModel_respects i

end CompositionalAbstraction.Causal.Examples.InductionSanity
