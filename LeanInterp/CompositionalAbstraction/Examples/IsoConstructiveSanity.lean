import LeanInterp.CompositionalAbstraction.Causal.IsoConstructive
import LeanInterp.CompositionalAbstraction.Examples.InductionSanity

/-!
# An iso-constructive abstraction with a non-trivial bijection (sanity check for Proposition 45)

Proposition 45 (`IsoConstructive.toStrong`) and Corollary 26 as a strong causal abstraction
(`VariableAlignment.toStrong`) have hypotheses: a split bijection `ρ` that respects the model, and
a constructive abstraction of the induced model. This file shows that the hypotheses can hold
with a bijection that is not the identity.

The low-level model is `copyModel` of `InductionSanity.lean`: a Boolean input `false` and an
output `true` that copies it. The bijection `flip` negates the output and keeps the input. The
induced model `ρ(L)` then outputs the negation of its input. The high-level model is `ρ(L)`
itself, abstracted by the identity alignment.

## Main declarations

* `flip`, `flipSplit`, `flip_respects`: the bijection, its splitting, and Definition 42.
* `flip_ne_refl`: the bijection is not the identity.
* `isoExample`: an iso-constructive abstraction (Definition 44).
* `isoExample_strong`: Proposition 45 applies.
* `copy_strong`: Corollary 26 as a strong causal abstraction applies to `copyModel`.
-/

namespace CompositionalAbstraction.Causal.Examples.IsoConstructiveSanity

open CausalAbstraction OpenModel InductionSanity

/-- Negate the output `true` and keep the input `false`. -/
def flipFun (v : TotalSetting Val) : TotalSetting Val := fun X ↦ if X then !v X else v X

/-- Negating twice changes nothing. -/
theorem flipFun_flipFun (v : TotalSetting Val) : flipFun (flipFun v) = v := by
  funext X
  cases X <;> simp [flipFun]

/-- The bijection `ρ`: negate the output, keep the input. It is its own inverse. -/
def flip : TotalSetting Val ≃ TotalSetting Val where
  toFun := flipFun
  invFun := flipFun
  left_inv := flipFun_flipFun
  right_inv := flipFun_flipFun

/-- Negate a setting of the non-inputs. -/
def negOut (o : Setting Val ({false} : Set Bool)ᶜ) : Setting Val ({false} : Set Bool)ᶜ :=
  fun X ↦ !o X

/-- `flip` splits along the inputs (Equation (41)): it is the identity on the input and negation
on the output. -/
def flipSplit : SplitIso ({false} : Set Bool) ({false} : Set Bool) flip where
  rhoIn := Equiv.refl _
  rhoOut := ⟨negOut, negOut, fun o ↦ by funext X; simp [negOut], fun o ↦ by funext X; simp [negOut]⟩
  split_in v := by
    funext ⟨X, hX⟩
    rw [Set.mem_singleton_iff] at hX
    subst hX
    rfl
  split_out v := by
    funext ⟨X, hX⟩
    have hX' : X = true := by simpa using hX
    subst hX'
    rfl

/-- The bijection is not the identity: it changes the output. -/
theorem flip_ne_refl : flip ≠ Equiv.refl _ := by
  intro h
  have := congrFun (congrArg (fun e : TotalSetting Val ≃ TotalSetting Val ↦ e fun _ ↦ false) h)
    true
  simp [flip, flipFun] at this

/-- **`flip` respects `copyModel`** (Definition 42): the induced model reads only its input, so it
is recursive with the input before the output. -/
theorem flip_respects : copyModel.Respects flip flipSplit := by
  refine ⟨rfl, before, before_wf, fun X v w h ↦ ?_⟩
  cases X
  · simp [inducedModel]
  · have hv := h false ⟨rfl, rfl⟩
    simp [inducedModel, inducedChannel, parallel, copyModel, copyMechanisms, flip, flipFun, hv]

/-- Every non-input of `copyModel` is an output: the only non-input is `true`. -/
theorem copy_nonInputs_sub_outputs : copyModel.inputsᶜ ⊆ copyModel.outputs := by
  intro X hX
  cases X
  · exact absurd (Set.mem_singleton false) hX
  · exact Set.mem_singleton true

/-- The induced model `ρ(copyModel)`, which outputs the negation of its input. -/
noncomputable abbrev flipped : OpenModel Val := copyModel.induce flip_respects

/-- **Definition 44 holds non-trivially.** The identity alignment of `ρ(copyModel)` is a
constructive abstraction, so `(copyModel, flip, identity)` is an iso-constructive abstraction. -/
noncomputable def isoExample : IsoConstructive copyModel flipped flip flipSplit where
  respects := flip_respects
  nonInputs_sub_outputs := copy_nonInputs_sub_outputs
  alignment := VariableAlignment.refl _
  constructive := VariableAlignment.refl_isConstructive _ subset_rfl

/-- **Proposition 45 applies** to the example: a strong causal abstraction from `copyModel`, under
distributed Do-interventions, to `ρ(copyModel)`. -/
noncomputable def isoExample_strong :
    StrongCausalAbstraction copyModel isoExample.distributedAct flipped :=
  isoExample.toStrong

/-- **Corollary 26 as a strong causal abstraction applies** to `copyModel` with the identity
alignment. -/
noncomputable def copy_strong :
    StrongCausalAbstraction copyModel (VariableAlignment.refl copyModel).cellDoAct copyModel :=
  VariableAlignment.toStrong
    (VariableAlignment.refl_isConstructive _ copy_nonInputs_sub_outputs)

end CompositionalAbstraction.Causal.Examples.IsoConstructiveSanity
