import LeanInterp.CompositionalRL.Pushout

/-!
# Gluing along subprocesses (Proposition 20)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Proposition 20, and the fact about full
subprocesses that the proof of Theorem 25 uses without stating.

If the overlap `L` is a subprocess of both pieces, the two pieces embed in the glued MDP. We
prove a sharper statement: the left inclusion is injective as soon as `m₂` is injective, and the
right inclusion is injective as soon as `m₁` is injective.

If `L` is a **full** subprocess of `M₁`, every action of `M₁` at a state of `L` is already an
action of `L`. Gluing `M₂` on adds no new action at the overlap states. So `M₂` is a full
subprocess of the glued MDP.

Main declarations:

* `CMDP.glueInl_isSubprocess`, `CMDP.glueInr_isSubprocess`, `CMDP.glue_isSubprocess`:
  **Proposition 20**.
* `CMDP.glueInr_isFull`: `M₂` is a full subprocess of `M₁ ∪_L M₂` when `L` is a full
  subprocess of `M₁` and a subprocess of `M₂`.
* `CMDP.glue_inl_state_eq_inr_iff`: the two pieces meet exactly along `L`.
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable {L M₁ M₂ : CMDP.{u}} {m₁ : L ⟶ M₁} {m₂ : L ⟶ M₂}

/-- The left inclusion is a subprocess when `m₂` is (the set-level fact behind Proposition 20). -/
theorem glueInl_isSubprocess (h₂ : IsSubprocess m₂) : IsSubprocess (glueInl m₁ m₂) :=
  ⟨SetPushout.inl_injective h₂.1, SetPushout.inl_injective h₂.2⟩

/-- The right inclusion is a subprocess when `m₁` is. -/
theorem glueInr_isSubprocess (h₁ : IsSubprocess m₁) : IsSubprocess (glueInr m₁ m₂) :=
  ⟨SetPushout.inr_injective h₁.1, SetPushout.inr_injective h₁.2⟩

/-- **Proposition 20.** If `L` is a subprocess of `M₁` and of `M₂`, then `M₁` and `M₂` are
subprocesses of `M₁ ∪_L M₂`. -/
theorem glue_isSubprocess (h₁ : IsSubprocess m₁) (h₂ : IsSubprocess m₂) :
    IsSubprocess (glueInl m₁ m₂) ∧ IsSubprocess (glueInr m₁ m₂) :=
  ⟨glueInl_isSubprocess h₂, glueInr_isSubprocess h₁⟩

/-- A state of `M₁` and a state of `M₂` become equal in the glued MDP exactly when they are the
images of one state of `L`. -/
theorem glue_inl_state_eq_inr_iff (h₂ : IsSubprocess m₂) (s : M₁.S) (t : M₂.S) :
    (glueInl m₁ m₂).onState s = (glueInr m₁ m₂).onState t ↔
      ∃ l, s = m₁.onState l ∧ t = m₂.onState l :=
  SetPushout.inl_eq_inr_iff h₂.1 s t

/-- **Gluing on a continuation adds no action to a full subprocess.** If `L` is a full
subprocess of `M₁` and a subprocess of `M₂`, then `M₂` is a full subprocess of `M₁ ∪_L M₂`.
Every action of the glued MDP that starts in `M₂` already comes from `M₂`, because an action of
`M₁` that starts in `L` is an action of `L`, hence is identified with an action of `M₂`. -/
theorem glueInr_isFull (h₁ : IsFull m₁) (h₂ : IsSubprocess m₂) : IsFull (glueInr m₁ m₂) := by
  refine ⟨glueInr_isSubprocess h₁.1, Set.Subset.antisymm (range_onAction_subset _) ?_⟩
  intro x hx
  induction x using SetPushout.ind with
  | hl a =>
    obtain ⟨t, ht⟩ := hx
    have hs : SetPushout.inl m₁.onState m₂.onState (M₁.state a)
        = SetPushout.inr m₁.onState m₂.onState t := ht.symm
    obtain ⟨l, hl, -⟩ := (SetPushout.inl_eq_inr_iff h₂.1 _ _).1 hs
    obtain ⟨a₃, rfl⟩ := h₁.mem_range ⟨l, hl.symm⟩
    exact ⟨m₂.onAction a₃, (SetPushout.glue m₁.onAction m₂.onAction a₃).symm⟩
  | hr a => exact ⟨a, rfl⟩

end CMDP

end LeanInterp.CompositionalRL
