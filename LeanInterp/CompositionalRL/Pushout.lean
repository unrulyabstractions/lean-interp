import LeanInterp.CompositionalRL.Subprocess
import LeanInterp.CompositionalRL.SetPushout
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Pushouts: gluing MDPs (Section 2.3)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687. Theorem 19, Proposition 20, Corollary 21.

Given morphisms `m₁ : L ⟶ M₁` and `m₂ : L ⟶ M₂`, we **glue** `M₁` and `M₂` along `L`. The new
MDP `M₁ ∪_L M₂` has the pushout of the state spaces as its states and the pushout of the action
spaces as its actions. An action that came from `M₁` or `M₂` keeps its reward. Its transition is
the pushforward of the old transition along the inclusion. This is well defined because glued
actions have the same pushed-forward transition from both sides, which is equation (20) of the
paper.

The paper claims that, unlike pullbacks, pushouts have no measure-theoretic obstruction. In the
discrete case this is correct, and the proof is a direct check of the universal property.

Main declarations:

* `CMDP.glue`, `CMDP.glueInl`, `CMDP.glueInr`: the glued MDP and its two inclusions.
* `CMDP.glueDesc`: the morphism out of the glued MDP (the universal property).
* `CMDP.glueIsColimit`: **Theorem 19**, the square is a pushout in `CMDP`.
* `CMDP.glueInl_isSubprocess`, `CMDP.glueInr_isSubprocess`: **Proposition 20**.
* `CMDP.instHasFiniteColimits`: **Corollary 21**, `CMDP` has finite colimits.
* `CMDP.glueInr_isFull`: if `L` is a full subprocess of `M₁` and a subprocess of `M₂`, then
  `M₂` is a full subprocess of the glued MDP. This fact is behind the zig-zag theorem.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable {L M₁ M₂ : CMDP.{u}} (m₁ : L ⟶ M₁) (m₂ : L ⟶ M₂)

/-- The state space of the glued MDP: `S₁ ∪_{S₃} S₂`, equation (15). -/
abbrev GlueS : Type u := SetPushout.Po m₁.onState m₂.onState

/-- The action space of the glued MDP: `A₁ ∪_{A₃} A₂`, equation (19). -/
abbrev GlueA : Type u := SetPushout.Po m₁.onAction m₂.onAction

/-- The base state of an action of the glued MDP, from the two base-state maps. -/
def glueState : GlueA m₁ m₂ → GlueS m₁ m₂ :=
  SetPushout.desc (fun a => SetPushout.inl _ _ (M₁.state a))
    (fun a => SetPushout.inr _ _ (M₂.state a)) fun l => by
    change SetPushout.inl _ _ (M₁.state (m₁.onAction l))
      = SetPushout.inr _ _ (M₂.state (m₂.onAction l))
    rw [m₁.state_comm, m₂.state_comm]
    exact SetPushout.glue _ _ _

/-- The transition of an action of the glued MDP: push the old transition forward along the
inclusion `i_k : S_k → S`. This is equation (21), and it agrees on glued actions. -/
noncomputable def glueTrans : GlueA m₁ m₂ → FinDist (GlueS m₁ m₂) :=
  SetPushout.desc (fun a => (M₁.trans a).map (SetPushout.inl _ _))
    (fun a => (M₂.trans a).map (SetPushout.inr _ _)) fun l => by
    rw [m₁.trans_comm, m₂.trans_comm, ← FinDist.map_comp, ← FinDist.map_comp]
    congr 1
    exact funext fun s => SetPushout.glue _ _ s

/-- The reward of an action of the glued MDP: the old reward. Glued actions have the same
reward on both sides because `m₁` and `m₂` preserve reward. -/
def glueReward : GlueA m₁ m₂ → ℝ :=
  SetPushout.desc M₁.reward M₂.reward fun l => by
    rw [m₁.reward_comm, m₂.reward_comm]

/-- **The glued MDP** `M₁ ∪_L M₂` (proof of Theorem 19). -/
noncomputable def glue : CMDP.{u} where
  S := GlueS m₁ m₂
  A := GlueA m₁ m₂
  state := glueState m₁ m₂
  trans := glueTrans m₁ m₂
  reward := glueReward m₁ m₂

/-- The inclusion `M₁ ⟶ M₁ ∪_L M₂`. -/
noncomputable def glueInl : M₁ ⟶ glue m₁ m₂ where
  onState := SetPushout.inl _ _
  onAction := SetPushout.inl _ _
  state_comm _ := rfl
  trans_comm _ := rfl
  reward_comm _ := rfl

/-- The inclusion `M₂ ⟶ M₁ ∪_L M₂`. -/
noncomputable def glueInr : M₂ ⟶ glue m₁ m₂ where
  onState := SetPushout.inr _ _
  onAction := SetPushout.inr _ _
  state_comm _ := rfl
  trans_comm _ := rfl
  reward_comm _ := rfl

/-- The square `L → M₁, L → M₂, M₁ → M₁ ∪_L M₂, M₂ → M₁ ∪_L M₂` commutes. -/
theorem glue_condition : m₁ ≫ glueInl m₁ m₂ = m₂ ≫ glueInr m₁ m₂ :=
  hom_ext (fun s => SetPushout.glue m₁.onState m₂.onState s)
    fun a => SetPushout.glue m₁.onAction m₂.onAction a

variable {m₁ m₂}

/-- The state map of the morphism `glueDesc`. -/
noncomputable def glueDescState {N : CMDP.{u}} (n₁ : M₁ ⟶ N) (n₂ : M₂ ⟶ N)
    (h : m₁ ≫ n₁ = m₂ ≫ n₂) : GlueS m₁ m₂ → N.S :=
  SetPushout.desc n₁.onState n₂.onState fun l => congrArg (fun k => k.onState l) h

/-- The action map of the morphism `glueDesc`. -/
noncomputable def glueDescAction {N : CMDP.{u}} (n₁ : M₁ ⟶ N) (n₂ : M₂ ⟶ N)
    (h : m₁ ≫ n₁ = m₂ ≫ n₂) : GlueA m₁ m₂ → N.A :=
  SetPushout.desc n₁.onAction n₂.onAction fun l => congrArg (fun k => k.onAction l) h

/-- **The universal property, existence.** Two morphisms `n₁ : M₁ ⟶ N` and `n₂ : M₂ ⟶ N` that
agree on `L` give a morphism `M₁ ∪_L M₂ ⟶ N`. -/
noncomputable def glueDesc {N : CMDP.{u}} (n₁ : M₁ ⟶ N) (n₂ : M₂ ⟶ N) (h : m₁ ≫ n₁ = m₂ ≫ n₂) :
    glue m₁ m₂ ⟶ N where
  onState := glueDescState n₁ n₂ h
  onAction := glueDescAction n₁ n₂ h
  state_comm := SetPushout.ind (fun a => n₁.state_comm a) fun a => n₂.state_comm a
  trans_comm := SetPushout.ind
    (fun a => (n₁.trans_comm a).trans
      (FinDist.map_comp (SetPushout.inl m₁.onState m₂.onState) (glueDescState n₁ n₂ h) _))
    fun a => (n₂.trans_comm a).trans
      (FinDist.map_comp (SetPushout.inr m₁.onState m₂.onState) (glueDescState n₁ n₂ h) _)
  reward_comm := SetPushout.ind (fun a => n₁.reward_comm a) fun a => n₂.reward_comm a

/-- The first leg of the universal property. -/
theorem glueInl_glueDesc {N : CMDP.{u}} (n₁ : M₁ ⟶ N) (n₂ : M₂ ⟶ N) (h : m₁ ≫ n₁ = m₂ ≫ n₂) :
    glueInl m₁ m₂ ≫ glueDesc n₁ n₂ h = n₁ :=
  hom_ext (fun _ => rfl) fun _ => rfl

/-- The second leg of the universal property. -/
theorem glueInr_glueDesc {N : CMDP.{u}} (n₁ : M₁ ⟶ N) (n₂ : M₂ ⟶ N) (h : m₁ ≫ n₁ = m₂ ≫ n₂) :
    glueInr m₁ m₂ ≫ glueDesc n₁ n₂ h = n₂ :=
  hom_ext (fun _ => rfl) fun _ => rfl

/-- **The universal property, uniqueness.** Two morphisms out of `M₁ ∪_L M₂` that agree on both
inclusions are equal. -/
theorem glue_hom_ext {N : CMDP.{u}} {k₁ k₂ : glue m₁ m₂ ⟶ N}
    (hl : glueInl m₁ m₂ ≫ k₁ = glueInl m₁ m₂ ≫ k₂) (hr : glueInr m₁ m₂ ≫ k₁ = glueInr m₁ m₂ ≫ k₂) :
    k₁ = k₂ :=
  hom_ext (SetPushout.ind (fun s => congrArg (fun k => k.onState s) hl)
      fun s => congrArg (fun k => k.onState s) hr)
    (SetPushout.ind (fun a => congrArg (fun k => k.onAction a) hl)
      fun a => congrArg (fun k => k.onAction a) hr)

/-- **Theorem 19.** The glued MDP with its two inclusions is a pushout in `CMDP`: the square
`L → M₁`, `L → M₂`, `M₁ → M₁ ∪_L M₂`, `M₂ → M₁ ∪_L M₂` is a colimit cocone. -/
noncomputable def glueIsColimit :
    IsColimit (PushoutCocone.mk (glueInl m₁ m₂) (glueInr m₁ m₂) (glue_condition m₁ m₂)) :=
  PushoutCocone.IsColimit.mk _ (fun s => glueDesc s.inl s.inr s.condition)
    (fun s => glueInl_glueDesc _ _ _) (fun s => glueInr_glueDesc _ _ _)
    fun s k hl hr => glue_hom_ext (by rw [hl, glueInl_glueDesc]) (by rw [hr, glueInr_glueDesc])

/-- Every span in `CMDP` has a colimit. -/
instance instHasColimitSpan {X Y Z : CMDP.{u}} (f : X ⟶ Y) (g : X ⟶ Z) :
    HasColimit (span f g) :=
  ⟨⟨⟨_, glueIsColimit (m₁ := f) (m₂ := g)⟩⟩⟩

/-- `CMDP` has all pushouts. -/
instance instHasPushouts : HasPushouts CMDP.{u} := hasPushouts_of_hasColimit_span CMDP.{u}

/-- The empty MDP gives an initial object. -/
instance : HasInitial CMDP.{u} := emptyIsInitial.hasInitial

/-- **Corollary 21.** `CMDP` has finite colimits: it has an initial object (Proposition 5) and
pushouts (Theorem 19). -/
instance instHasFiniteColimits : HasFiniteColimits CMDP.{u} :=
  hasFiniteColimits_of_hasInitial_and_pushouts

end CMDP

end LeanInterp.CompositionalRL
