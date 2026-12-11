import LeanInterp.CompositionalRL.Subprocess
import LeanInterp.CompositionalRL.PullbackDist

/-!
# Pullbacks: universal interfaces (Section 2.2)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687. Theorem 8, Propositions 9, 11 and 12,
Definition 10, Remark 13.

Given morphisms `m₁ : M₁ ⟶ M₃` and `m₂ : M₂ ⟶ M₃`, the **pullback** `M₁ ×_{M₃} M₂` has the
fiber products of the state spaces and of the action spaces. An action `(a₁, a₂)` earns the
reward `R₃(g₁ a₁)`. Its transition is the conditional product `ν` of the two transitions
(equation (10)): given the next state in `M₃`, the next state in `M₁` and the one in `M₂` are
independent.

The paper explains that this is not a pullback in the full categorical sense. It is a pullback
for the pairs of morphisms that are **conditionally independent** (Definition 10), and the
paper shows by an argument about σ-algebras that no fully universal construction exists in the
measurable setting. Our statements are for the discrete case.

Main declarations:

* `CMDP.pb`, `CMDP.pbFst`, `CMDP.pbSnd`: the pullback and its two projections (equations
  (6) to (8), and Proposition 12 for the commuting transitions).
* `CMDP.CondIndep`: Definition 10.
* `CMDP.condIndep_pbProj`: the two projections are conditionally independent (Proposition 11).
* `CMDP.pbLift`, `CMDP.pbLift_unique`: **Proposition 11**, universality among conditionally
  independent pairs.
* `CMDP.exists_lift_iff`: a commuting pair factors through the pullback **exactly when** it is
  conditionally independent. So the hypothesis of Proposition 11 cannot be dropped.
* `CMDP.condIndep_of_injective`: **Proposition 9**, in a sharper form. If `m₂` is injective on
  states, every commuting pair is conditionally independent.
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable {M₁ M₂ M₃ : CMDP.{u}} (m₁ : M₁ ⟶ M₃) (m₂ : M₂ ⟶ M₃)

/-- The state space of the pullback: `S₁ ×_{S₃} S₂`, equation (6). -/
abbrev PbS : Type u := {p : M₁.S × M₂.S // m₁.onState p.1 = m₂.onState p.2}

/-- The action space of the pullback: `A₁ ×_{A₃} A₂`, equation (7). -/
abbrev PbA : Type u := {p : M₁.A × M₂.A // m₁.onAction p.1 = m₂.onAction p.2}

variable {m₁ m₂}

/-- Two actions with the same image in `M₃` have the same pushed-forward transition. -/
theorem pb_trans_compat (a : PbA m₁ m₂) :
    (M₁.trans a.val.1).map m₁.onState = (M₂.trans a.val.2).map m₂.onState := by
  rw [← m₁.trans_comm, ← m₂.trans_comm, a.property]

/-- The two base states of a glued action agree in `M₃`. -/
theorem pb_state_compat (a : PbA m₁ m₂) :
    m₁.onState (M₁.state a.val.1) = m₂.onState (M₂.state a.val.2) := by
  rw [← m₁.state_comm, ← m₂.state_comm, a.property]

/-- The two rewards of a glued action agree. -/
theorem pb_reward_compat (a : PbA m₁ m₂) : M₁.reward a.val.1 = M₂.reward a.val.2 := by
  rw [← m₁.reward_comm, ← m₂.reward_comm, a.property]

variable (m₁ m₂)

/-- **The pullback MDP** `M₁ ×_{M₃} M₂` (Theorem 8). The reward is `R₃ ∘ g₁ ∘ pr₁`, which is
`R₁ ∘ pr₁` because `m₁` preserves reward. The transition is the conditional product of
equation (10). -/
noncomputable abbrev pb : CMDP.{u} where
  S := PbS m₁ m₂
  A := PbA m₁ m₂
  state a := ⟨(M₁.state a.val.1, M₂.state a.val.2), pb_state_compat a⟩
  trans a := FinDist.pbDist (pb_trans_compat a)
  reward a := M₁.reward a.val.1

/-- The first projection `M₁ ×_{M₃} M₂ ⟶ M₁`. It is a morphism because the first marginal of
`ν` is `μ₁` (Proposition 12). -/
noncomputable def pbFst : pb m₁ m₂ ⟶ M₁ where
  onState p := p.val.1
  onAction a := a.val.1
  state_comm _ := rfl
  trans_comm a := (FinDist.map_fst_pbDist (pb_trans_compat a)).symm
  reward_comm _ := rfl

/-- The second projection `M₁ ×_{M₃} M₂ ⟶ M₂`. -/
noncomputable def pbSnd : pb m₁ m₂ ⟶ M₂ where
  onState p := p.val.2
  onAction a := a.val.2
  state_comm _ := rfl
  trans_comm a := (FinDist.map_snd_pbDist (pb_trans_compat a)).symm
  reward_comm a := (pb_reward_compat a).symm

/-- The pullback square commutes. -/
theorem pb_condition : pbFst m₁ m₂ ≫ m₁ = pbSnd m₁ m₂ ≫ m₂ :=
  hom_ext (fun p => p.property) fun a => a.property

variable {m₁ m₂}

/-! ### Conditional independence and universality -/

/-- **Definition 10.** Two morphisms `α : N ⟶ M₁` and `β : N ⟶ M₂` with `α ≫ m₁ = β ≫ m₂` are
**conditionally independent** over `M₃` when, for every action `a` of `N`, the joint law of the
next states `(α n, β n)` under `T_N(a)` is the conditional product `ν` of the two transitions
`T₁(α a)` and `T₂(β a)`. Equation (12) of the paper states this on every rectangle
`α⁻¹(U₁) ∩ β⁻¹(U₂)`. In the discrete case, that is the same as equality of the two laws. -/
def CondIndep {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂) : Prop :=
  ∀ a : N.A, (N.trans a).map (fun n => (α.onState n, β.onState n))
    = FinDist.condProd (f₁ := m₁.onState) (f₂ := m₂.onState)
        (μ₁ := M₁.trans (α.onAction a)) (μ₂ := M₂.trans (β.onAction a))
        (by rw [← m₁.trans_comm, ← m₂.trans_comm]
            exact congrArg M₃.trans (congrArg (fun k => k.onAction a) hc))

/-- **Proposition 11, first half.** The two projections of the pullback are conditionally
independent. -/
theorem condIndep_pb : CondIndep (pbFst m₁ m₂) (pbSnd m₁ m₂) (pb_condition m₁ m₂) := by
  intro a
  have : (fun n : PbS m₁ m₂ => (n.val.1, n.val.2)) = Subtype.val := rfl
  change (FinDist.pbDist (pb_trans_compat a)).map (fun n : PbS m₁ m₂ => (n.val.1, n.val.2)) = _
  rw [this]
  exact FinDist.map_val_pbDist _

/-- The map on states of the lift: `n ↦ (α n, β n)`. -/
def pbLiftState {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂) (n : N.S) :
    PbS m₁ m₂ :=
  ⟨(α.onState n, β.onState n), congrArg (fun k => k.onState n) hc⟩

/-- The map on actions of the lift: `a ↦ (α a, β a)`. -/
def pbLiftAction {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂) (a : N.A) :
    PbA m₁ m₂ :=
  ⟨(α.onAction a, β.onAction a), congrArg (fun k => k.onAction a) hc⟩

/-- **Proposition 11, universality (existence).** A conditionally independent commuting pair
`(α, β)` factors through the pullback. -/
noncomputable def pbLift {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂)
    (hi : CondIndep α β hc) : N ⟶ pb m₁ m₂ where
  onState := pbLiftState α β hc
  onAction := pbLiftAction α β hc
  state_comm a := Subtype.ext (Prod.ext (α.state_comm a) (β.state_comm a))
  trans_comm a := by
    refine FinDist.map_injective_of_injective (Subtype.val_injective (p := fun p => _)) ?_
    refine (FinDist.map_val_pbDist _).trans ?_
    rw [← FinDist.map_comp]
    exact (hi a).symm
  reward_comm a := α.reward_comm a

/-- The lift followed by the first projection is the first morphism. -/
theorem pbLift_fst {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂)
    (hi : CondIndep α β hc) : pbLift α β hc hi ≫ pbFst m₁ m₂ = α :=
  hom_ext (fun _ => rfl) fun _ => rfl

/-- The lift followed by the second projection is the second morphism. -/
theorem pbLift_snd {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂)
    (hi : CondIndep α β hc) : pbLift α β hc hi ≫ pbSnd m₁ m₂ = β :=
  hom_ext (fun _ => rfl) fun _ => rfl

/-- **Proposition 11, universality (uniqueness).** A morphism into the pullback is determined by
its two projections. -/
theorem pb_hom_ext {N : CMDP.{u}} {k₁ k₂ : N ⟶ pb m₁ m₂}
    (h₁ : k₁ ≫ pbFst m₁ m₂ = k₂ ≫ pbFst m₁ m₂) (h₂ : k₁ ≫ pbSnd m₁ m₂ = k₂ ≫ pbSnd m₁ m₂) :
    k₁ = k₂ :=
  hom_ext (fun n => Subtype.ext (Prod.ext (congrArg (fun k => k.onState n) h₁)
      (congrArg (fun k => k.onState n) h₂)))
    fun a => Subtype.ext (Prod.ext (congrArg (fun k => k.onAction a) h₁)
      (congrArg (fun k => k.onAction a) h₂))

/-- **Proposition 11.** The pullback is universal among conditionally independent pairs: there
is exactly one morphism `N ⟶ M₁ ×_{M₃} M₂` with the given two projections. -/
theorem existsUnique_lift {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂)
    (hi : CondIndep α β hc) :
    ∃! k : N ⟶ pb m₁ m₂, k ≫ pbFst m₁ m₂ = α ∧ k ≫ pbSnd m₁ m₂ = β :=
  ⟨pbLift α β hc hi, ⟨pbLift_fst _ _ _ _, pbLift_snd _ _ _ _⟩, fun _ hk =>
    pb_hom_ext (hk.1.trans (pbLift_fst _ _ _ _).symm) (hk.2.trans (pbLift_snd _ _ _ _).symm)⟩

/-- **The hypothesis of Proposition 11 is necessary.** A commuting pair factors through the pullback
if and only if it is conditionally independent. A pair that is not conditionally independent has
no factorization, so the pullback is not a pullback in the full categorical sense. -/
theorem exists_lift_iff {N : CMDP.{u}} (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂) :
    (∃ k : N ⟶ pb m₁ m₂, k ≫ pbFst m₁ m₂ = α ∧ k ≫ pbSnd m₁ m₂ = β) ↔ CondIndep α β hc := by
  constructor
  · rintro ⟨k, rfl, rfl⟩ a
    have hmap := k.trans_comm a
    have h1 : ((N.trans a).map k.onState).map Subtype.val = FinDist.condProd
        (f₁ := m₁.onState) (f₂ := m₂.onState) (μ₁ := M₁.trans (k.onAction a).val.1)
        (μ₂ := M₂.trans (k.onAction a).val.2) (pb_trans_compat (k.onAction a)) := by
      rw [← hmap]
      exact FinDist.map_val_pbDist _
    rw [← FinDist.map_comp] at h1
    exact h1
  · exact fun hi => ⟨pbLift α β hc hi, pbLift_fst _ _ _ _, pbLift_snd _ _ _ _⟩

/-- **Proposition 9, in a sharper form.** If `m₂` is injective on states, as when `M₂ → M₃` is
a subprocess, then every commuting pair `(α, β)` is conditionally independent. The paper
asks in addition that `N → M₁` be a subprocess. We do not need that. -/
theorem condIndep_of_injective (h : Function.Injective m₂.onState) {N : CMDP.{u}}
    (α : N ⟶ M₁) (β : N ⟶ M₂) (hc : α ≫ m₁ = β ≫ m₂) : CondIndep α β hc := by
  intro a
  refine FinDist.eq_of_map_eq_of_injOn (f := Prod.fst) (A := {q | m₁.onState q.1 = m₂.onState q.2})
    ?_ ?_ ?_ ?_
  · intro p hp q hq hfst
    exact Prod.ext hfst (h (by rw [← hp, hfst, hq]))
  · intro p hp
    by_contra hnot
    refine hp (Finsupp.mapDomain_of_notMem_range _ p ?_)
    rintro ⟨n, rfl⟩
    exact hnot (congrArg (fun k => k.onState n) hc)
  · intro p hp
    by_contra hnot
    exact hp (FinDist.condProd_eq_zero _ hnot)
  · rw [← FinDist.map_comp, FinDist.map_fst_condProd]
    exact (α.trans_comm a).symm

end CMDP

end LeanInterp.CompositionalRL
