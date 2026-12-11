import LeanInterp.CompositionalRL.Pushout
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# State-action symmetry: the quotient MDP (Section 3.3)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Section 3.3 and Proposition 26.

A **symmetry** of an MDP `M` is a group `G` that acts on the states and on the actions so that
each `g` is an automorphism of `M`: it moves the base state of an action along, it moves the
transition along, and it keeps the reward. Examples are rotating a grid or swapping left and
right.

The **quotient** `M/G` should forget which element of an orbit we are in. The paper builds it in
three steps.

1. Form `M̂ = M × G`. Its states are pairs `(s, g)`, its actions are pairs `(a, g)`, and the
   transition of `(a, g)` is `T(a)` with the label `g` attached to every next state.
2. There are two morphisms `M̂ → M`: forget `g` (`pr₁`), or act with it (`ρ`).
3. `M/G` is the pushout of `pr₁` and `ρ`.

Proposition 26 says that `M/G` is the universal MDP that a `G`-invariant morphism factors through.
It follows from the universal property of the pushout.

Main declarations:

* `CMDP.IsSymmetry`: the group acts by automorphisms.
* `CMDP.withGroup`, `CMDP.withGroupFst`, `CMDP.withGroupAct`: `M × G` and its two morphisms.
* `CMDP.quotient`, `CMDP.quotientMap`: `M/G` and the quotient morphism `q : M ⟶ M/G`.
* `CMDP.quotientMap_inl_eq_inr`: the two inclusions of the pushout agree, so `q` is well defined.
* `CMDP.quotient_universal`: **Proposition 26**, the factorization through `M/G` is unique.
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable (G : Type u) [Group G] (M : CMDP.{u}) [MulAction G M.S] [MulAction G M.A]

/-- **A group of symmetries of `M`.** Each `g` moves states and actions, and gives an automorphism
`ρ_g = (α_g, β_g)` of `M`: the base state, the transition and the reward are carried along. -/
structure IsSymmetry : Prop where
  /-- `ψ(g • a) = g • ψ(a)`. -/
  state_smul : ∀ (g : G) (a : M.A), M.state (g • a) = g • M.state a
  /-- `T(g • a) = (g •)_* T(a)`. -/
  trans_smul : ∀ (g : G) (a : M.A), M.trans (g • a) = (M.trans a).map (g • ·)
  /-- `R(g • a) = R(a)`. -/
  reward_smul : ∀ (g : G) (a : M.A), M.reward (g • a) = M.reward a

variable {G M}

/-- **The MDP `M̂ = M × G`** (item 1 of the construction of `M/G`). The transition of `(a, g)` is
`(id × ι_g)_* T(a)`: the next states of `a`, each labelled with `g`. -/
noncomputable def withGroup (G : Type u) (M : CMDP.{u}) : CMDP.{u} where
  S := M.S × G
  A := M.A × G
  state a := (M.state a.1, a.2)
  trans a := (M.trans a.1).map (fun s => (s, a.2))
  reward a := M.reward a.1

/-- The projection `pr₁ : M × G ⟶ M` that forgets the group element. -/
noncomputable def withGroupFst (G : Type u) (M : CMDP.{u}) : withGroup G M ⟶ M where
  onState := Prod.fst
  onAction := Prod.fst
  state_comm _ := rfl
  trans_comm a := by
    change M.trans a.1 = ((M.trans a.1).map (fun s => (s, a.2))).map Prod.fst
    rw [← FinDist.map_comp]
    exact (FinDist.map_id _).symm
  reward_comm _ := rfl

/-- The action morphism `ρ : M × G ⟶ M`, `(s, g) ↦ g • s`. It is a morphism because `g` is a
symmetry. -/
noncomputable def withGroupAct (hG : IsSymmetry G M) : withGroup G M ⟶ M where
  onState p := p.2 • p.1
  onAction a := a.2 • a.1
  state_comm a := hG.state_smul a.2 a.1
  trans_comm a := by
    change M.trans (a.2 • a.1) =
      ((M.trans a.1).map (fun s => (s, a.2))).map (fun p => p.2 • p.1)
    rw [← FinDist.map_comp]
    exact hG.trans_smul a.2 a.1
  reward_comm a := hG.reward_smul a.2 a.1

/-- **The quotient MDP `M/G`** (item 3): the pushout of `pr₁` and `ρ`, which is
`M ∪_{M × G} M`. -/
noncomputable abbrev quotient (hG : IsSymmetry G M) : CMDP.{u} :=
  glue (withGroupFst G M) (withGroupAct hG)

/-- The quotient morphism `q : M ⟶ M/G`. -/
noncomputable abbrev quotientMap (hG : IsSymmetry G M) : M ⟶ quotient hG :=
  glueInl (withGroupFst G M) (withGroupAct hG)

/-- **The two inclusions of the pushout agree.** The pushout of `pr₁` and `ρ` glues `s` on the left
to `g • s` on the right. Taking `g = 1` glues `s` to `s`. So `q` is unambiguous, as the paper
assumes when it writes one arrow `q` for both. -/
theorem quotientMap_inl_eq_inr (hG : IsSymmetry G M) :
    glueInl (withGroupFst G M) (withGroupAct hG)
      = glueInr (withGroupFst G M) (withGroupAct hG) := by
  refine hom_ext (fun s => ?_) fun a => ?_
  · have := SetPushout.glue (withGroupFst G M).onState (withGroupAct hG).onState (s, (1 : G))
    rw [show (withGroupAct hG).onState (s, (1 : G)) = s from one_smul G s] at this
    exact this
  · have := SetPushout.glue (withGroupFst G M).onAction (withGroupAct hG).onAction (a, (1 : G))
    rw [show (withGroupAct hG).onAction (a, (1 : G)) = a from one_smul G a] at this
    exact this

/-- **A `G`-invariant morphism.** `m : M ⟶ N` is invariant when `m ∘ pr₁ = m ∘ ρ`, that is,
`m (g • s) = m s` on states and `m (g • a) = m a` on actions. -/
def IsInvariant (hG : IsSymmetry G M) {N : CMDP.{u}} (m : M ⟶ N) : Prop :=
  withGroupFst G M ≫ m = withGroupAct hG ≫ m

/-- Invariance in elementwise form. -/
theorem isInvariant_iff (hG : IsSymmetry G M) {N : CMDP.{u}} (m : M ⟶ N) :
    IsInvariant hG m ↔ (∀ (g : G) s, m.onState (g • s) = m.onState s) ∧
      ∀ (g : G) a, m.onAction (g • a) = m.onAction a := by
  constructor
  · intro h
    exact ⟨fun g s => (congrArg (fun k => k.onState (s, g)) h).symm,
      fun g a => (congrArg (fun k => k.onAction (a, g)) h).symm⟩
  · rintro ⟨hs, ha⟩
    exact hom_ext (fun p => (hs p.2 p.1).symm) fun a => (ha a.2 a.1).symm

/-- **Proposition 26 (existence).** A `G`-invariant morphism `m : M ⟶ N` factors through the
quotient: there is `m̄ : M/G ⟶ N` with `q ≫ m̄ = m`. -/
noncomputable def quotientDesc (hG : IsSymmetry G M) {N : CMDP.{u}} (m : M ⟶ N)
    (h : IsInvariant hG m) : quotient hG ⟶ N :=
  glueDesc m m h

/-- The quotient map followed by the induced morphism is the original morphism. -/
theorem quotientMap_desc (hG : IsSymmetry G M) {N : CMDP.{u}} (m : M ⟶ N)
    (h : IsInvariant hG m) : quotientMap hG ≫ quotientDesc hG m h = m :=
  glueInl_glueDesc m m h

/-- **Proposition 26 (uniqueness).** The factorization through `M/G` is unique. -/
theorem quotient_universal (hG : IsSymmetry G M) {N : CMDP.{u}} (m : M ⟶ N)
    (h : IsInvariant hG m) : ∃! k : quotient hG ⟶ N, quotientMap hG ≫ k = m := by
  refine ⟨quotientDesc hG m h, quotientMap_desc hG m h, fun k hk => ?_⟩
  have hl : quotientMap hG ≫ k = quotientMap hG ≫ quotientDesc hG m h :=
    hk.trans (quotientMap_desc hG m h).symm
  refine glue_hom_ext hl ?_
  rw [← quotientMap_inl_eq_inr]
  exact hl

end CMDP

end LeanInterp.CompositionalRL
