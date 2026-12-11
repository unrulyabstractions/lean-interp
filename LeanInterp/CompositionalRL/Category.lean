import LeanInterp.CompositionalRL.FinDist
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of MDPs (Bakirtzis, Savvas, Topcu, Sections 2.1)

Paper: *Categorical Semantics of Compositional Reinforcement Learning* (arXiv 2208.13687,
JMLR 26, 2025), Definitions 1 to 3, Remark 4 and Proposition 5.

An **MDP** in the paper is a 5-tuple `(S, A, ψ, T, R)`. There is a set of states `S` and one set
`A` of all state-action pairs. The map `ψ : A → S` says at which state each action is available,
so different states may offer different actions. The map `T` sends each action to a distribution
over next states, and `R` gives each action a reward. A **morphism** `(f, g)` between two MDPs
maps states by `f` and actions by `g`, so that three squares commute: the base state of an
action, the transition (pushed forward along `f`) and the reward.

We work in the discrete case, which the paper takes "for simplicity": the distributions are
finitely supported (`FinDist`). The shared finite MDP of `Common/MDP.lean` is a special case
(`FiniteMDP.toCMDP`, in `Embedding.lean`). The paper's MDP has no discount factor. Discounts
enter only when we talk about values (`Value.lean`).

Main declarations:

* `CMDP`: an MDP in the sense of Definition 1.
* `CMDP.Hom`: a morphism, Definition 2. `CMDP` is a `Category` (`instCategory`).
* `CMDP.empty` and `CMDP.pt c`: Definition 3 and Remark 4.
* `CMDP.emptyIsInitial`: `∅` is the initial object (Proposition 5).
* `CMDP.toPt`, `CMDP.toPt_unique`, `CMDP.exists_hom_pt_iff`: a morphism into the constant MDP
  `pt c` exists iff the reward is the constant `c`, and then it is unique (Proposition 5).
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

/-- An **MDP** `(S, A, ψ, T, R)` in the sense of Definition 1 of the paper, in the discrete
case. `S` is the set of states and `A` the set of all state-action pairs. The action `a` is
available at the state `ψ a`. -/
structure CMDP where
  /-- The state space `S`. -/
  S : Type u
  /-- The state-action space `A`: every action together with the state where it is available. -/
  A : Type u
  /-- `ψ a` is the state at which the action `a` is available. -/
  state : A → S
  /-- `T a` is the distribution of the next state after taking `a`. -/
  trans : A → FinDist S
  /-- `R a` is the reward for taking `a`. -/
  reward : A → ℝ

namespace CMDP

/-- **A morphism of MDPs** `(f, g) : M → N` (Definition 2). The function `f` maps states and
`g` maps actions, and three squares commute.

1. Diagram (2): the image of an action is available at the image of its state.
2. Diagram (3): the transition of `g a` is the pushforward `f_*` of the transition of `a`.
3. Diagram (4): the image action earns the same reward. -/
@[ext] structure Hom (M N : CMDP.{u}) where
  /-- The map `f` on states. -/
  onState : M.S → N.S
  /-- The map `g` on actions. -/
  onAction : M.A → N.A
  /-- Diagram (2): `ψ_N ∘ g = f ∘ ψ_M`. -/
  state_comm : ∀ a, N.state (onAction a) = onState (M.state a)
  /-- Diagram (3): `T_N ∘ g = f_* ∘ T_M`. -/
  trans_comm : ∀ a, N.trans (onAction a) = (M.trans a).map onState
  /-- Diagram (4): `R_N ∘ g = R_M`. -/
  reward_comm : ∀ a, N.reward (onAction a) = M.reward a

/-- The identity morphism. -/
def Hom.id (M : CMDP.{u}) : Hom M M where
  onState := _root_.id
  onAction := _root_.id
  state_comm _ := rfl
  trans_comm _ := (FinDist.map_id _).symm
  reward_comm _ := rfl

/-- Composition of morphisms: compose the state maps and the action maps. -/
def Hom.comp {L M N : CMDP.{u}} (m : Hom L M) (n : Hom M N) : Hom L N where
  onState := n.onState ∘ m.onState
  onAction := n.onAction ∘ m.onAction
  state_comm a := by
    simp only [Function.comp_apply]
    rw [n.state_comm, m.state_comm]
  trans_comm a := by
    simp only [Function.comp_apply]
    rw [n.trans_comm, m.trans_comm, FinDist.map_comp]
  reward_comm a := by
    simp only [Function.comp_apply]
    rw [n.reward_comm, m.reward_comm]

/-- **`MDP` is a category** (Definition 2): objects are MDPs, arrows are morphisms. -/
instance instCategory : Category CMDP.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext rfl rfl
  comp_id _ := Hom.ext rfl rfl
  assoc _ _ _ := Hom.ext rfl rfl

@[simp] theorem comp_onState {L M N : CMDP.{u}} (m : L ⟶ M) (n : M ⟶ N) (s : L.S) :
    (m ≫ n).onState s = n.onState (m.onState s) := rfl

@[simp] theorem comp_onAction {L M N : CMDP.{u}} (m : L ⟶ M) (n : M ⟶ N) (a : L.A) :
    (m ≫ n).onAction a = n.onAction (m.onAction a) := rfl

@[simp] theorem id_onState (M : CMDP.{u}) (s : M.S) : (𝟙 M : M ⟶ M).onState s = s := rfl

@[simp] theorem id_onAction (M : CMDP.{u}) (a : M.A) : (𝟙 M : M ⟶ M).onAction a = a := rfl

/-- Two morphisms are equal when they agree on all states and all actions. -/
theorem hom_ext {M N : CMDP.{u}} {m n : M ⟶ N} (hs : ∀ s, m.onState s = n.onState s)
    (ha : ∀ a, m.onAction a = n.onAction a) : m = n :=
  Hom.ext (funext hs) (funext ha)

/-! ### Empty and constant MDPs (Definition 3, Remark 4, Proposition 5) -/

/-- **The empty MDP** `∅` (Definition 3): no states and no actions. -/
def empty : CMDP.{u} where
  S := PEmpty
  A := PEmpty
  state a := a.elim
  trans a := a.elim
  reward a := a.elim

/-- **A constant MDP** `pt c` (Definition 3 and Remark 4): one state, one action that stays
put, and reward `c`. The reward `c` is arbitrary, so there are many constant MDPs. -/
noncomputable abbrev pt (c : ℝ) : CMDP.{u} where
  S := PUnit
  A := PUnit
  state _ := PUnit.unit
  trans _ := FinDist.point PUnit.unit
  reward _ := c

/-- **Proposition 5, first half.** For every MDP `M` there is a unique morphism `∅ → M`, so
`∅` is the initial object. -/
def emptyIsInitial : Limits.IsInitial (empty : CMDP.{u}) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ => ⟨PEmpty.elim, PEmpty.elim, fun a => a.elim, fun a => a.elim, fun a => a.elim⟩)
    fun _ _ => Hom.ext (funext fun s => s.elim) (funext fun a => a.elim)

/-- **Proposition 5, second half (existence).** If all rewards of `M` equal `c`, there is a
morphism `M → pt c`. -/
noncomputable def toPt (M : CMDP.{u}) (c : ℝ) (h : ∀ a, M.reward a = c) : M ⟶ pt c where
  onState _ := PUnit.unit
  onAction _ := PUnit.unit
  state_comm _ := rfl
  trans_comm _ := (FinDist.eq_point_of_subsingleton _ PUnit.unit).symm
  reward_comm a := (h a).symm

/-- **Proposition 5, second half (uniqueness).** The morphism `M → pt c` is unique. -/
theorem toPt_unique (M : CMDP.{u}) (c : ℝ) (m n : M ⟶ pt c) : m = n :=
  hom_ext (fun _ => rfl) fun _ => rfl

/-- **Proposition 5, second half (converse).** A morphism `M → pt c` exists exactly when every
reward of `M` equals `c`. So `M → pt` exists only for MDPs with a constant reward. -/
theorem exists_hom_pt_iff (M : CMDP.{u}) (c : ℝ) :
    Nonempty (M ⟶ pt c) ↔ ∀ a, M.reward a = c :=
  ⟨fun ⟨m⟩ a => (m.reward_comm a).symm, fun h => ⟨toPt M c h⟩⟩

end CMDP

end LeanInterp.CompositionalRL
