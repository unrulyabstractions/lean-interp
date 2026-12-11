import LeanInterp.CompositionalRL.Category
import LeanInterp.Common.MDP

/-!
# The shared finite MDP is a paper MDP

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Definition 1 and the remark that follows it.

The shared `FiniteMDP S A` of `Common/MDP.lean` has the same actions at every state and a
discount factor. The paper's MDP has a set of actions `A` with a map `ψ : A → S`, and no
discount. The paper says that when the actions are uniform "we can take `A = S × A₀` and
`ψ : A → S` is then just the projection onto the first factor". That gives the embedding
`FiniteMDP.toCMDP`.

A morphism between two finite MDPs of the same discount is a map `f` of states and, at each state
`s`, a map `h s` of actions. It is the data of a morphism between the embedded MDPs, and
every morphism between embedded MDPs is of this form.

Main declarations:

* `FiniteMDP.toCMDP`: the embedding.
* `FiniteMDP.Morphism`: a morphism of finite MDPs, with equal discount.
* `FiniteMDP.Morphism.toHom`: it gives a morphism of the paper's category.
* `FiniteMDP.Morphism.ofHom`: every morphism between embedded MDPs arises this way.
-/

open CategoryTheory Finset

universe u

namespace LeanInterp

open CompositionalRL

variable {S A S₂ A₂ : Type u} [Fintype S] [Fintype A] [Fintype S₂] [Fintype A₂] [DecidableEq S₂]

/-- The transition of a finite MDP as a finitely supported distribution. -/
noncomputable def finDistOfFiniteMDP (M : FiniteMDP S A) (s : S) (a : A) : FinDist S where
  weight := Finsupp.equivFunOnFinite.symm (M.trans s a)
  nonneg s' := M.trans_nonneg s a s'
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact M.trans_sum s a

/-- The weights of `finDistOfFiniteMDP` are the transition probabilities. -/
@[simp] theorem finDistOfFiniteMDP_apply (M : FiniteMDP S A) (s : S) (a : A) (s' : S) :
    finDistOfFiniteMDP M s a s' = M.trans s a s' := rfl

/-- **A finite MDP is a paper MDP.** The state-action space is `S × A` and `ψ` is the first
projection. The discount is forgotten. -/
noncomputable abbrev FiniteMDP.toCMDP (M : FiniteMDP S A) : CMDP.{u} where
  S := S
  A := S × A
  state a := a.1
  trans a := finDistOfFiniteMDP M a.1 a.2
  reward a := M.reward a.1 a.2

/-- **A morphism of finite MDPs.** A map `f` on states and, at each state `s`, a map `h s` on
actions. The next-state law of `h s a` in `M₂` is the pushforward along `f` of that of `a` in
`M₁`. The reward is preserved and the discounts agree. -/
structure FiniteMDP.Morphism (M₁ : FiniteMDP S A) (M₂ : FiniteMDP S₂ A₂) where
  /-- The map on states. -/
  onState : S → S₂
  /-- The map on the actions available at each state. -/
  onAction : S → A → A₂
  /-- The pushed-forward next-state law: `∑_{f s' = t} P₁(s' | s, a) = P₂(t | f s, h s a)`. -/
  trans_comm : ∀ s a t, ∑ s' with onState s' = t, M₁.trans s a s' =
    M₂.trans (onState s) (onAction s a) t
  /-- Rewards are preserved. -/
  reward_comm : ∀ s a, M₂.reward (onState s) (onAction s a) = M₁.reward s a
  /-- The two discounts agree. -/
  discount_eq : M₂.discount = M₁.discount

variable {M₁ : FiniteMDP S A} {M₂ : FiniteMDP S₂ A₂}

/-- A morphism of finite MDPs is a morphism of the paper's category. -/
noncomputable def FiniteMDP.Morphism.toHom (φ : FiniteMDP.Morphism M₁ M₂) :
    M₁.toCMDP ⟶ M₂.toCMDP where
  onState := φ.onState
  onAction a := (φ.onState a.1, φ.onAction a.1 a.2)
  state_comm _ := rfl
  trans_comm a := by
    refine FinDist.ext fun t => ?_
    have key := FinDist.mapDomain_apply_of_support_subset φ.onState
      (finDistOfFiniteMDP M₁ a.1 a.2).weight Finset.univ (fun _ _ => Finset.mem_univ _) t
    change M₂.trans _ _ t = Finsupp.mapDomain φ.onState _ t
    rw [key]
    exact (φ.trans_comm a.1 a.2 t).symm
  reward_comm a := φ.reward_comm a.1 a.2

/-- **Every morphism between embedded finite MDPs is a morphism of finite MDPs**, once the two
discounts agree. The action map of a morphism preserves the base state, so it has the form
`(s, a) ↦ (f s, h s a)`. -/
noncomputable def FiniteMDP.Morphism.ofHom (m : M₁.toCMDP ⟶ M₂.toCMDP)
    (hd : M₂.discount = M₁.discount) : FiniteMDP.Morphism M₁ M₂ where
  onState := m.onState
  onAction s a := (m.onAction (s, a)).2
  trans_comm s a t := by
    have hact : m.onAction (s, a) = (m.onState s, (m.onAction (s, a)).2) :=
      Prod.ext (m.state_comm (s, a)) rfl
    have key := FinDist.mapDomain_apply_of_support_subset m.onState
      (finDistOfFiniteMDP M₁ s a).weight Finset.univ (fun _ _ => Finset.mem_univ _) t
    have h2 := congrArg (fun κ : FinDist S₂ => κ t) (m.trans_comm (s, a))
    change finDistOfFiniteMDP M₂ (m.onAction (s, a)).1 (m.onAction (s, a)).2 t
      = Finsupp.mapDomain m.onState _ t at h2
    rw [key] at h2
    rw [← m.state_comm (s, a)]
    exact h2.symm
  reward_comm s a := by
    have := m.reward_comm (s, a)
    have hact : (m.onAction (s, a)).1 = m.onState s := m.state_comm (s, a)
    change M₂.reward (m.onAction (s, a)).1 (m.onAction (s, a)).2 = M₁.reward s a at this
    rwa [hact] at this
  discount_eq := hd

end LeanInterp
