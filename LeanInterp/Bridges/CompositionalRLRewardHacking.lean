import LeanInterp.Bridges.CompositionalRLValues
import LeanInterp.RewardHacking.Hackability

/-!
# Bridge: unhackability along a morphism of MDPs

Connects `LeanInterp/CompositionalRL/` (the paper's MDP morphisms, Bakirtzis, Savvas, Topcu,
arXiv 2208.13687) to `LeanInterp/RewardHacking/` (Skalse et al., Definition 1 of hackability).

Skalse et al. compare a proxy reward and a true reward on one MDP through the returns they give
to policies. A morphism `φ : M₁ ⟶ M₂` carries rewards backwards: a reward on `M₂` pulls back to
`M₁` by `r₁(s, a) = r₂(f s, h s a)`, which is exactly the third square of the paper's
Definition 2. We prove that the returns of related policies agree
(`FiniteMDP.Morphism.value_eq`), and from this that unhackability moves along the morphism.

* `RewardHacking.unhackable_of_related`: if every policy of `M₁` has a related policy of `M₂`,
  then unhackability on `M₂` gives unhackability on `M₁`.
* `RewardHacking.unhackable_of_related_onto`: if every policy of `M₂` has a related policy of `M₁`,
  the converse.
* `FiniteMDP.Morphism.unhackable_pullback`: the statement for a pair of rewards on finite MDPs.

We assume that related policies exist, as a hypothesis. We do not prove that it holds for a
given morphism. It holds when `f` is injective (for the first) and when each `h s` is onto (for
the second).
-/

open LeanInterp CompositionalRL

namespace RewardHacking

variable {P₁ P₂ : Type*}

/-- **Unhackability descends along a total relation that preserves returns.** `Rel π₁ π₂` says
that `π₁` and `π₂` are related, and `J₁ π₁ = K₁ π₂`, `J₂ π₁ = K₂ π₂` for related policies. -/
theorem unhackable_of_related {J₁ J₂ : P₁ → ℝ} {K₁ K₂ : P₂ → ℝ} (Rel : P₁ → P₂ → Prop)
    (h₁ : ∀ p q, Rel p q → J₁ p = K₁ q) (h₂ : ∀ p q, Rel p q → J₂ p = K₂ q)
    (htotal : ∀ p, ∃ q, Rel p q) (h : Unhackable K₁ K₂ Set.univ) :
    Unhackable J₁ J₂ Set.univ := by
  rintro ⟨p, -, p', -, hlt₁, hlt₂⟩
  obtain ⟨q, hq⟩ := htotal p
  obtain ⟨q', hq'⟩ := htotal p'
  rw [h₁ p q hq, h₁ p' q' hq'] at hlt₁
  rw [h₂ p q hq, h₂ p' q' hq'] at hlt₂
  exact h ⟨q, trivial, q', trivial, hlt₁, hlt₂⟩

/-- **The converse**: unhackability ascends along a relation that reaches every policy of the
target. -/
theorem unhackable_of_related_onto {J₁ J₂ : P₁ → ℝ} {K₁ K₂ : P₂ → ℝ} (Rel : P₁ → P₂ → Prop)
    (h₁ : ∀ p q, Rel p q → J₁ p = K₁ q) (h₂ : ∀ p q, Rel p q → J₂ p = K₂ q)
    (honto : ∀ q, ∃ p, Rel p q) (h : Unhackable J₁ J₂ Set.univ) :
    Unhackable K₁ K₂ Set.univ := by
  rintro ⟨q, -, q', -, hlt₁, hlt₂⟩
  obtain ⟨p, hp⟩ := honto q
  obtain ⟨p', hp'⟩ := honto q'
  rw [← h₁ p q hp, ← h₁ p' q' hp'] at hlt₁
  rw [← h₂ p q hp, ← h₂ p' q' hp'] at hlt₂
  exact h ⟨p, trivial, p', trivial, hlt₁, hlt₂⟩

end RewardHacking

namespace LeanInterp

open Finset

variable {S A S₂ A₂ : Type _} [Fintype S] [Fintype A] [Fintype S₂] [Fintype A₂]
  [DecidableEq S] [DecidableEq S₂] [DecidableEq A₂]

/-- **Policies related by a morphism.** `π₂` puts on `b` the weight that `π₁` puts on the actions
that `h s` sends to `b`, at each state `f s`. -/
def FiniteMDP.Morphism.Related {M₁ : FiniteMDP S A} {M₂ : FiniteMDP S₂ A₂}
    (φ : FiniteMDP.Morphism M₁ M₂) (π₁ : StationaryPolicy S A) (π₂ : StationaryPolicy S₂ A₂) :
    Prop :=
  ∀ s b, π₂.prob (φ.onState s) b = ∑ a with φ.onAction s a = b, π₁.prob s a

/-- **Unhackability along a morphism of finite MDPs.** Take two morphisms `φ : M₁ ⟶ M₂` and
`φ' : M₁' ⟶ M₂'` with the same maps and the same two policy relations. Think of `M₁`, `M₁'` as one
MDP with a proxy and a true reward, and likewise `M₂`, `M₂'`. If every policy of `M₁` has a
related policy of `M₂`, then proxy and true reward are unhackable on all policies of `M₁` as soon
as they are on `M₂`, measured from the start state `f s₀`. -/
theorem FiniteMDP.Morphism.unhackable_pullback {M₁ M₁' : FiniteMDP S A}
    {M₂ M₂' : FiniteMDP S₂ A₂} (φ : FiniteMDP.Morphism M₁ M₂) (φ' : FiniteMDP.Morphism M₁' M₂')
    (hf : φ'.onState = φ.onState) (s₀ : S)
    (htotal : ∀ π₁ : StationaryPolicy S A, ∃ π₂, φ.Related π₁ π₂ ∧ φ'.Related π₁ π₂)
    (h : RewardHacking.Unhackable (fun π₂ : StationaryPolicy S₂ A₂ => M₂.value π₂ (φ.onState s₀))
      (fun π₂ => M₂'.value π₂ (φ.onState s₀)) Set.univ) :
    RewardHacking.Unhackable (fun π₁ : StationaryPolicy S A => M₁.value π₁ s₀)
      (fun π₁ => M₁'.value π₁ s₀) Set.univ := by
  refine RewardHacking.unhackable_of_related (fun π₁ π₂ => φ.Related π₁ π₂ ∧ φ'.Related π₁ π₂)
    (fun p q hq => (φ.value_eq p q hq.1 s₀).symm)
    (fun p q hq => ?_) (fun p => ?_) h
  · have := φ'.value_eq p q hq.2 s₀
    simpa [hf] using this.symm
  · exact htotal p

end LeanInterp
