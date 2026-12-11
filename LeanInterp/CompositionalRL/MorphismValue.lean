import LeanInterp.CompositionalRL.Value
import LeanInterp.CompositionalRL.Subprocess

/-!
# Values along a morphism of MDPs

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Definition 2 and Section 3.3. The paper says
that morphisms "preserve composition and forget unrelated structure" and calls them MDP
homomorphisms. It does not say what a morphism does to values. We prove it.

Let `m = (f, g) : M ⟶ N`. Every action `a` of `M` has the same look-ahead value as `g a` in `N`
against `v ∘ f` (`qVal_map`). Two consequences follow.

1. **A bound.** The optimal value of `M` is at most the optimal value of `N` pulled back along
   `f`. The agent in `M` has fewer options than the agent in `N`, since `g` need not reach
   every action of `N`.
2. **An equality.** If `g` reaches every action of `N` over the image of each state, then the
   optimal values agree: `v*_M = v*_N ∘ f`. A full subprocess is an example.
3. **Policies.** If `σ` and `τ` are policies with `g (σ s) = τ (f s)`, then the value of `τ`
   pulled back along `f` is the value of `σ`.

Main declarations:

* `CMDP.optimal_le_comp`: `v*_M ≤ v*_N ∘ f`.
* `CMDP.FiberSurjective`, `CMDP.optimal_eq_comp`: equality when `g` is onto over each state.
* `CMDP.IsFull.fiberSurjective`: a full subprocess is fiber surjective.
* `CMDP.isValueOf_comp`: values of related policies agree.
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable {M N : CMDP.{u}} {γ : ℝ}

/-- **Comparison.** If `v` is optimal for `M` and `W` is a super-solution, meaning that no
action looks ahead to more than `W` at its own state, then `v ≤ W`. -/
theorem optimal_le_of_supersolution [Finite M.S] (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v W : M.S → ℝ}
    (hv : M.IsOptimalValue γ v) (hW : ∀ a, M.qVal γ W a ≤ W (M.state a)) : ∀ s, v s ≤ W s := by
  by_cases hne : Nonempty M.S
  · have := hne
    obtain ⟨s₀, hs₀⟩ := exists_max_real (fun s => v s - W s)
    have step : ∀ s, v s - W s ≤ γ * (v s₀ - W s₀) := fun s => by
      obtain ⟨a, ha, hqa⟩ := (hv s).2
      have h1 := qVal_sub_le (M := M) hγ₀ hs₀ a
      have h2 := hW a
      rw [ha] at h2
      linarith
    intro s
    have h1 := step s₀
    have h2 := hs₀ s
    nlinarith
  · exact fun s => (hne ⟨s⟩).elim

/-- **The optimal value is bounded by the pullback of the target's.** If `m : M ⟶ N` and `v`,
`u` are optimal values of `M`, `N`, then `v(s) ≤ u(f s)`. -/
theorem optimal_le_comp [Finite M.S] (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (m : M ⟶ N) {v : M.S → ℝ}
    {u : N.S → ℝ} (hv : M.IsOptimalValue γ v) (hu : N.IsOptimalValue γ u) :
    ∀ s, v s ≤ u (m.onState s) := by
  refine optimal_le_of_supersolution hγ₀ hγ₁ hv fun a => ?_
  have h := (hu (N.state (m.onAction a))).1 (m.onAction a) rfl
  rw [qVal_map, m.state_comm] at h
  exact h

/-- A morphism is **fiber surjective** when, at each state `s`, it maps the actions of `M` at
`s` onto all actions of `N` at `f s`. This is the condition of an MDP homomorphism with onto
action maps (Ravindran and Barto). -/
def FiberSurjective (m : M ⟶ N) : Prop :=
  ∀ s b, N.state b = m.onState s → ∃ a, M.state a = s ∧ m.onAction a = b

/-- A full subprocess is fiber surjective: it keeps every action of `N` at its states. -/
theorem IsFull.fiberSurjective {m : M ⟶ N} (h : IsFull m) : FiberSurjective m := by
  intro s b hb
  obtain ⟨a, rfl⟩ := h.mem_range ⟨s, hb.symm⟩
  refine ⟨a, h.1.1 ?_, rfl⟩
  rw [← m.state_comm]
  exact hb

/-- **The pullback of an optimal value is optimal for a fiber-surjective morphism.** -/
theorem isOptimalValue_comp {m : M ⟶ N} (hm : FiberSurjective m) {u : N.S → ℝ}
    (hu : N.IsOptimalValue γ u) : M.IsOptimalValue γ (u ∘ m.onState) := by
  intro s
  refine ⟨fun a ha => ?_, ?_⟩
  · have := (hu (m.onState s)).1 (m.onAction a) (by rw [m.state_comm, ha])
    rwa [qVal_map] at this
  · obtain ⟨b, hb, hqb⟩ := (hu (m.onState s)).2
    obtain ⟨a, ha, rfl⟩ := hm s b hb
    exact ⟨a, ha, by rw [← qVal_map]; exact hqb⟩

/-- **A fiber-surjective morphism preserves optimal values.** `v*_M = v*_N ∘ f`. -/
theorem optimal_eq_comp [Finite M.S] (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {m : M ⟶ N}
    (hm : FiberSurjective m) {v : M.S → ℝ} {u : N.S → ℝ} (hv : M.IsOptimalValue γ v)
    (hu : N.IsOptimalValue γ u) : v = u ∘ m.onState :=
  isOptimalValue_unique hγ₀ hγ₁ hv (isOptimalValue_comp hm hu)

/-- **Related policies have related values.** If `g (σ s) = τ (f s)` and `w` is the value of
`τ`, then `w ∘ f` is the value of `σ`. -/
theorem isValueOf_comp (m : M ⟶ N) {σ : M.S → M.A} {τ : N.S → N.A}
    (hστ : ∀ s, m.onAction (σ s) = τ (m.onState s)) {w : N.S → ℝ}
    (hw : N.IsValueOf (γ := γ) τ w) : M.IsValueOf (γ := γ) σ (w ∘ m.onState) := by
  intro s
  change w (m.onState s) = M.qVal γ (w ∘ m.onState) (σ s)
  rw [← qVal_map, hστ s]
  exact hw (m.onState s)

end CMDP

end LeanInterp.CompositionalRL
