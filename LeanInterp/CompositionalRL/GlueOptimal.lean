import LeanInterp.CompositionalRL.PushoutProps
import LeanInterp.CompositionalRL.Value

/-!
# Optimal values of a glued MDP (the induction step of Theorem 25)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Theorem 25 and its proof.

Glue `M` and `M'` along `N`. Assume the step is **forward-moving**: `N` is a full subprocess of
`M` and a subprocess of `M'`. The paper's proof says that "the optimal values of `C[i,n]` and
`C[i+1,n]` coincide on the state space of the latter, as successor states in `C[i+1,n]` are
states in `C[i+1,n]`". This is true because `M'` is a full subprocess of the glued MDP
(`glueInr_isFull`): no action of the glued MDP leaves `M'` once it is there.

So the continuation `M'` can be solved first. Then `M` is solved on its own, with the values
that the continuation gives to the exit states `N` used as a boundary condition. The two
solutions glue to an optimal value of the glued MDP. A policy that follows the optimal action of
`M'` on `M'` and the boundary-optimal action of `M` elsewhere is optimal on the glued MDP.

Main declarations:

* `CMDP.descV`: glue a value function on `M` and one on `M'` that agree on `N`.
* `CMDP.glue_bellmanAt_inr`: Bellman optimality on `M'` transfers to the glued MDP.
* `CMDP.glue_bellmanAt_inl`: Bellman optimality of `M` off `N` transfers to the glued MDP.
* `CMDP.glue_isOptimalValue`: **the glued value is optimal.**
* `CMDP.glue_solved`: **a policy assembled from the two components is optimal.**
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable {N M M' : CMDP.{u}} {m₁ : N ⟶ M} {m₂ : N ⟶ M'} {γ : ℝ}

/-- **Gluing value functions.** A value `w` on `M` and a value `v'` on `M'` that agree on `N`
give a value on `M ∪_N M'`. -/
def descV (w : M.S → ℝ) (v' : M'.S → ℝ) (h : ∀ l, w (m₁.onState l) = v' (m₂.onState l)) :
    GlueS m₁ m₂ → ℝ :=
  SetPushout.desc w v' h

/-- On `M'`, the glued value is `v'`. -/
theorem descV_inr_comp {w : M.S → ℝ} {v' : M'.S → ℝ}
    (h : ∀ l, w (m₁.onState l) = v' (m₂.onState l)) :
    descV w v' h ∘ (glueInr m₁ m₂).onState = v' := rfl

/-- On `M`, the glued value is `w`. -/
theorem descV_inl_comp {w : M.S → ℝ} {v' : M'.S → ℝ}
    (h : ∀ l, w (m₁.onState l) = v' (m₂.onState l)) :
    descV w v' h ∘ (glueInl m₁ m₂).onState = w := rfl

/-- **Bellman optimality on the continuation `M'` transfers to the glued MDP.** This uses that
`M'` is a full subprocess of the glued MDP: every action of the glued MDP at a state of `M'`
comes from `M'`. -/
theorem glue_bellmanAt_inr (h₁ : IsFull m₁) (h₂ : IsSubprocess m₂) {w : M.S → ℝ} {v' : M'.S → ℝ}
    (h : ∀ l, w (m₁.onState l) = v' (m₂.onState l)) {s' : M'.S}
    (hs : M'.BellmanAt γ v' s') :
    (glue m₁ m₂).BellmanAt γ (descV w v' h) ((glueInr m₁ m₂).onState s') := by
  have hfull := glueInr_isFull h₁ h₂
  have hinj := glueInr_isSubprocess (m₂ := m₂) h₁.1
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨a', rfl⟩ := hfull.mem_range ⟨s', ha.symm⟩
    have hst : M'.state a' = s' := hinj.1 ((glueInr m₁ m₂).state_comm a' ▸ ha)
    have := qVal_map (γ := γ) (glueInr m₁ m₂) (descV w v' h) a'
    rw [this]
    exact hs.1 a' hst
  · obtain ⟨a', hst, hq⟩ := hs.2
    refine ⟨(glueInr m₁ m₂).onAction a', ?_, ?_⟩
    · rw [(glueInr m₁ m₂).state_comm, hst]
    · rw [qVal_map (γ := γ) (glueInr m₁ m₂) (descV w v' h) a']
      exact hq

/-- **Bellman optimality of `M` off the exit states transfers to the glued MDP.** An action of
the glued MDP at a state of `M` that is not an exit state comes from `M`. -/
theorem glue_bellmanAt_inl (h₂ : IsSubprocess m₂) {w : M.S → ℝ} {v' : M'.S → ℝ}
    (h : ∀ l, w (m₁.onState l) = v' (m₂.onState l)) {s : M.S}
    (hnot : s ∉ Set.range m₁.onState) (hs : M.BellmanAt γ w s) :
    (glue m₁ m₂).BellmanAt γ (descV w v' h) ((glueInl m₁ m₂).onState s) := by
  have hinj := glueInl_isSubprocess (m₁ := m₁) h₂
  refine ⟨fun a ha => ?_, ?_⟩
  · induction a using SetPushout.ind with
    | hl a =>
      have hst : M.state a = s := hinj.1 ((glueInl m₁ m₂).state_comm a ▸ ha)
      have := qVal_map (γ := γ) (glueInl m₁ m₂) (descV w v' h) a
      change (glue m₁ m₂).qVal γ (descV w v' h) ((glueInl m₁ m₂).onAction a) ≤ _
      rw [this]
      exact hs.1 a hst
    | hr a' =>
      exfalso
      have hst : (glueInr m₁ m₂).onState (M'.state a') = (glueInl m₁ m₂).onState s :=
        ((glueInr m₁ m₂).state_comm a').symm.trans ha
      obtain ⟨l, hl, -⟩ := (glue_inl_state_eq_inr_iff h₂ s (M'.state a')).1 hst.symm
      exact hnot ⟨l, hl.symm⟩
  · obtain ⟨a, hst, hq⟩ := hs.2
    refine ⟨(glueInl m₁ m₂).onAction a, ?_, ?_⟩
    · rw [(glueInl m₁ m₂).state_comm, hst]
    · rw [qVal_map (γ := γ) (glueInl m₁ m₂) (descV w v' h) a]
      exact hq

/-- **The glued value is optimal.** Suppose the step is forward-moving. If `v'` is an optimal
value of the continuation `M'`, and `w` is optimal for `M` outside the exit states, with the
exit values of `v'`, then the glued value is an optimal value of `M ∪_N M'`. -/
theorem glue_isOptimalValue (h₁ : IsFull m₁) (h₂ : IsSubprocess m₂) {w : M.S → ℝ}
    {v' : M'.S → ℝ} (h : ∀ l, w (m₁.onState l) = v' (m₂.onState l))
    (hv' : M'.IsOptimalValue γ v') (hw : M.IsOptimalOff γ (Set.range m₁.onState) w) :
    (glue m₁ m₂).IsOptimalValue γ (descV w v' h) := by
  intro x
  induction x using SetPushout.ind with
  | hl s =>
    by_cases hs : s ∈ Set.range m₁.onState
    · obtain ⟨l, rfl⟩ := hs
      have : (glueInl m₁ m₂).onState (m₁.onState l) = (glueInr m₁ m₂).onState (m₂.onState l) :=
        SetPushout.glue _ _ l
      change (glue m₁ m₂).BellmanAt γ (descV w v' h) ((glueInl m₁ m₂).onState (m₁.onState l))
      rw [this]
      exact glue_bellmanAt_inr h₁ h₂ h (hv' _)
    · exact glue_bellmanAt_inl h₂ h hs (hw s hs)
  | hr s' => exact glue_bellmanAt_inr h₁ h₂ h (hv' s')

/-- **A policy assembled from the two components is optimal.** Let `σ'` be a greedy policy for the
optimal value `v'` of the continuation. Let `σ` be greedy for `w` at every state of `M` outside
the exit states. Any policy `σ_C` of the glued MDP that does what `σ'` does on `M'` and what
`σ` does on the non-exit states of `M` is greedy for the glued value. Together with
`glue_isOptimalValue`, `σ_C` is optimal. -/
theorem glue_solved (h₁ : IsFull m₁) (h₂ : IsSubprocess m₂) {w : M.S → ℝ} {v' : M'.S → ℝ}
    (h : ∀ l, w (m₁.onState l) = v' (m₂.onState l)) (hv' : M'.IsOptimalValue γ v')
    (hw : M.IsOptimalOff γ (Set.range m₁.onState) w) {σ : M.S → M.A} {σ' : M'.S → M'.A}
    (hσ' : ∀ s', M'.qVal γ v' (σ' s') = v' s')
    (hσ : ∀ s, s ∉ Set.range m₁.onState → M.qVal γ w (σ s) = w s)
    {σC : (glue m₁ m₂).S → (glue m₁ m₂).A} (hpol : (glue m₁ m₂).IsPolicy σC)
    (hσC' : ∀ s', σC ((glueInr m₁ m₂).onState s') = (glueInr m₁ m₂).onAction (σ' s'))
    (hσC : ∀ s, s ∉ Set.range m₁.onState →
      σC ((glueInl m₁ m₂).onState s) = (glueInl m₁ m₂).onAction (σ s)) :
    (glue m₁ m₂).Solved γ (descV w v' h) σC := by
  refine ⟨glue_isOptimalValue h₁ h₂ h hv' hw, hpol, fun x => ?_⟩
  have inr_case : ∀ s', (glue m₁ m₂).qVal γ (descV w v' h) (σC ((glueInr m₁ m₂).onState s'))
      = descV w v' h ((glueInr m₁ m₂).onState s') := fun s' => by
    rw [hσC' s', qVal_map (γ := γ) (glueInr m₁ m₂) (descV w v' h) (σ' s')]
    exact hσ' s'
  induction x using SetPushout.ind with
  | hl s =>
    by_cases hs : s ∈ Set.range m₁.onState
    · obtain ⟨l, rfl⟩ := hs
      have : (glueInl m₁ m₂).onState (m₁.onState l) = (glueInr m₁ m₂).onState (m₂.onState l) :=
        SetPushout.glue _ _ l
      change (glue m₁ m₂).qVal γ (descV w v' h) (σC ((glueInl m₁ m₂).onState (m₁.onState l)))
        = descV w v' h ((glueInl m₁ m₂).onState (m₁.onState l))
      rw [this]
      exact inr_case _
    · change (glue m₁ m₂).qVal γ (descV w v' h) (σC ((glueInl m₁ m₂).onState s)) = w s
      rw [hσC s hs, qVal_map (γ := γ) (glueInl m₁ m₂) (descV w v' h) (σ s)]
      exact hσ s hs
  | hr s' => exact inr_case s'

end CMDP

end LeanInterp.CompositionalRL
