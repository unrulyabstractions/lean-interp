import LeanInterp.CompositionalRL.Embedding
import LeanInterp.CompositionalRL.MorphismValue
import LeanInterp.ValueIterationOptics.OptimalValue

/-!
# Bridge: values along a morphism of MDPs

Connects `LeanInterp/CompositionalRL/` (the paper's category of MDPs, Bakirtzis, Savvas, Topcu,
arXiv 2208.13687) to `LeanInterp/ValueIterationOptics/` (the Bellman optimality operator and
`optimalValue`) and to `Common/MDP.lean` (`FiniteMDP.value`).

The paper does not say what a morphism does to values. We prove three facts for a morphism
`φ = (f, h)` of finite MDPs with equal discount (`FiniteMDP.Morphism`).

1. **Optimal values are bounded.** `optimalValue M₁ s ≤ optimalValue M₂ (f s)`.
2. **They agree for a fiber-onto morphism.** If each `h s` is onto, then
   `optimalValue M₁ = optimalValue M₂ ∘ f`.
3. **Related policies have equal values.** If `π₂(b | f s)` is the total weight that `π₁(- | s)`
   puts on `h s ⁻¹ b`, then `V^{π₁}(s) = V^{π₂}(f s)`.

The first two go through one link: `optimalValue M` is an optimal value function in the sense of
`CMDP.IsOptimalValue` for the embedding `M.toCMDP`.
-/

open Finset CategoryTheory

universe u

namespace LeanInterp

open CompositionalRL ValueIterationOptics

variable {S A : Type u} [Fintype S] [Fintype A]

/-- The look-ahead value in the paper's MDP is the `actionValue` of `ValueIterationOptics`. -/
theorem qVal_toCMDP (M : FiniteMDP S A) (V : S → ℝ) (s : S) (a : A) :
    M.toCMDP.qVal M.discount V (s, a) = actionValue M M.discount V s a := by
  unfold CMDP.qVal actionValue
  rw [FinDist.expect_fintype]
  rfl

/-- **The optimal value of `ValueIterationOptics` is optimal in the paper's sense.** -/
theorem optimalValue_isOptimalValue [Nonempty A] (M : FiniteMDP S A) :
    M.toCMDP.IsOptimalValue M.discount (optimalValue M) := by
  intro s
  have hfix := congrFun (optimalityOperator_optimalValue M) s
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨s₀, a₀⟩ := a
    change s₀ = s at ha
    subst ha
    rw [qVal_toCMDP]
    exact (actionValue_le_optimalityOperator M M.discount _ s₀ a₀).trans hfix.le
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
      (actionValue M M.discount (optimalValue M) s)
    refine ⟨(s, a), rfl, ?_⟩
    rw [qVal_toCMDP, ← ha]
    exact hfix

variable [Nonempty A] {S₂ A₂ : Type u} [Fintype S₂] [Fintype A₂] [Nonempty A₂]
  [DecidableEq S₂] {M₁ : FiniteMDP S A} {M₂ : FiniteMDP S₂ A₂}

/-- **Optimal values are bounded along a morphism.** The agent in `M₁` has fewer options than
the agent in `M₂`, so its optimal value is no larger. -/
theorem FiniteMDP.Morphism.optimalValue_le (φ : FiniteMDP.Morphism M₁ M₂) (s : S) :
    optimalValue M₁ s ≤ optimalValue M₂ (φ.onState s) := by
  have h2 := optimalValue_isOptimalValue M₂
  rw [φ.discount_eq] at h2
  exact CMDP.optimal_le_comp M₁.discount_nonneg M₁.discount_lt_one φ.toHom
    (optimalValue_isOptimalValue M₁) h2 s

/-- **Optimal values agree along a morphism that is onto on actions.** -/
theorem FiniteMDP.Morphism.optimalValue_eq (φ : FiniteMDP.Morphism M₁ M₂)
    (hφ : ∀ s b, ∃ a, φ.onAction s a = b) :
    optimalValue M₁ = optimalValue M₂ ∘ φ.onState := by
  have h2 := optimalValue_isOptimalValue M₂
  rw [φ.discount_eq] at h2
  refine CMDP.optimal_eq_comp M₁.discount_nonneg M₁.discount_lt_one (m := φ.toHom) ?_
    (optimalValue_isOptimalValue M₁) h2
  rintro s ⟨t, b⟩ hb
  change t = φ.onState s at hb
  subst hb
  obtain ⟨a, rfl⟩ := hφ s b
  exact ⟨(s, a), rfl, rfl⟩

omit [Nonempty A] [Nonempty A₂] in
/-- **Related policies have equal values.** Let `π₂(b | f s)` be the weight that `π₁(- | s)` puts
on the actions `a` with `h s a = b`. Then `V^{π₁}(s) = V^{π₂}(f s)`: the morphism preserves what
a policy earns. -/
theorem FiniteMDP.Morphism.value_eq [DecidableEq S] [DecidableEq A₂] (φ : FiniteMDP.Morphism M₁ M₂)
    (π₁ : StationaryPolicy S A) (π₂ : StationaryPolicy S₂ A₂)
    (hπ : ∀ s b, π₂.prob (φ.onState s) b = ∑ a with φ.onAction s a = b, π₁.prob s a) (s : S) :
    M₂.value π₂ (φ.onState s) = M₁.value π₁ s := by
  classical
  have hq : ∀ s a, M₂.qValue π₂ (φ.onState s) (φ.onAction s a)
      = M₁.reward s a + M₁.discount * ∑ s', M₁.trans s a s' * M₂.value π₂ (φ.onState s') := by
    intro s a
    unfold FiniteMDP.qValue
    rw [φ.reward_comm, φ.discount_eq]
    congr 2
    calc ∑ t, M₂.trans (φ.onState s) (φ.onAction s a) t * M₂.value π₂ t
        = ∑ t, (∑ s' with φ.onState s' = t, M₁.trans s a s') * M₂.value π₂ t := by
          simp only [← φ.trans_comm]
      _ = ∑ t, ∑ s' with φ.onState s' = t, M₁.trans s a s' * M₂.value π₂ (φ.onState s') := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s' hs' => by rw [(Finset.mem_filter.1 hs').2]
      _ = ∑ s', M₁.trans s a s' * M₂.value π₂ (φ.onState s') :=
          Finset.sum_fiberwise Finset.univ φ.onState _
  refine M₁.eq_value_of_bellman π₁ (w := fun s => M₂.value π₂ (φ.onState s)) (fun s => ?_) s
  simp only [← hq]
  rw [M₂.value_eq_sum_qValue π₂ (φ.onState s)]
  calc ∑ b, π₂.prob (φ.onState s) b * M₂.qValue π₂ (φ.onState s) b
      = ∑ b, ∑ a with φ.onAction s a = b, π₁.prob s a * M₂.qValue π₂ (φ.onState s) b := by
        simp only [hπ, Finset.sum_mul]
    _ = ∑ b, ∑ a with φ.onAction s a = b,
          π₁.prob s a * M₂.qValue π₂ (φ.onState s) (φ.onAction s a) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => by
          rw [(Finset.mem_filter.1 ha).2]
    _ = ∑ a, π₁.prob s a * M₂.qValue π₂ (φ.onState s) (φ.onAction s a) :=
        Finset.sum_fiberwise Finset.univ (φ.onAction s) _

end LeanInterp
