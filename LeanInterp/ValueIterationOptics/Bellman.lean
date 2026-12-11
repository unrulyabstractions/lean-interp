import LeanInterp.Common.MDPEpisodic
import LeanInterp.ValueIterationOptics.Optic

/-!
# The Bellman backup is an optic

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Sections 4 and 4.3. A Markov decision process becomes a stochastic optic `λ`, and a policy `π`
becomes another optic. Their composite is the **Bellman backup**, and closing it by a value
function (a costate) gives one step of value improvement.

**The two optics (Section 4, Section 4.3).**

* The **transition optic** `λ : (S × A) ⟶ S`. Forward pass: from `(s, a)` sample the next
  state `s'` and remember `(s, a)` as the residual. Backward pass: `r ↦ U(s, a) + β r`. The
  paper writes `g'(x, a)(r) = U(x, a) + β r`.
* The **policy optic** `policyOptic π : S ⟶ (S × A)` (the paper's `π`). Forward pass:
  from `s` sample `a ∼ π(- | s)` and
  remember `s`. Backward pass: the identity on payoffs (the paper's `p₂`).

The discount `β` is an explicit argument. We write `β` (the paper's letter) for what
`Common.MDP` calls `γ`. Section 4.3 has `β ∈ (0, 1)`. No theorem of this file needs a bound on
`β`, so another part of this library can use `β = 1` on episodes that end.

Main declarations:

* `transKernel`, `policyKernel`: the transition and policy probabilities repackaged as Lean
  probability distributions (`PMF`).
* `transitionOptic`, `policyOptic`, `backupOptic`: `λ`, `π` and `π ; λ`.
* `costate_transitionOptic`: closing `λ` by `V` gives the action value `q(s, a)`.
* `bellmanOperator`: the Bellman operator `V ↦ ∑ₐ π(a | s) (r + β ∑ P V)`, equation (6).
* `costate_backupOptic`: **the Bellman backup is an optic**, `K(π ; λ)(V) = 𝔅_π(V)`.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset Matrix

universe u

variable {S A : Type u} [Fintype S] [Fintype A]

/-! ### The rows of an MDP as distributions -/

/-- **The next-state distribution** `P(- | s, a)` of an MDP as a `PMF`. The MDP stores real
probabilities. The `PMF` stores the same numbers in `[0, ∞]`. -/
noncomputable def transKernel (M : FiniteMDP S A) (s : S) (a : A) : PMF S :=
  PMF.ofFintype (fun s' => ENNReal.ofReal (M.trans s a s')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ => M.trans_nonneg s a s'), M.trans_sum]
    simp)

/-- **The action distribution** `π(- | s)` of a stationary policy as a `PMF`. -/
noncomputable def policyKernel (π : StationaryPolicy S A) (s : S) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (π.prob s a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => π.prob_nonneg s a), π.prob_sum]
    simp)

/-- The expectation under the next-state distribution is the sum `∑ₛ' P(s' | s, a) f(s')`. -/
theorem expectation_transKernel (M : FiniteMDP S A) (s : S) (a : A) (f : S → ℝ) :
    expectation (transKernel M s a) f = ∑ s', M.trans s a s' * f s' := by
  rw [expectation_eq_sum]
  refine sum_congr rfl fun s' _ => ?_
  simp [transKernel, ENNReal.toReal_ofReal (M.trans_nonneg s a s')]

omit [Fintype S] in
/-- The expectation under the action distribution is the sum `∑ₐ π(a | s) f(a)`. -/
theorem expectation_policyKernel (π : StationaryPolicy S A) (s : S) (f : A → ℝ) :
    expectation (policyKernel π s) f = ∑ a, π.prob s a * f a := by
  rw [expectation_eq_sum]
  refine sum_congr rfl fun a _ => ?_
  simp [policyKernel, ENNReal.toReal_ofReal (π.prob_nonneg s a)]

/-! ### The optics of an MDP -/

/-- **The transition optic `λ`** (Sections 4 and 4.3), of type `S × A ⟶ S` with discount `β`.
The forward pass samples the next state and remembers the state-action pair. The backward pass
sends the future payoff `r` to `U(s, a) + β r`. -/
noncomputable def transitionOptic (M : FiniteMDP S A) (β : ℝ) : StochOptic (S × A) S where
  Residual := S × A
  finite_residual := inferInstance
  forward := DStoch.ofKernel fun sa => (transKernel M sa.1 sa.2).map fun s' => (sa, s')
  backward := fun sa => ⟨M.reward sa.1 sa.2, β⟩

/-- **The policy optic `π`** (Section 4), of type `S ⟶ S × A`. The forward pass samples an
action from the policy and remembers the state. The backward pass is the identity on payoffs. -/
noncomputable def policyOptic (π : StationaryPolicy S A) : StochOptic S (S × A) where
  Residual := S
  finite_residual := inferInstance
  forward := DStoch.ofKernel fun s => (policyKernel π s).map fun a => (s, (s, a))
  backward := fun _ => RealAffine.id

/-- **The Bellman backup optic** `π ; λ : S ⟶ S` (Section 4.3): choose an action by the policy,
then take the transition. -/
noncomputable def backupOptic (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ) :
    StochOptic S S :=
  (policyOptic π).comp (transitionOptic M β)

/-- **Closing the transition optic by `V` gives the action value** `q(s, a) = U(s, a) + β ∑ P V`
(the paper's `(λ # V)(x, a)`, equation (4)). -/
theorem costate_transitionOptic (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) (s : S) (a : A) :
    (transitionOptic M β).costate V (s, a)
      = M.reward s a + β * ∑ s', M.trans s a s' * V s' := by
  simp only [StochOptic.costate, transitionOptic, DStoch.ofKernel_apply]
  rw [expectation_map]
  change expectation _ (fun s' => (RealAffine.mk (M.reward s a) β).apply (V s')) = _
  rw [RealAffine.expectation_apply, expectation_transKernel]
  rfl

/-- **Closing the policy optic by `q` averages `q` over the policy's action**
(the paper's `(π # q)(x) = ∑ₐ π(a | x) q(x, a)`). -/
theorem costate_policyOptic (π : StationaryPolicy S A) (q : S × A → ℝ) (s : S) :
    (policyOptic π).costate q s = ∑ a, π.prob s a * q (s, a) := by
  simp only [StochOptic.costate, policyOptic, DStoch.ofKernel_apply]
  rw [expectation_map]
  change expectation _ (fun a => (RealAffine.id).apply (q (s, a))) = _
  simp only [RealAffine.id_apply]
  rw [expectation_policyKernel]

/-! ### The Bellman operator and the backup optic -/

/-- **The Bellman operator of a policy** (equation (6) of the paper):
`(𝔅_π V)(s) = ∑ₐ π(a | s) (U(s, a) + β ∑ₛ' P(s' | s, a) V(s'))`. -/
def bellmanOperator (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ) (V : S → ℝ) :
    S → ℝ :=
  fun s => ∑ a, π.prob s a * (M.reward s a + β * ∑ s', M.trans s a s' * V s')

/-- **The Bellman backup is an optic** (Sections 4 and 4.3 of the first paper; Section 5 of
Hedges and Rodríguez Sakamoto, *Reinforcement Learning in Categorical Cybernetics*, writes it as
`𝔅_π = K(ℓ_π)`). Closing the optic `π ; λ` by a value function `V` gives exactly the Bellman
operator of the policy applied to `V`. -/
theorem costate_backupOptic (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ)
    (V : S → ℝ) : (backupOptic M π β).costate V = bellmanOperator M π β V := by
  funext s
  rw [backupOptic, StochOptic.costate_comp (policyOptic π) (transitionOptic M β) V,
    costate_policyOptic]
  exact sum_congr rfl fun a _ => by rw [costate_transitionOptic]

section KernelForm

variable [DecidableEq S]

omit [DecidableEq S] in
/-- **The Bellman operator in kernel form**: `𝔅_π V = r_π + β K_π V`, with `K_π` the state
transition matrix under `π` (`M.stateKernel π`; not the functor `K`) and
`r_π` the expected reward of `Common.MDP`. So the optic computes the same affine
map as the shared MDP library. -/
theorem bellmanOperator_eq_kernel_form (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ)
    (V : S → ℝ) (s : S) :
    bellmanOperator M π β V s = M.stateReward π s + β * (M.stateKernel π *ᵥ V) s := by
  rw [FiniteMDP.stateKernel_mulVec, FiniteMDP.stateReward, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- **The value function of `Common.MDP` is a fixed point of the Bellman operator**, with the
MDP's own discount. -/
theorem bellmanOperator_value (M : FiniteMDP S A) (π : StationaryPolicy S A) :
    bellmanOperator M π M.discount (M.value π) = M.value π := by
  funext s
  exact (M.value_eq_sum_qValue π s).symm

end KernelForm

end LeanInterp.ValueIterationOptics
