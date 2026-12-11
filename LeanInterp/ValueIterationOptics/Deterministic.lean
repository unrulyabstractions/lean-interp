import LeanInterp.ValueIterationOptics.ValueIteration
import LeanInterp.ValueIterationOptics.Lens

/-!
# The deterministic case: value improvement as a lens

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Section 4.1. In a deterministic decision process the transition is a function `f : X × A → X`
and the optics of `Set` are concrete lenses. The transition lens is `λ = (g, g')` with
`g(x, a) = f(x, a)` (after remembering `(x, a)`) and `g'(x, a, r) = U(x, a) + β r`. The policy
lens is `π = (x ↦ (x, π x), p₂)`. Value improvement `V ↦ π ; λ ; V` gives
`V'(x) = U(x, π x) + β V(f(x, π x))`, equation (2).

This file builds those two lenses and shows that the stochastic optic of `Bellman.lean` extends
them: for an MDP whose transitions are point masses, closing the stochastic backup gives the
same function as closing the lens backup.

Main declarations:

* `transitionLens`, `policyLens`: the lenses of Section 4.1.
* `costate_backupLens`: value improvement, equation (2).
* `deterministicPolicy`: a function `S → A` as a stationary policy.
* `costate_backupOptic_deterministic`: **the stochastic optic agrees with the lens** on a
  deterministic MDP.
* `chain_lens_agrees`: the two-state example, where both sides are computed.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset

universe u

variable {S A : Type u} [Fintype S] [Fintype A]

/-- **The transition lens of a deterministic process** (Section 4.1). The forward pass sends
`(x, a)` to the next state `f(x, a)`. The backward pass sends the future payoff `r` to
`U(x, a) + β r`. -/
def transitionLens (f : S → A → S) (U : S → A → ℝ) (β : ℝ) : Lens (S × A) ℝ S ℝ where
  get := fun sa => f sa.1 sa.2
  put := fun sa r => U sa.1 sa.2 + β * r

/-- **The policy lens** of a deterministic policy `p : S → A` (Section 4): the forward pass sends
`s` to `(s, p s)` and the backward pass is the identity on payoffs. -/
def policyLens (p : S → A) : Lens S ℝ (S × A) ℝ where
  get := fun s => (s, p s)
  put := fun _ r => r

omit [Fintype S] [Fintype A] in
/-- **Value improvement as a lens** (Section 4.1, equation (2)): closing `π ; λ` by `V` gives
`V'(x) = U(x, π x) + β V(f(x, π x))`. -/
theorem costate_backupLens (f : S → A → S) (U : S → A → ℝ) (β : ℝ) (p : S → A) (V : S → ℝ) :
    ((policyLens p).comp (transitionLens f U β)).costate V
      = fun s => U s (p s) + β * V (f s (p s)) := rfl

/-- **A function `S → A` as a stationary policy** that puts all its weight on `p s` in state `s`. -/
noncomputable def deterministicPolicy [DecidableEq A] (p : S → A) : StationaryPolicy S A where
  prob s a := if p s = a then 1 else 0
  prob_nonneg s a := by split_ifs <;> norm_num
  prob_sum s := by simp

/-- **The stochastic optic extends the lens** (Section 4.1 inside Section 4.3). If the
transitions of `M` are point masses at `f`, the Bellman backup of the deterministic policy `p`,
closed by `V`, is the lens value improvement with `U = M.reward`. -/
theorem costate_backupOptic_deterministic [DecidableEq A] [DecidableEq S] (M : FiniteMDP S A)
    (f : S → A → S) (hf : ∀ s a s', M.trans s a s' = if s' = f s a then 1 else 0) (β : ℝ)
    (p : S → A) (V : S → ℝ) :
    (backupOptic M (deterministicPolicy p) β).costate V
      = ((policyLens p).comp (transitionLens f M.reward β)).costate V := by
  rw [costate_backupOptic]
  funext s
  simp [bellmanOperator, deterministicPolicy, hf, costate_backupLens]

/-- **Sanity: the two-state chain is deterministic.** On `chainMDP`, whose next state is the
action, the stochastic backup of `switchPolicy` and the lens backup agree on every value
function. The backup is not trivial: from the zero guess it gives `(0, 1)`
(`chain_backup_zero`). -/
theorem chain_lens_agrees (V : Fin 2 → ℝ) :
    (backupOptic chainMDP switchPolicy chainMDP.discount).costate V
      = ((policyLens fun s : Fin 2 => 1 - s).comp
          (transitionLens (fun _ a => a) chainMDP.reward chainMDP.discount)).costate V := by
  have hpol : switchPolicy = deterministicPolicy fun s : Fin 2 => 1 - s := by
    unfold switchPolicy deterministicPolicy
    congr 1
    funext s a
    simp [eq_comm]
  rw [hpol]
  exact costate_backupOptic_deterministic chainMDP (fun _ a => a)
    (fun s a s' => by simp [chainMDP]) _ _ V

end LeanInterp.ValueIterationOptics
