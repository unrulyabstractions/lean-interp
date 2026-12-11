import LeanInterp.Bridges.ExternalTorchLean
import LeanInterp.ValueIterationOptics.OptimalValue

/-!
# Bridge: the value-iteration optics compute TorchLean's Bellman operators

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Sections 2.2, 4 and 4.3, against TorchLean's `RL.MDP` (arXiv 2602.22631, ported in
`External/TorchLean/MDP.lean`).

**The idea.** The paper builds value iteration out of optics. Closing the optic `π ; λ` by a
value guess `V` performs one Bellman backup. TorchLean writes the same backups directly as
functions: `actionValue`, `bellmanPolicy` for a deterministic policy, and `bellmanMax`. This
file checks that the two agree, operator by operator, for every finite MDP and every discount
`β`. So the `n`-fold optic composites close to TorchLean's `n`-fold iterates.

**Where they differ.** TorchLean has **terminal pairs**: a pair `(s, a)` with
`terminated s a = true` pays its reward and ignores the future. A finite MDP has none
(`terminal_not_finite` in `ExternalTorchLean.lean`). The file
`ValueIterationOpticsTorchLeanTerminal.lean` shows that the optics still capture terminal
pairs once the backward slope at a terminal pair is `0`.

**The discount.** The optics take the discount `β` as an argument. A finite MDP of `Common.MDP`
requires `β < 1`, but the optic does not. To compare at any `β` we read a finite MDP as a
TorchLean MDP with discount `β` (`FiniteMDP.toTorchAt`). At `β = M.discount` this is the
existing `FiniteMDP.toTorch`.

Main declarations:

* `FiniteMDP.toTorchAt`: a finite MDP as a TorchLean MDP with a chosen discount.
* `costate_transitionOptic_eq_torch`: closing `λ` by `V` is TorchLean's `actionValue`.
* `costate_backupOptic_eq_bellmanPolicy`: closing `π ; λ` for a deterministic policy is
  TorchLean's `bellmanPolicy`.
* `optimalityOperator_eq_bellmanMax`: the optimality operator is TorchLean's `bellmanMax`.
* `costate_pow_backupOptic_eq_iterate`, `costate_greedyChain_eq_iterate`: **the `n`-fold optic
  composites close to TorchLean's `n`-fold iterates**.
* `tendsto_iterate_bellmanPolicy`, `tendsto_iterate_bellmanMax`: so TorchLean's iterates converge
  to `V^p` and to `V*`.
* `chain_torch_iterate`: the two-state chain, where both sides are computed.
-/

namespace LeanInterp.Bridges

open LeanInterp LeanInterp.External.TorchLean LeanInterp.ValueIterationOptics Finset Filter

universe u

variable {S A : Type u} [Fintype S] [Fintype A]

/-! ### Reading a finite MDP at any discount -/

/-- **A finite MDP as a TorchLean MDP with discount `β`.** The rows and rewards are those of `M`,
no pair is terminal, and the discount is `β`. -/
def _root_.LeanInterp.FiniteMDP.toTorchAt (M : FiniteMDP S A) (β : ℝ) : TorchMDP S A :=
  { M.toTorch with discount := β }

/-- At the MDP's own discount this is `FiniteMDP.toTorch` of `ExternalTorchLean.lean`. -/
theorem toTorchAt_discount (M : FiniteMDP S A) : M.toTorchAt M.discount = M.toTorch := rfl

omit [Fintype S] in
/-- **`pointPolicy` of `ExternalTorchLean.lean` is `deterministicPolicy` of the optics.** Both put
all the weight on `p s` in state `s`. -/
theorem pointPolicy_eq_deterministicPolicy [DecidableEq A] (p : S → A) :
    pointPolicy p = deterministicPolicy p := rfl

/-! ### The one-step operators agree -/

/-- **The look-ahead values agree** (the paper's `(λ # V)(s, a)`, equation (4)). The optics'
`actionValue` is TorchLean's `actionValue` of the MDP read at the same discount. -/
theorem actionValue_eq_torch (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) (s : S) (a : A) :
    actionValue M β V s a = (M.toTorchAt β).actionValue V s a := by
  simp [actionValue, TorchMDP.actionValue, TorchMDP.expectedNextValue, discountedBackup,
    FiniteMDP.toTorchAt, FiniteMDP.toTorch]

/-- **Closing the transition optic `λ` by `V` is TorchLean's `actionValue`.** -/
theorem costate_transitionOptic_eq_torch (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) (s : S)
    (a : A) : (transitionOptic M β).costate V (s, a) = (M.toTorchAt β).actionValue V s a := by
  rw [costate_transitionOptic, ← actionValue_eq_torch]
  rfl

/-- **The Bellman operator of a deterministic policy is TorchLean's `bellmanPolicy`.** -/
theorem bellmanOperator_eq_bellmanPolicy [DecidableEq A] (M : FiniteMDP S A) (β : ℝ)
    (p : S → A) (V : S → ℝ) :
    bellmanOperator M (deterministicPolicy p) β V = (M.toTorchAt β).bellmanPolicy p V := by
  funext s
  have pick : bellmanOperator M (deterministicPolicy p) β V s
      = ∑ a, (if p s = a then 1 else 0) * actionValue M β V s a := rfl
  rw [pick, TorchMDP.bellmanPolicy, ← actionValue_eq_torch]
  simp

/-- **Closing the backup optic `π ; λ` of a deterministic policy by `V` is TorchLean's
`bellmanPolicy`** (Section 4.3, equation (6), against `RL.MDP.bellmanPolicy`). -/
theorem costate_backupOptic_eq_bellmanPolicy [DecidableEq A] (M : FiniteMDP S A) (β : ℝ)
    (p : S → A) (V : S → ℝ) :
    (backupOptic M (deterministicPolicy p) β).costate V = (M.toTorchAt β).bellmanPolicy p V := by
  rw [costate_backupOptic, bellmanOperator_eq_bellmanPolicy]

/-- **The Bellman optimality operator is TorchLean's `bellmanMax`** (Section 2.2, equation (5),
against `RL.MDP.bellmanMax`). -/
theorem optimalityOperator_eq_bellmanMax [Nonempty A] (M : FiniteMDP S A) (β : ℝ) :
    optimalityOperator M β = (M.toTorchAt β).bellmanMax := by
  funext V s
  exact congrArg (sup' univ univ_nonempty) (funext (actionValue_eq_torch M β V s))

/-! ### The composites close to TorchLean's iterates -/

/-- **Value iteration as optic composition is TorchLean's iterated `bellmanPolicy`.** Closing
the `n`-fold composite of the backup optic of a deterministic policy by `V₀` gives `n`
applications of TorchLean's `bellmanPolicy`. -/
theorem costate_pow_backupOptic_eq_iterate [DecidableEq A] (M : FiniteMDP S A) (β : ℝ)
    (p : S → A) (n : ℕ) (V₀ : S → ℝ) :
    ((backupOptic M (deterministicPolicy p) β).pow n).costate V₀
      = ((M.toTorchAt β).bellmanPolicy p)^[n] V₀ := by
  rw [StochOptic.costate_pow]
  congr 1
  funext V
  exact costate_backupOptic_eq_bellmanPolicy M β p V

/-- **Value iteration with policy improvement is TorchLean's iterated `bellmanMax`.** Closing the
composite of greedy backups by `V₀` gives `n` applications of TorchLean's `bellmanMax`. -/
theorem costate_greedyChain_eq_iterate [Nonempty A] [DecidableEq A] (M : FiniteMDP S A) (β : ℝ)
    (V₀ : S → ℝ) (n : ℕ) :
    (greedyChain M β V₀ n).costate V₀ = ((M.toTorchAt β).bellmanMax)^[n] V₀ := by
  rw [costate_greedyChain, optimalityOperator_eq_bellmanMax]

/-- **TorchLean's iterated `bellmanPolicy` converges to `V^p`.** At the MDP's own discount, the
iterates from any `V₀` tend to the value of `Common.MDP` of the deterministic policy `p`. The
proof reads the iterates as optic composites (`tendsto_valueIteration`). -/
theorem tendsto_iterate_bellmanPolicy [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (p : S → A) (V₀ : S → ℝ) (s : S) :
    Tendsto (fun n => (M.toTorch.bellmanPolicy p)^[n] V₀ s) atTop
      (nhds (M.value (pointPolicy p) s)) := by
  have h := tendsto_valueIteration M (deterministicPolicy p) V₀ s
  simp only [valueIterationOptic, costate_pow_backupOptic_eq_iterate, toTorchAt_discount] at h
  exact h

/-- **TorchLean's iterated `bellmanMax` converges to the optimal value `V*`.** At the MDP's own
discount, the iterates from any `V₀` tend to `optimalValue M`. The proof reads them as the greedy
optic composite (`tendsto_greedyChain`). -/
theorem tendsto_iterate_bellmanMax [Nonempty A] (M : FiniteMDP S A) (V₀ : S → ℝ) (s : S) :
    Tendsto (fun n => (M.toTorch.bellmanMax)^[n] V₀ s) atTop (nhds (optimalValue M s)) := by
  classical
  have h := tendsto_greedyChain M V₀ s
  simp only [costate_greedyChain_eq_iterate, toTorchAt_discount] at h
  exact h

/-! ### A concrete example -/

/-- `switchPolicy` of `Common.MDP` is the deterministic policy `s ↦ 1 - s`. -/
theorem switchPolicy_eq_deterministic :
    switchPolicy = deterministicPolicy fun s : Fin 2 => 1 - s := by
  unfold switchPolicy deterministicPolicy
  congr 1
  funext s a
  simp [eq_comm]

/-- **Sanity: the two-state chain.** On `chainMDP` under `switchPolicy`, the value-iteration
optic closes to TorchLean's iterated `bellmanPolicy`, one round from `0` gives `(0, 1)`, and the
iterates converge to `(2/3, 4/3)`. The example has non-constant values, so the agreement is not
an agreement between trivial functions. -/
theorem chain_torch_iterate :
    (∀ n, (valueIterationOptic chainMDP switchPolicy n).costate 0
      = (chainMDP.toTorch.bellmanPolicy fun s => 1 - s)^[n] 0) ∧
    (chainMDP.toTorch.bellmanPolicy (fun s => 1 - s) 0 = fun s => if s = 1 then 1 else 0) ∧
    ∀ s, Tendsto (fun n => (chainMDP.toTorch.bellmanPolicy fun s => 1 - s)^[n] 0 s) atTop
      (nhds (if s = 1 then 4 / 3 else 2 / 3)) := by
  refine ⟨fun n => ?_, ?_, fun s => ?_⟩
  · rw [valueIterationOptic, switchPolicy_eq_deterministic, costate_pow_backupOptic_eq_iterate,
      toTorchAt_discount]
  · funext s
    fin_cases s <;> simp [TorchMDP.bellmanPolicy, TorchMDP.actionValue,
      TorchMDP.expectedNextValue, discountedBackup, FiniteMDP.toTorch, chainMDP]
  · rw [← chainMDP_value, switchPolicy_eq_deterministic, ← pointPolicy_eq_deterministicPolicy]
    exact tendsto_iterate_bellmanPolicy chainMDP _ 0 s

end LeanInterp.Bridges
