import LeanInterp.Bridges.ValueIterationOpticsTorchLean

/-!
# Bridge: TorchLean's terminal pairs as optics with backward slope zero

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Section 4, especially 4.3, against TorchLean's `RL.MDP` (arXiv 2602.22631, ported in
`External/TorchLean/MDP.lean`).

**The problem.** TorchLean marks some state-action pairs as **terminal**. A terminal pair pays
its reward and does not look at the next state: its action value is `r(s, a)`, not
`r(s, a) + β E[V(s')]`, where `β` is TorchLean's `discount`. A finite MDP with positive discount
cannot do this (`terminal_not_finite`). So the optics of `Bellman.lean`, which are built from
finite MDPs, do not cover TorchLean's MDPs with terminal pairs.

**The optics.** An optic has a forward pass and a backward pass. The forward pass is random. It
produces an output and a **residual**, a note it hands to the backward pass. The backward pass
reads the residual and turns a payoff for the output into a payoff for the input. **Closing an
optic by `V`** (Lean: `costate V`) runs the forward pass, applies `V` to the output, feeds that
payoff through the backward map, and takes the expectation. The **transition optic** `λ` moves
from a state-action pair to the next state and pays the reward. The **policy optic** `π` picks an
action. Their composite `π ; λ` runs `π`, then `λ`. Closing it by `V` is one Bellman backup.

**The fix.** In the paper's optics the backward pass is a function from residuals to affine maps
`r ↦ c + w r` (Example 4, `RealAffine`). The transition optic remembers the pair `(s, a)` as its
residual. So it may use a different slope `w` at each pair. We take the slope `0` at a terminal
pair and the discount `β` elsewhere. Then closing the optic by `V` gives exactly TorchLean's
`actionValue`. The forward pass must still be a probability distribution. At a non-terminal
pair we use TorchLean's row, which we assume is a probability vector. At a terminal pair the row
is never read, so we put a point mass at `s` and assume nothing about the row there.

Main declarations:

* `TorchMDP.HasStochasticRows`: the rows of non-terminal pairs are probability vectors.
* `rowKernel`: the next-state distribution of a TorchLean MDP, a point mass at terminal pairs.
* `terminalTransitionOptic`: the transition optic with slope `0` at terminal pairs.
* `costate_terminalTransitionOptic`: **closing it by `V` is TorchLean's `actionValue`**, terminal
  pairs included.
* `costate_pow_terminalBackupOptic`, `costate_terminalGreedyChain`: the `n`-fold composites close
  to TorchLean's iterated `bellmanPolicy` and `bellmanMax`.
* `costate_terminalTransitionOptic_toTorchAt`: on a finite MDP the new optic closes like `λ`.
* `terminalChain_sanity`, `terminalChain_iterate_sanity`: a two-state chain with one terminal
  state, where the slope matters.
-/

namespace LeanInterp.Bridges

open LeanInterp LeanInterp.External.TorchLean LeanInterp.ValueIterationOptics Finset

universe u

variable {S A : Type u} [Fintype S] [Fintype A]

/-- **The rows that are read are probability vectors.** For every non-terminal pair, the row
`transition s a` is nonnegative and sums to `1`. Rows of terminal pairs are unconstrained,
because TorchLean never reads them. -/
structure _root_.LeanInterp.External.TorchLean.TorchMDP.HasStochasticRows (mdp : TorchMDP S A) :
    Prop where
  /-- The row of a non-terminal pair is nonnegative. -/
  nonneg : ∀ s a, mdp.terminated s a = false → ∀ s', 0 ≤ mdp.transition s a s'
  /-- The row of a non-terminal pair sums to `1`. -/
  sum_one : ∀ s a, mdp.terminated s a = false → ∑ s', mdp.transition s a s' = 1

variable (mdp : TorchMDP S A) (hrows : mdp.HasStochasticRows)

/-- **The next-state distribution of a TorchLean MDP.** At a non-terminal pair it is the row
`transition s a`. At a terminal pair it is the point mass at `s`: the episode stops, and the
backward pass will ignore where it lands. -/
noncomputable def rowKernel (s : S) (a : A) : PMF S :=
  if hterm : mdp.terminated s a = true then PMF.pure s
  else PMF.ofFintype (fun s' => ENNReal.ofReal (mdp.transition s a s')) (by
    have hfalse : mdp.terminated s a = false := by simpa using hterm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ => hrows.nonneg s a hfalse s'),
      hrows.sum_one s a hfalse, ENNReal.ofReal_one])

omit [Fintype A] in
/-- At a non-terminal pair, the expectation under `rowKernel` is TorchLean's
`expectedNextValue`, the row-weighted sum. -/
theorem expectation_rowKernel {s : S} {a : A} (hfalse : mdp.terminated s a = false)
    (f : S → ℝ) : expectation (rowKernel mdp hrows s a) f = mdp.expectedNextValue f s a := by
  have hnot : ¬ mdp.terminated s a = true := by simp [hfalse]
  rw [rowKernel, dite_eq_right_of_eq_false (eq_false hnot), expectation_eq_sum]
  refine sum_congr rfl fun s' _ => ?_
  simp [ENNReal.toReal_ofReal (hrows.nonneg s a hfalse s')]

/-- **The transition optic of a TorchLean MDP.** The forward pass samples the next state from
`rowKernel` and remembers the pair `(s, a)`. The backward pass sends the future payoff `r` to
`reward s a + w r`, with slope `w = 0` at a terminal pair and `w = discount` elsewhere. -/
noncomputable def terminalTransitionOptic : StochOptic (S × A) S where
  Residual := S × A
  finite_residual := inferInstance
  forward := DStoch.ofKernel fun sa => (rowKernel mdp hrows sa.1 sa.2).map fun s' => (sa, s')
  backward := fun sa =>
    ⟨mdp.reward sa.1 sa.2, if mdp.terminated sa.1 sa.2 then 0 else mdp.discount⟩

/-- **Closing the terminal-aware transition optic by `V` is TorchLean's `actionValue`**, at every
pair, terminal or not. At a terminal pair the slope `0` drops the future payoff. -/
theorem costate_terminalTransitionOptic (V : S → ℝ) (s : S) (a : A) :
    (terminalTransitionOptic mdp hrows).costate V (s, a) = mdp.actionValue V s a := by
  simp only [StochOptic.costate, terminalTransitionOptic, DStoch.ofKernel_apply]
  rw [expectation_map]
  change expectation _ (fun s' => (RealAffine.mk (mdp.reward s a)
    (if mdp.terminated s a then 0 else mdp.discount)).apply (V s')) = _
  rw [RealAffine.expectation_apply]
  cases hterm : mdp.terminated s a
  · simp [RealAffine.apply, TorchMDP.actionValue, discountedBackup, hterm,
      expectation_rowKernel mdp hrows hterm]
  · simp [RealAffine.apply, TorchMDP.actionValue, discountedBackup, hterm]

/-- **The backup optic of a TorchLean MDP** `π ; λ`: choose an action by the policy, then take the
terminal-aware transition. -/
noncomputable def terminalBackupOptic (π : StationaryPolicy S A) : StochOptic S S :=
  (policyOptic π).comp (terminalTransitionOptic mdp hrows)

/-- Closing the backup optic by `V` averages TorchLean's action values over the policy. -/
theorem costate_terminalBackupOptic (π : StationaryPolicy S A) (V : S → ℝ) (s : S) :
    (terminalBackupOptic mdp hrows π).costate V s = ∑ a, π.prob s a * mdp.actionValue V s a := by
  rw [terminalBackupOptic, StochOptic.costate_comp, costate_policyOptic]
  exact sum_congr rfl fun a _ => by rw [costate_terminalTransitionOptic]

/-- **The backup optic of a deterministic policy closes to TorchLean's `bellmanPolicy`**,
terminal pairs included. -/
theorem costate_terminalBackupOptic_deterministic [DecidableEq A] (p : S → A) (V : S → ℝ) :
    (terminalBackupOptic mdp hrows (deterministicPolicy p)).costate V = mdp.bellmanPolicy p V := by
  funext s
  rw [costate_terminalBackupOptic]
  change ∑ a, (if p s = a then 1 else 0) * mdp.actionValue V s a = _
  simp [TorchMDP.bellmanPolicy]

/-- **Value iteration on a TorchLean MDP is optic composition.** Closing the `n`-fold composite
of the terminal-aware backup optic by `V₀` gives `n` applications of TorchLean's
`bellmanPolicy`. -/
theorem costate_pow_terminalBackupOptic [DecidableEq A] (p : S → A) (n : ℕ) (V₀ : S → ℝ) :
    ((terminalBackupOptic mdp hrows (deterministicPolicy p)).pow n).costate V₀
      = (mdp.bellmanPolicy p)^[n] V₀ := by
  rw [StochOptic.costate_pow]
  congr 1
  funext V
  exact costate_terminalBackupOptic_deterministic mdp hrows p V

/-! ### Policy improvement on a TorchLean MDP -/

section Greedy

variable [Nonempty A] [DecidableEq A]

/-- **A maximizing action** of TorchLean's action values in state `s`. -/
noncomputable def torchGreedyAction (V : S → ℝ) (s : S) : A :=
  Classical.choose (exists_max_image univ (mdp.actionValue V s) univ_nonempty)

omit [DecidableEq A] in
/-- The greedy backup is TorchLean's `bellmanMax`: the greedy action attains the maximum. -/
theorem bellmanPolicy_torchGreedyAction (V : S → ℝ) :
    mdp.bellmanPolicy (torchGreedyAction mdp V) V = mdp.bellmanMax V := by
  funext s
  obtain ⟨_, hmax⟩ := Classical.choose_spec (exists_max_image univ (mdp.actionValue V s)
    (univ_nonempty (α := A)))
  exact le_antisymm (le_sup' (mdp.actionValue V s) (mem_univ _))
    (sup'_le _ _ fun a _ => hmax a (mem_univ a))

/-- **The composite of greedy backups on a TorchLean MDP** (the paper's `… ; π₂ ; λ ; π₁ ; λ`,
each policy greedy for the guess to its right). -/
noncomputable def terminalGreedyChain (V₀ : S → ℝ) : ℕ → StochOptic S S
  | 0 => StochOptic.id
  | n + 1 => (terminalBackupOptic mdp hrows
      (deterministicPolicy (torchGreedyAction mdp ((mdp.bellmanMax)^[n] V₀)))).comp
      (terminalGreedyChain V₀ n)

/-- **Value iteration with policy improvement on a TorchLean MDP is optic composition.** Closing
the greedy composite by `V₀` gives `n` applications of TorchLean's `bellmanMax`, terminal pairs
included. -/
theorem costate_terminalGreedyChain (V₀ : S → ℝ) (n : ℕ) :
    (terminalGreedyChain mdp hrows V₀ n).costate V₀ = (mdp.bellmanMax)^[n] V₀ := by
  induction n with
  | zero => exact StochOptic.costate_id V₀
  | succ n ih =>
    rw [terminalGreedyChain, StochOptic.costate_comp, ih,
      costate_terminalBackupOptic_deterministic, bellmanPolicy_torchGreedyAction,
      Function.iterate_succ_apply']

end Greedy

/-! ### The finite case and an example -/

/-- A finite MDP read at any discount has stochastic rows. -/
theorem hasStochasticRows_toTorchAt (M : FiniteMDP S A) (β : ℝ) :
    (M.toTorchAt β).HasStochasticRows :=
  ⟨fun s a _ s' => M.trans_nonneg s a s', fun s a _ => M.trans_sum s a⟩

/-- **The terminal-aware optic extends `λ`.** On a finite MDP, which has no terminal pairs, it
closes to the same action values as the transition optic of `Bellman.lean`. -/
theorem costate_terminalTransitionOptic_toTorchAt (M : FiniteMDP S A) (β : ℝ) (V : S → ℝ) :
    (terminalTransitionOptic (M.toTorchAt β) (hasStochasticRows_toTorchAt M β)).costate V
      = (transitionOptic M β).costate V := by
  funext sa
  rw [costate_terminalTransitionOptic, costate_transitionOptic_eq_torch]

/-- **A two-state chain with a terminal state.** The rows and rewards of `chainMDP` (the next
state is the action, state `1` pays `1`), discount `1/2`, and every pair at state `1` terminal. -/
noncomputable def terminalChain : TorchMDP (Fin 2) (Fin 2) where
  transition := chainMDP.trans
  reward := chainMDP.reward
  terminated s _ := decide (s = 1)
  discount := 1 / 2

/-- The rows of `terminalChain` are those of a finite MDP, so they are stochastic. -/
theorem terminalChain_hasStochasticRows : terminalChain.HasStochasticRows :=
  ⟨fun s a _ s' => chainMDP.trans_nonneg s a s', fun s a _ => chainMDP.trans_sum s a⟩

/-- **Sanity: the slope matters.** On `terminalChain`, closing the terminal-aware transition optic
by the constant guess `1` and reading the result at the terminal pair `(1, 0)` gives the reward
`1`, as TorchLean does. The transition optic of the finite chain gives `1 + 1/2 · 1 = 3/2`.
Together with `terminalChain_hasStochasticRows`, this shows that the hypothesis of
`costate_terminalTransitionOptic` holds on an MDP with a real terminal pair, and that the slope
`0` changes the result. -/
theorem terminalChain_sanity :
    (terminalTransitionOptic terminalChain terminalChain_hasStochasticRows).costate
        (fun _ => 1) (1, 0) = 1 ∧
      (transitionOptic chainMDP chainMDP.discount).costate (fun _ => 1) (1, 0) = 3 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [costate_terminalTransitionOptic]
    simp [TorchMDP.actionValue, discountedBackup, terminalChain, chainMDP]
  · rw [costate_transitionOptic]
    simp [chainMDP]
    norm_num

/-- **Sanity: one round of value iteration with a terminal state.** On `terminalChain` with the
switching policy `s ↦ 1 - s`, closing the terminal-aware backup optic once by `0` gives `(0, 1)`:
state `1` is terminal and pays `1`. The greedy composite closes to TorchLean's `bellmanMax`, which
from `0` also gives `(0, 1)`, since the reward does not depend on the action. -/
theorem terminalChain_iterate_sanity :
    ((terminalBackupOptic terminalChain terminalChain_hasStochasticRows
        (deterministicPolicy fun s : Fin 2 => 1 - s)).pow 1).costate 0
      = (fun s => if s = 1 then 1 else 0) ∧
    (terminalGreedyChain terminalChain terminalChain_hasStochasticRows 0 1).costate 0
      = (fun s => if s = 1 then 1 else 0) := by
  -- From the guess `0`, every action earns just the reward of its state.
  have reward_only (s : Fin 2) :
      terminalChain.actionValue 0 s = fun _ => if s = 1 then 1 else 0 := by
    funext a
    fin_cases s <;> simp [TorchMDP.actionValue, TorchMDP.expectedNextValue, discountedBackup,
      terminalChain, chainMDP]
  rw [costate_pow_terminalBackupOptic, costate_terminalGreedyChain, Function.iterate_one,
    Function.iterate_one]
  refine ⟨funext fun s => ?_, funext fun s => ?_⟩
  · simp only [TorchMDP.bellmanPolicy, reward_only]
  · simp only [TorchMDP.bellmanMax, reward_only, sup'_const]

end LeanInterp.Bridges
