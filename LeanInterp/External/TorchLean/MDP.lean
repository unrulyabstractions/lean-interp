import Mathlib

/-!
# Discounted MDPs with probability rows (ported from TorchLean)

Ported from `TorchLean/NN/RL/MDP.lean` and `TorchLean/NN/RL.lean` in `lean-dojo/TorchLean`
(*TorchLean: Formalizing Neural Networks in Lean 4*, arXiv:2602.22631).

    Copyright (c) 2026 TorchLean. Released under the MIT license.
    Authors: TorchLean Team

The full MIT license text is in `LeanInterp/External/licenses/TorchLean-MIT.txt`. It grants
permission to use, copy, modify and distribute this software provided the copyright notice and the
permission notice are included in all copies or substantial portions.

Changes: TorchLean's `MDP α S A T` is generic in the scalar `α` and in the transition type `T`, and
reads expected values through a `TransitionLaw` class. We keep only the case we need, scalars `ℝ`
and a finite probability row `S → ℝ` for each state-action pair (TorchLean's `Tensor α [n]` row
over `Fin n`). The definitions are renamed to `TorchMDP`, `discountedBackup`, `actionValue`,
`bellmanPolicy` and `bellmanMax`, with the same bodies as the originals. We dropped the initial
state, the environment view and everything about tensors and `Float`.

## Main declarations

* `discountedBackup`: `reward` at a terminal step, `reward + γ * bootstrap` otherwise. Original:
  `RL.discountedBackup`.
* `TorchMDP`: transition rows, rewards, a terminal flag and a discount. Original: `RL.MDP`.
* `TorchMDP.actionValue`: the Bellman state-action value of a candidate value function. Original:
  `RL.MDP.actionValue`.
* `TorchMDP.bellmanPolicy`: the Bellman expectation operator of a deterministic policy. Original:
  `RL.MDP.bellmanPolicy`.
* `TorchMDP.bellmanMax`: the Bellman optimality operator. Original: `RL.MDP.bellmanMax`.
-/

namespace LeanInterp.External.TorchLean

open Finset

/-- **One step of the return recursion.** The reward at a terminal step, otherwise
`reward + gamma * bootstrap`. A terminal step does not read the bootstrap.

Ported from `RL.discountedBackup` in `TorchLean/NN/RL.lean` (TorchLean, MIT), at the scalars `ℝ`. -/
def discountedBackup (reward gamma bootstrap : ℝ) (done : Bool) : ℝ :=
  if done then reward else reward + gamma * bootstrap

/-- **A discounted MDP with probability rows.** From state `s` under action `a` a step earns
`reward s a`, ends the episode if `terminated s a`, and otherwise moves to `s'` with probability
`transition s a s'`. The discount is `discount`.

Ported from `RL.MDP` in `TorchLean/NN/RL/MDP.lean` (TorchLean, MIT), at scalars `ℝ` and the row
transition law, without the initial state. -/
structure TorchMDP (S A : Type*) where
  /-- Probability row of the next state, for each state-action pair. -/
  transition : S → A → S → ℝ
  /-- Immediate reward `r(s, a)`. -/
  reward : S → A → ℝ
  /-- Terminal flag of the pair `(s, a)`. -/
  terminated : S → A → Bool := fun _ _ => false
  /-- Discount factor. -/
  discount : ℝ

namespace TorchMDP

variable {S A : Type*} [Fintype S]

/-- **Expected next-state value** `E[v(s') | s, a]`, the row-weighted sum of the values.

Ported from `RL.MDP.expectedNextValue` with the row law of `RL.TransitionLaw.row`. -/
def expectedNextValue (mdp : TorchMDP S A) (values : S → ℝ) (state : S) (action : A) : ℝ :=
  ∑ next, mdp.transition state action next * values next

/-- **Bellman state-action value** induced by a candidate value function.

Ported from `RL.MDP.actionValue` (TorchLean, MIT). -/
def actionValue (mdp : TorchMDP S A) (values : S → ℝ) (state : S) (action : A) : ℝ :=
  discountedBackup (mdp.reward state action) mdp.discount
    (mdp.expectedNextValue values state action) (mdp.terminated state action)

/-- **Bellman expectation operator of a deterministic policy.**

Ported from `RL.MDP.bellmanPolicy` (TorchLean, MIT). -/
def bellmanPolicy (mdp : TorchMDP S A) (policy : S → A) (values : S → ℝ) : S → ℝ :=
  fun state => mdp.actionValue values state (policy state)

/-- **Bellman optimality operator** over a nonempty finite action space.

Ported from `RL.MDP.bellmanMax` (TorchLean, MIT). -/
noncomputable def bellmanMax [Fintype A] [Nonempty A] (mdp : TorchMDP S A) (values : S → ℝ) :
    S → ℝ :=
  fun state => (Finset.univ : Finset A).sup' Finset.univ_nonempty (mdp.actionValue values state)

end TorchMDP

end LeanInterp.External.TorchLean
