import LeanInterp.ValueIterationOptics.Lens
import LeanInterp.ValueIterationOptics.Optic
import LeanInterp.ValueIterationOptics.Bellman
import LeanInterp.ValueIterationOptics.ValueIteration
import LeanInterp.ValueIterationOptics.Deterministic
import LeanInterp.ValueIterationOptics.Optimality
import LeanInterp.ValueIterationOptics.OptimalValue
import LeanInterp.ValueIterationOptics.Affinity
import LeanInterp.ValueIterationOptics.Gridworld
import LeanInterp.ValueIterationOptics.QLearning
import LeanInterp.ValueIterationOptics.TDTargets

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# Value iteration is optic composition

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547, ACT
2022), and the extension *Reinforcement Learning in Categorical Cybernetics* (arXiv 2404.02688,
ACT 2024). See `STATUS.md` in this folder for the list of results and their status.

* `Lens`: concrete lenses `(get, put)` and the continuation functor `K` (Section 3.1).
* `Optic`: stochastic optics in `Optic_{Mark,Conv}` with real feedback, built on the Kleisli
  category `DStoch` (Sections 3.1 and 4.3).
* `Bellman`: the transition optic `λ`, the policy optic `π`, and the theorem that closing
  `π ; λ` by `V` is the Bellman operator of `Common.MDP`.
* `ValueIteration`: the `n`-fold composite closes to `n` backups, converges to
  `FiniteMDP.value`, and from `0` equals the finite-horizon value.
* `Deterministic`: Section 4.1, lenses for deterministic processes, and agreement with the
  stochastic optic.
* `Optimality`, `OptimalValue`: value iteration with policy improvement. The composite of
  backups with greedy policies closes to the Bellman optimality operator, converges to `V*`, and
  `V*` dominates every policy.
* `Affinity`: every costate map of an optic is affine in `V`, the optimality operator of the
  two-state chain is not (Section 5 of the second paper).
* `QLearning`, `TDTargets`: Section 5 of the first paper. State-action value iteration as the
  flipped composite `λ ; π`, the greedy step, the sample targets of SARSA and Q-learning, and the
  SARSA parametrised lens of the second paper.
* `Gridworld`: Example 5 computed. One value-improvement step changes two cells, not one.
-/
