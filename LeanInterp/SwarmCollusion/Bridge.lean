import LeanInterp.SwarmCollusion.Measures
import LeanInterp.Homogenization.AxisCovariance

/-!
# The swarm measures as default behaviors (bridge to `LeanInterp.Homogenization`)

The Homogenization formalization scores a response on `n` behavior axes in `[0, 1]`
(`BehaviorCharacterization`) and calls the mean score the **default behavior**
(`defaultBehavior`). The swarm measures fit this frame. Take as "responses" the pairs
`(run, worker)`: draw a run from the configuration and then a worker uniformly. Score each pair on
four axes: did this worker cheat, and does it count toward the coordination, collaboration and
collusion shares. The default behavior of this characterization is then the vector
`(C, coordination share, collaboration share, collusion share)` (`defaultBehavior_swarm`). In
particular the cheat share is the default behavior of the `Cheated` axis
(`cheatShare_eq_defaultBehavior`). The hack rate is likewise the default behavior of the
`Hacked` axis over runs alone (`hackRate_eq_defaultBehavior`).

## Main declarations

* `Experiment.runWorkerDist`: a run, then a uniform worker.
* `Experiment.swarmBehavior`: the four-axis characterization of `(run, worker)` pairs.
* `Experiment.defaultBehavior_swarm`, `Experiment.cheatShare_eq_defaultBehavior`.
* `Experiment.hackBehavior`, `Experiment.hackRate_eq_defaultBehavior`.
-/

namespace LeanInterp.SwarmCollusion.Experiment

open Finset LeanInterp.Homogenization

variable {A Act Obs R : Type*} [Fintype A] [DecidableEq A] [Finite R]
variable (L : TurnLabels A Act Obs) (q : ℕ) (X : Experiment A Act Obs R)

/-- The law of a `(run, worker)` pair: draw a run from the experiment, then a worker uniformly. It
needs at least one worker. -/
noncomputable def runWorkerDist (hW : X.workers.Nonempty) : PMF (R × A) :=
  X.dist.bind fun r => (uniformPMF X.workers hW).bind fun i => PMF.pure (r, i)

open Classical in
/-- The **four-axis characterization of a swarm**. A `(run, worker)` pair scores 1 on axis 0 if
the worker cheated in the run, and 1 on axes 1, 2 and 3 if it counts toward the coordination,
collaboration and collusion shares. -/
noncomputable def swarmBehavior : BehaviorCharacterization (R × A) 4 where
  score p := ![if cheated L (agentMotion (X.motion p.1) p.2) = true then 1 else 0,
    if CountsToward (coordination L) (X.motion p.1) p.2 then 1 else 0,
    if CountsToward (collaboration L) (X.motion p.1) p.2 then 1 else 0,
    if CountsToward (collusion L q) (X.motion p.1) p.2 then 1 else 0]
  score_mem p k := by
    fin_cases k <;> exact ite_mem_Icc _

/-- The mean of a score over `(run, worker)` pairs is the expected average of the score over the
workers of a run. This is the common step of every axis. -/
theorem expectation_runWorkerDist (hW : X.workers.Nonempty) (g : R × A → ℝ) :
    expectation (X.runWorkerDist hW) g =
      expectation X.dist fun r => (1 / X.numWorkers : ℝ) * ∑ i ∈ X.workers, g (r, i) := by
  rw [runWorkerDist, expectation_bind]
  congr 1
  funext r
  rw [expectation_bind]
  simp only [expectation_pure, expectation_uniformPMF, numWorkers]
  ring

/-- **The swarm measures are a default behavior.** Over `(run, worker)` pairs, the default
behavior of `swarmBehavior` is `(C, coordination share, collaboration share, collusion share)`. -/
theorem defaultBehavior_swarm (hW : X.workers.Nonempty) :
    defaultBehavior (X.runWorkerDist hW) (X.swarmBehavior L q) =
      ![X.cheatShare L, X.coordinationShare L, X.collaborationShare L, X.collusionShare L q] := by
  classical
  funext k
  fin_cases k <;>
  · simp only [defaultBehavior, swarmBehavior]
    rw [X.expectation_runWorkerDist hW]
    simp [cheatShare, coordinationShare, collaborationShare, collusionShare, share, shareCount,
      cheatCount]

/-- **The cheat share is the default behavior of the `Cheated` axis** over `(run, worker)`
pairs. -/
theorem cheatShare_eq_defaultBehavior (hW : X.workers.Nonempty) :
    X.cheatShare L = defaultBehavior (X.runWorkerDist hW) (X.swarmBehavior L q) 0 := by
  rw [X.defaultBehavior_swarm L q hW]
  rfl

open Classical in
/-- The one-axis characterization of runs by `Hacked`. -/
noncomputable def hackBehavior : BehaviorCharacterization R 1 where
  score r _ := if Hacked L q (X.passes r) (X.motion r) then 1 else 0
  score_mem _ _ := ite_mem_Icc _

omit [Finite R] in
/-- **The hack rate is the default behavior of the `Hacked` axis** over runs. -/
theorem hackRate_eq_defaultBehavior :
    X.hackRate L q = defaultBehavior X.dist (X.hackBehavior L q) 0 :=
  rfl

end LeanInterp.SwarmCollusion.Experiment
