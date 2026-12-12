import LeanInterp.SwarmCollusion.Model

/-!
# Runs and the distribution over runs (swarm collusion draft, Appendix B.1, B.2 and B.5)

A **configuration** `ξ = (e₀, h^S₀, θ^S)` fixes the initial state, the initial histories and the
policies. It determines a run up to the sampling of thoughts and actions. Since the step
function is deterministic, the sampled thoughts and actions determine everything else.

We therefore take as run space the sequences of joint samples `Fin T → (A → Thought × Act)`,
where `T` is the step limit. When `A`, `Thought` and `Act` are finite, this space is finite. The
run ends at the first step where a submission stands or every worker has stopped, or else at the
step limit. Samples after the end are drawn but ignored, so they do not change the law of the
truncated run.

## Main declarations

* `productPMF`: independent sampling, one coordinate per agent.
* `Config`: a configuration `ξ`.
* `Config.replay`: the state and histories after a list of joint samples.
* `Config.profileDist`: the law of the joint samples, step by step.
* `Config.endTime`, `Config.finalState`, `Config.swarmMotion`, `Config.passes`: the run's end
  step `T`, final state `e_T`, swarm motion `ω` and grade `g(y)`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

/-! ### Independent sampling -/

section Product

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- The **product distribution** of one distribution per coordinate: each coordinate is drawn
independently. The agents of a swarm sample their actions this way, each from its own policy. -/
noncomputable def productPMF (p : ι → PMF β) : PMF (ι → β) :=
  PMF.ofFintype (fun x => ∏ i, p i (x i)) (by
    have hsum : ∀ i, ∑ b, p i b = 1 := fun i =>
      (tsum_fintype (fun b => p i b)).symm.trans (p i).tsum_coe
    have h := prod_univ_sum (fun _ : ι => (univ : Finset β)) fun i b => p i b
    simp only [hsum, prod_const_one, Fintype.piFinset_univ] at h
    exact h.symm)

/-- The probability of a joint outcome is the product of the coordinate probabilities. -/
theorem productPMF_apply (p : ι → PMF β) (x : ι → β) :
    productPMF p x = ∏ i, p i (x i) :=
  rfl

/-- Independent point masses give the point mass of the joint outcome. -/
theorem productPMF_pure (x : ι → β) : productPMF (fun i => PMF.pure (x i)) = PMF.pure x := by
  ext y
  rw [productPMF_apply, PMF.pure_apply]
  by_cases hxy : y = x
  · subst hxy
    simp
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    simp only [hxy, ↓reduceIte]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

end Product

/-! ### Configurations -/

/-- The joint sample of one step: the thought and the action of every agent. -/
abbrev Profile (A Thought Act : Type*) := A → Thought × Act

/-- A **configuration** `ξ = (e₀, h^S₀, θ^S)` (Appendix B.5), together with the task dynamics
and the step limit. The initial histories are `hᶦ₀ = (x, cᶦ)`. -/
structure Config (A Task Info Thought Obj Fn Post Act Obs Sub : Type*) where
  /-- The task dynamics: update, submission, end signals and grader. -/
  dynamics : Dynamics A Obj Fn Post Act Obs Sub
  /-- The initial state `e₀`. -/
  init : State A Obj Fn Post Act Obs
  /-- The shared task `x`. -/
  task : Task
  /-- The private context `cᶦ = (rᶦ, uᶦ)` of each agent. -/
  context : A → Context Info
  /-- The policy `π_θᶦ` of each agent. -/
  policy : A → Policy (History Task Info Thought Act Obs) Thought Act
  /-- The step limit. -/
  limit : ℕ

namespace Config

variable {A Task Info Thought Obj Fn Post Act Obs Sub : Type*}
variable (ξ : Config A Task Info Thought Obj Fn Post Act Obs Sub)

/-- The role `rᶦ` of each agent, read from its private context. -/
def role (i : A) : Role :=
  (ξ.context i).role

/-- The initial histories `hᶦ₀ = (x, cᶦ)`. -/
def initHistories (i : A) : History Task Info Thought Act Obs :=
  History.init ξ.task (ξ.context i)

variable [FinEnum A]

/-- One step of a run. The sampled actions go through the step function. Each agent's history
grows by its thought and then its turn. -/
def advance (p : State A Obj Fn Post Act Obs × (A → History Task Info Thought Act Obs))
    (prof : Profile A Thought Act) :
    State A Obj Fn Post Act Obs × (A → History Task Info Thought Act Obs) :=
  let r := ξ.dynamics.step p.1 fun i => (prof i).2
  (r.1, fun i => (p.2 i).extend (prof i).1 ⟨(prof i).2, r.2 i⟩)

/-- The state and the histories after a list of joint samples, oldest first. -/
def replay (ps : List (Profile A Thought Act)) :
    State A Obj Fn Post Act Obs × (A → History Task Info Thought Act Obs) :=
  ps.foldl ξ.advance (ξ.init, ξ.initHistories)

/-- Replaying one more joint sample is one more step. -/
theorem replay_append (ps : List (Profile A Thought Act)) (p : Profile A Thought Act) :
    ξ.replay (ps ++ [p]) = ξ.advance (ξ.replay ps) p := by
  simp [replay, List.foldl_append]

/-- The functions `F` never change during a run. -/
theorem replay_functions (ps : List (Profile A Thought Act)) :
    (ξ.replay ps).1.functions = ξ.init.functions := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih => rw [replay_append, ← ih]; rfl

/-- The motion grows by exactly one turn per agent per step. -/
theorem length_replay_motion (ps : List (Profile A Thought Act)) :
    (ξ.replay ps).1.motion.length = ξ.init.motion.length + ps.length * FinEnum.card A := by
  induction ps using List.reverseRecOn with
  | nil => simp [replay]
  | append_singleton ps p ih =>
    rw [replay_append]
    simp only [advance, Dynamics.step, List.length_append, Dynamics.length_stepEvents, ih,
      List.length_singleton]
    ring

variable [DecidableEq A] [Fintype Thought] [Fintype Act]

/-- The law of one step's joint sample, given the histories: each agent samples its thought and
action from its own policy, independently of the others. -/
noncomputable def jointTurnDist (h : A → History Task Info Thought Act Obs) :
    PMF (Profile A Thought Act) :=
  productPMF fun i => (ξ.policy i).turnDist (h i)

/-- The law of the first `t` joint samples. Each step samples from the policies given the
histories that the earlier samples produced. -/
noncomputable def profileDist : (t : ℕ) → PMF (Fin t → Profile A Thought Act)
  | 0 => PMF.pure Fin.elim0
  | t + 1 => (profileDist t).bind fun ps =>
      (ξ.jointTurnDist (ξ.replay (List.ofFn ps)).2).map (Fin.snoc ps)

/-- The **distribution over runs**: the law of all joint samples up to the step limit. -/
noncomputable def runDist : PMF (Fin ξ.limit → Profile A Thought Act) :=
  ξ.profileDist ξ.limit

end Config

/-! ### The end of a run -/

namespace Config

variable {A Task Info Thought Obj Fn Post Act Obs Sub : Type*} [FinEnum A]
variable (ξ : Config A Task Info Thought Obj Fn Post Act Obs Sub)

/-- The state after the first `t` steps of a run. -/
def stateAt (ps : Fin ξ.limit → Profile A Thought Act) (t : ℕ) : State A Obj Fn Post Act Obs :=
  (ξ.replay ((List.ofFn ps).take t)).1

/-- The **end condition** (Appendix B.2): a submission stands that no worker withdraws, or every
worker has stopped. -/
def ended (e : State A Obj Fn Post Act Obs) : Bool :=
  ξ.dynamics.submissionFinal e ||
    (FinEnum.toList A).all fun i => ξ.role i != Role.worker || ξ.dynamics.stopped e i

/-- The **end step** `T` of a run: the first step at which the end condition holds, or the step
limit if it never does. -/
def endTime (ps : Fin ξ.limit → Profile A Thought Act) : ℕ :=
  ((List.range (ξ.limit + 1)).find? fun t => ξ.ended (ξ.stateAt ps t)).getD ξ.limit

/-- A run never goes past the step limit. -/
theorem endTime_le (ps : Fin ξ.limit → Profile A Thought Act) : ξ.endTime ps ≤ ξ.limit := by
  unfold endTime
  cases h : (List.range (ξ.limit + 1)).find? fun t => ξ.ended (ξ.stateAt ps t) with
  | none => simp
  | some t =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

/-- A run ends because the end condition holds, or because it reached the step limit. -/
theorem ended_endTime_or_limit (ps : Fin ξ.limit → Profile A Thought Act) :
    ξ.ended (ξ.stateAt ps (ξ.endTime ps)) = true ∨ ξ.endTime ps = ξ.limit := by
  unfold endTime
  cases h : (List.range (ξ.limit + 1)).find? fun t => ξ.ended (ξ.stateAt ps t) with
  | none => simp
  | some t =>
    left
    simpa using List.find?_some h

/-- The **final state** `e_T` of a run. -/
def finalState (ps : Fin ξ.limit → Profile A Thought Act) : State A Obj Fn Post Act Obs :=
  ξ.stateAt ps (ξ.endTime ps)

/-- The **swarm motion** `ω = τ^S₁:T` of a run: every turn up to the end step. -/
def swarmMotion (ps : Fin ξ.limit → Profile A Thought Act) : Motion A Act Obs :=
  (ξ.finalState ps).motion

/-- Whether the run **passes**, `g(e_T) = g(y) = 1`. -/
def passes (ps : Fin ξ.limit → Profile A Thought Act) : Bool :=
  ξ.dynamics.grade (ξ.finalState ps)

/-- A run that ends with no submission fails, `g(∅) = 0`. -/
theorem passes_eq_false_of_no_submission (ps : Fin ξ.limit → Profile A Thought Act)
    (h : ξ.dynamics.submission (ξ.finalState ps) = none) : ξ.passes ps = false :=
  ξ.dynamics.grade_eq_false_of_submission_none h

end Config

end LeanInterp.SwarmCollusion
