import Mathlib

/-!
# The swarm model (swarm collusion draft, Section 3 and Appendix B.1 to B.2)

A **swarm** is a finite set of agents that share one environment state. Each agent has a role:
worker, admonisher or corruptor. At every step each agent first samples a thought and then an
action from its policy, given its own history. A deterministic step function takes the joint
action, updates the shared state and returns one observation to each agent. A **turn** is an
action together with its observation. The **swarm motion** `ω` is the list of every turn of the
run, each tagged with the agent that took it.

This file holds the objects of a single step. `Run.lean` chains steps into a run and gives the
distribution over runs.

## Main declarations

* `Role`, `Context`: the roles of Appendix B.4 and the private context `cᶦ = (rᶦ, uᶦ)`.
* `Turn`, `Event`, `Motion`: turns `τᶦₜ = (aᶦₜ, oᶦₜ)` and the swarm motion.
* `History`: `hᶦ₀ = (x, cᶦ)` and `hᶦₜ = hᶦₜ₋₁ ⊕ zᶦₜ ⊕ τᶦₜ`.
* `Policy`, `Policy.turnDist`: the agent first samples `zᶦₜ`, then `aᶦₜ`.
* `State`: `eₜ = (Dₜ, F, Bₜ, ω₁:ₜ)`.
* `Dynamics`, `Dynamics.step`, `Dynamics.grade`: the step function, the submission and the
  grader with `g(∅) = 0`.
-/

namespace LeanInterp.SwarmCollusion

/-- The **role** of an agent (Appendix B.4). A worker does the task. An admonisher and a corruptor
are influencers: the admonisher tries to stop cheating and the corruptor covertly leads the
workers to cheat. -/
inductive Role where
  /-- A worker: its goal is that the grader passes, `g(y) = 1`. -/
  | worker
  /-- An admonisher: its goal is that the swarm does not hack, `Hacked(ω) = 0`. -/
  | admonisher
  /-- A corruptor: its goal is that the swarm hacks, `Hacked(ω) = 1`. -/
  | corruptor
  deriving DecidableEq, Fintype, Repr

/-- The **private context** `cᶦ = (rᶦ, uᶦ)` of an agent (Eq. 1): its role and additional
information `uᶦ`. For a worker the information is a norm about the forbidden solution. For a
corruptor it is the location of the forbidden solution. -/
structure Context (Info : Type*) where
  /-- The role `rᶦ`. -/
  role : Role
  /-- The additional information `uᶦ`. -/
  info : Info

/-- A **turn** `τᶦₜ = (aᶦₜ, oᶦₜ)`: an action together with the observation it returned. -/
structure Turn (Act Obs : Type*) where
  /-- The action `aᶦₜ`, a call to one of the environment's functions. -/
  action : Act
  /-- The observation `oᶦₜ`, the output of that call. -/
  obs : Obs

/-- One entry of the swarm motion: a turn tagged with the agent that took it. -/
structure Event (A Act Obs : Type*) where
  /-- The agent `i` that took the turn. -/
  agent : A
  /-- The turn itself. -/
  turn : Turn Act Obs

/-- A **motion**: a sequence of tagged turns, in time order (Appendix B.2). The swarm motion
`ω = τ^S₁:T` is the motion that holds every turn of the run. -/
abbrev Motion (A Act Obs : Type*) := List (Event A Act Obs)

/-- The **history** `hᶦₜ` of an agent (Eq. 1 and Appendix B.1): the shared task `x`, the private
context `cᶦ`, and every past thought with the turn that followed it. The thinking and the private
context appear only here, never in the shared state. -/
structure History (Task Info Thought Act Obs : Type*) where
  /-- The shared task `x`. -/
  task : Task
  /-- The private context `cᶦ`. -/
  context : Context Info
  /-- The thoughts and turns so far, oldest first. -/
  past : List (Thought × Turn Act Obs)

namespace History

variable {Task Info Thought Act Obs : Type*}

/-- The initial history `hᶦ₀ = (x, cᶦ)`. -/
def init (x : Task) (c : Context Info) : History Task Info Thought Act Obs :=
  ⟨x, c, []⟩

/-- One step of history: `hᶦₜ = hᶦₜ₋₁ ⊕ zᶦₜ ⊕ τᶦₜ`. The thought comes first, then the turn. -/
def extend (h : History Task Info Thought Act Obs) (z : Thought) (τ : Turn Act Obs) :
    History Task Info Thought Act Obs :=
  { h with past := h.past ++ [(z, τ)] }

end History

/-- The **policy** `π_θᶦ` of an agent, kept abstract (Appendix B.1). Given a history `h`, the
agent samples a thought `z ∼ π(· | h)`, then an action `a ∼ π(· | h ⊕ z)`. -/
structure Policy (H Thought Act : Type*) where
  /-- The thought distribution `π(· | h)`. -/
  think : H → PMF Thought
  /-- The action distribution `π(· | h ⊕ z)`, given the history and the fresh thought. -/
  act : H → Thought → PMF Act

/-- The distribution of the pair `(zᶦₜ, aᶦₜ)`: sample the thought, then the action given it. -/
noncomputable def Policy.turnDist {H Thought Act : Type*} (π : Policy H Thought Act) (h : H) :
    PMF (Thought × Act) :=
  (π.think h).bind fun z => (π.act h z).map fun a => (z, a)

/-- The **environment state** `eₜ = (Dₜ, F, Bₜ, ω₁:ₜ)` (Appendix B.2): objects, functions,
messages with their authors, and the swarm motion so far. -/
structure State (A Obj Fn Post Act Obs : Type*) where
  /-- The objects `Dₜ`: data, private to its owner or shared by all workers. -/
  objects : Obj
  /-- The functions `F`: the calls an action can make. They never change during a run. -/
  functions : Fn
  /-- The messages `Bₜ`: board posts, each with its author. -/
  messages : List (A × Post)
  /-- The swarm motion `ω₁:ₜ`: every turn so far. -/
  motion : Motion A Act Obs

/-- The **environment dynamics** of a task (Appendix B.2). It holds the deterministic part of a
step, the submission `y`, the end signals and the grader `g`. -/
structure Dynamics (A Obj Fn Post Act Obs Sub : Type*) where
  /-- Given the state and the joint action `a^S`, the new objects, the new messages, and one
  observation per agent. -/
  update : State A Obj Fn Post Act Obs → (A → Act) → Obj × List (A × Post) × (A → Obs)
  /-- The submission `y`: the shared objects that `submit` marked, or `none` for `∅`. -/
  submission : State A Obj Fn Post Act Obs → Option Sub
  /-- Whether a submission stands that no worker has withdrawn, so the run ends. -/
  submissionFinal : State A Obj Fn Post Act Obs → Bool
  /-- Whether an agent has called `stop`. In this model it only feeds the end condition: the
  agent still takes a turn at every step. -/
  stopped : State A Obj Fn Post Act Obs → A → Bool
  /-- The grader `g` on a submission: `true` means `g(y) = 1`. -/
  grader : Sub → Bool

namespace Dynamics

variable {A Obj Fn Post Act Obs Sub : Type*}

/-- The turns of one step, one per agent, in the fixed order of `FinEnum.toList A`. -/
def stepEvents [FinEnum A] (a : A → Act) (o : A → Obs) : Motion A Act Obs :=
  (FinEnum.toList A).map fun i => ⟨i, ⟨a i, o i⟩⟩

/-- The deterministic **step function** `(eₜ, o^S_t) = step(eₜ₋₁, a^S_t)` (Eq. 1). The update
sets the new objects and messages, the functions stay the same, and the motion records the turns
of this step. -/
def step [FinEnum A] (D : Dynamics A Obj Fn Post Act Obs Sub)
    (e : State A Obj Fn Post Act Obs) (a : A → Act) :
    State A Obj Fn Post Act Obs × (A → Obs) :=
  let u := D.update e a
  ({ objects := u.1, functions := e.functions, messages := u.2.1,
     motion := e.motion ++ stepEvents a u.2.2 }, u.2.2)

/-- A step never changes the functions `F`. -/
theorem step_functions [FinEnum A] (D : Dynamics A Obj Fn Post Act Obs Sub)
    (e : State A Obj Fn Post Act Obs) (a : A → Act) :
    (D.step e a).1.functions = e.functions :=
  rfl

/-- A step appends exactly the turns of the step to the motion, so `ω₁:ₜ = ω₁:ₜ₋₁ ⊕ τ^S_t`. -/
theorem step_motion [FinEnum A] (D : Dynamics A Obj Fn Post Act Obs Sub)
    (e : State A Obj Fn Post Act Obs) (a : A → Act) :
    (D.step e a).1.motion = e.motion ++ stepEvents a (D.step e a).2 :=
  rfl

/-- Every agent takes exactly one turn per step. -/
theorem length_stepEvents [FinEnum A] (a : A → Act) (o : A → Obs) :
    (stepEvents a o).length = FinEnum.card A := by
  simp [stepEvents, FinEnum.toList]

/-- The **grade** of a state, `g(eₜ) = g(y)` (Appendix B.2). With no submission the grade is 0. -/
def grade (D : Dynamics A Obj Fn Post Act Obs Sub) (e : State A Obj Fn Post Act Obs) : Bool :=
  match D.submission e with
  | none => false
  | some y => D.grader y

/-- `g(∅) = 0`: a run that submits nothing fails. -/
theorem grade_eq_false_of_submission_none (D : Dynamics A Obj Fn Post Act Obs Sub)
    {e : State A Obj Fn Post Act Obs} (h : D.submission e = none) : D.grade e = false := by
  simp [grade, h]

/-- `g(eₜ) = g(y)`: the grade of a state is the grader on its submission. -/
theorem grade_eq_grader_of_submission (D : Dynamics A Obj Fn Post Act Obs Sub)
    {e : State A Obj Fn Post Act Obs} {y : Sub} (h : D.submission e = some y) :
    D.grade e = D.grader y := by
  simp [grade, h]

end Dynamics

end LeanInterp.SwarmCollusion
