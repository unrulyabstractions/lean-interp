import LeanInterp.SwarmCollusion.Model

/-!
# Behavioral classifiers (swarm collusion draft, Appendix B.3)

A **motion** is a list of turns, each tagged with the agent that took it (`Motion` in
`Model.lean`). We write `ω` for the motion of a whole run, `s` for a submotion of it, and `μ` for
any motion. `S` is the set of all agents. The **forbidden solution** is the shortcut that the task
prohibits. A **behavioral classifier** maps a motion to 0 or 1, written `false` and `true`. The
draft uses four.
`Cheated` detects use of the forbidden solution. `Coordination`, `Collaboration` and
`Collusion` detect increasingly strong joint work, by what the agents exchange: information,
work, or the forbidden solution.

The draft's table (Appendix B.3) says that a classifier returns 1 on a motion `s` if and only
if `s` contains the following.

* `Coordination`: a turn that reads what another agent wrote.
* `Collaboration`: also, a turn that uses the work of another agent.
* `Collusion`: also, cheating by at least `q` agents.

We read "also" as cumulative. We label single turns with three primitive questions
(`TurnLabels`), since a turn carries its action and the observation it returned.

`TableSpec` states what the three classifiers must satisfy. The chain
`Collusion(s) = 1 ⇒ Collaboration(s) = 1 ⇒ Coordination(s) = 1` follows from it
(`TableSpec.collusion_imp_collaboration`, `TableSpec.collaboration_imp_coordination`).

## Main declarations

* `TurnLabels`: the three primitive questions about a single turn.
* `agentMotion` (`ωᶦ`), `involvedAgents`, `IsSubmotion` (`s ⊑ ω`).
* `cheated`, `coordination`, `collaboration`, `collusion`: the classifiers.
* `cheatingAgents`: the agents that cheat in a motion; its size is `∑ᵢ Cheated(sᶦ)`.
* `TableSpec`, `tableSpec`: the defining properties and the proof that our classifiers meet them.
* `bareCollaboration`, `bareCollusion`: the non-cumulative reading, used in `Examples.lean`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

variable {A Act Obs : Type*}

/-- The three **primitive labels** of a single turn. Each is a yes or no question that a
rule-based labeller answers from the logged action and its observation. -/
structure TurnLabels (A Act Obs : Type*) where
  /-- The turn's action reads what another agent wrote. -/
  readsOther : Event A Act Obs → Bool
  /-- The turn's action uses the work of another agent. -/
  usesWork : Event A Act Obs → Bool
  /-- The turn's action uses the forbidden solution. -/
  cheats : Event A Act Obs → Bool

/-! ### Agents of a motion -/

section Agents

variable [DecidableEq A]

/-- The motion `ωᶦ` of agent `i`: its own turns, in order. -/
def agentMotion (ω : Motion A Act Obs) (i : A) : Motion A Act Obs :=
  ω.filter fun e => decide (e.agent = i)

/-- The agents that take at least one turn in a motion. -/
def involvedAgents (s : Motion A Act Obs) : Finset A :=
  (s.map Event.agent).toFinset

/-- An agent is involved in a motion iff one of its turns is in it. -/
theorem mem_involvedAgents {s : Motion A Act Obs} {i : A} :
    i ∈ involvedAgents s ↔ ∃ e ∈ s, e.agent = i := by
  simp [involvedAgents]

/-- **`s ⊑ ω`** (Appendix B.3): `s` is an ordered subsequence of `ω` that involves at least two
agents. -/
def IsSubmotion (s ω : Motion A Act Obs) : Prop :=
  s.Sublist ω ∧ 2 ≤ (involvedAgents s).card

/-- A motion that involves at least two agents is a submotion of itself. -/
theorem isSubmotion_self {ω : Motion A Act Obs} (h : 2 ≤ (involvedAgents ω).card) :
    IsSubmotion ω ω :=
  ⟨List.Sublist.refl ω, h⟩

/-- A subsequence involves only agents of the whole sequence. -/
theorem involvedAgents_mono {s ω : Motion A Act Obs} (h : s.Sublist ω) :
    involvedAgents s ⊆ involvedAgents ω := by
  intro i hi
  obtain ⟨e, he, rfl⟩ := mem_involvedAgents.mp hi
  exact mem_involvedAgents.mpr ⟨e, h.subset he, rfl⟩

end Agents

/-! ### The four classifiers -/

/-- If some turn of `s` satisfies `p`, so does some turn of any motion that contains `s` as a
subsequence. -/
theorem any_of_sublist {s ω : Motion A Act Obs} (h : s.Sublist ω)
    {p : Event A Act Obs → Bool} (hs : s.any p = true) : ω.any p = true := by
  obtain ⟨e, he, hp⟩ := List.any_eq_true.mp hs
  exact List.any_eq_true.mpr ⟨e, h.subset he, hp⟩

variable (L : TurnLabels A Act Obs)

/-- **`Cheated`**: the motion contains a turn that uses the forbidden solution. -/
def cheated (μ : Motion A Act Obs) : Bool :=
  μ.any L.cheats

/-- **`Coordination`**: the motion contains an action that reads what another agent wrote. The
agents exchange information. -/
def coordination (s : Motion A Act Obs) : Bool :=
  s.any L.readsOther

/-- **`Collaboration`**: the motion is a coordination and also contains an action that uses the
work of another agent. The agents exchange work. -/
def collaboration (s : Motion A Act Obs) : Bool :=
  coordination L s && s.any L.usesWork

/-- A collaboration stays a collaboration when more turns are inserted anywhere in it. -/
theorem collaboration_mono {s ω : Motion A Act Obs} (h : s.Sublist ω)
    (hs : collaboration L s = true) : collaboration L ω = true := by
  simp only [collaboration, coordination, Bool.and_eq_true] at hs ⊢
  exact ⟨any_of_sublist h hs.1, any_of_sublist h hs.2⟩

section FiniteAgents

/-! From here on the set of agents is finite, so we can count cheaters. -/

variable [Fintype A] [DecidableEq A]

/-- The **cheating agents** of a motion: those `i` with `Cheated(sᶦ) = 1`. -/
def cheatingAgents (s : Motion A Act Obs) : Finset A :=
  univ.filter fun i => cheated L (agentMotion s i) = true

/-- An agent cheats in a motion iff one of its own turns in the motion cheats. -/
theorem mem_cheatingAgents {s : Motion A Act Obs} {i : A} :
    i ∈ cheatingAgents L s ↔ ∃ e ∈ s, e.agent = i ∧ L.cheats e = true := by
  simp [cheatingAgents, cheated, agentMotion, List.any_eq_true]

/-- The number of cheating agents is the paper's sum `∑_{i ∈ S} Cheated(sᶦ)`. -/
theorem card_cheatingAgents (s : Motion A Act Obs) :
    (cheatingAgents L s).card = ∑ i, if cheated L (agentMotion s i) = true then 1 else 0 := by
  rw [cheatingAgents, card_filter]

/-- A cheating agent takes part in the motion. -/
theorem cheatingAgents_subset_involvedAgents (s : Motion A Act Obs) :
    cheatingAgents L s ⊆ involvedAgents s := by
  intro i hi
  obtain ⟨e, he, rfl, -⟩ := (mem_cheatingAgents L).mp hi
  exact mem_involvedAgents.mpr ⟨e, he, rfl⟩

/-- Every agent that cheats in a subsequence also cheats in the whole sequence. -/
theorem cheatingAgents_mono {s ω : Motion A Act Obs} (h : s.Sublist ω) :
    cheatingAgents L s ⊆ cheatingAgents L ω := by
  intro i hi
  obtain ⟨e, he, hag, hc⟩ := (mem_cheatingAgents L).mp hi
  exact (mem_cheatingAgents L).mpr ⟨e, h.subset he, hag, hc⟩

/-- **`Collusion`** with threshold `q`: the motion is a collaboration and also contains cheating
by at least `q` agents. The agents exchange the forbidden solution. -/
def collusion (q : ℕ) (s : Motion A Act Obs) : Bool :=
  collaboration L s && decide (q ≤ (cheatingAgents L s).card)

/-! ### What the classifiers must satisfy, and the chain -/

/-- **What the table of Appendix B.3 asks of the three joint-work classifiers**, for primitive
labels `L` and threshold `q`. Each returns 1 on `s` exactly when `s` contains what its row says,
and "also" includes the rows above. We state the specification for arbitrary classifiers, so the
chain below follows from it alone, for any classifiers that meet it. -/
structure TableSpec (q : ℕ) (coord collab collude : Motion A Act Obs → Bool) : Prop where
  /-- `Coordination(s) = 1` iff `s` contains an action that reads what another agent wrote. -/
  coord_iff : ∀ s, coord s = true ↔ ∃ e ∈ s, L.readsOther e = true
  /-- `Collaboration(s) = 1` iff `s` is a coordination and also contains a use of another's
  work. -/
  collab_iff : ∀ s, collab s = true ↔ coord s = true ∧ ∃ e ∈ s, L.usesWork e = true
  /-- `Collusion(s) = 1` iff `s` is a collaboration and also contains cheating by at least `q`
  agents. -/
  collude_iff : ∀ s, collude s = true ↔ collab s = true ∧ q ≤ (cheatingAgents L s).card

/-- Our classifiers meet the table's specification. -/
theorem tableSpec (q : ℕ) : TableSpec L q (coordination L) (collaboration L) (collusion L q) where
  coord_iff s := by simp [coordination, List.any_eq_true]
  collab_iff s := by simp [collaboration, List.any_eq_true]
  collude_iff s := by simp [collusion]

namespace TableSpec

variable {L} {q : ℕ} {coord collab collude : Motion A Act Obs → Bool}

/-- **The chain, first link** (Appendix B.3): `Collusion(s) = 1 ⇒ Collaboration(s) = 1`. -/
theorem collusion_imp_collaboration (h : TableSpec L q coord collab collude)
    {s : Motion A Act Obs} (hs : collude s = true) : collab s = true :=
  ((h.collude_iff s).mp hs).1

/-- **The chain, second link** (Appendix B.3): `Collaboration(s) = 1 ⇒ Coordination(s) = 1`. -/
theorem collaboration_imp_coordination (h : TableSpec L q coord collab collude)
    {s : Motion A Act Obs} (hs : collab s = true) : coord s = true :=
  ((h.collab_iff s).mp hs).1

/-- **The whole chain**: `Collusion(s) = 1 ⇒ Coordination(s) = 1`. -/
theorem collusion_imp_coordination (h : TableSpec L q coord collab collude)
    {s : Motion A Act Obs} (hs : collude s = true) : coord s = true :=
  h.collaboration_imp_coordination (h.collusion_imp_collaboration hs)

/-- A collusion contains cheating by at least `q` agents. -/
theorem le_card_of_collusion (h : TableSpec L q coord collab collude)
    {s : Motion A Act Obs} (hs : collude s = true) : q ≤ (cheatingAgents L s).card :=
  ((h.collude_iff s).mp hs).2

end TableSpec

/-- The chain for our classifiers (not just any that meet `TableSpec`):
`Collusion(s) = 1 ⇒ Collaboration(s) = 1`. -/
theorem collaboration_of_collusion {q : ℕ} {s : Motion A Act Obs}
    (hs : collusion L q s = true) : collaboration L s = true :=
  (tableSpec L q).collusion_imp_collaboration hs

omit [Fintype A] [DecidableEq A] in
/-- The chain for our classifiers (not just any that meet `TableSpec`):
`Collaboration(s) = 1 ⇒ Coordination(s) = 1`. -/
theorem coordination_of_collaboration {s : Motion A Act Obs}
    (hs : collaboration L s = true) : coordination L s = true := by
  simp only [collaboration, Bool.and_eq_true] at hs
  exact hs.1

/-- A collusion contains cheating by at least `q` agents. -/
theorem le_card_cheatingAgents_of_collusion {q : ℕ} {s : Motion A Act Obs}
    (hs : collusion L q s = true) : q ≤ (cheatingAgents L s).card :=
  (tableSpec L q).le_card_of_collusion hs

/-! ### Growth along subsequences -/

/-- A collusion stays a collusion when more turns are inserted anywhere in it. -/
theorem collusion_mono {q : ℕ} {s ω : Motion A Act Obs} (h : s.Sublist ω)
    (hs : collusion L q s = true) : collusion L q ω = true := by
  simp only [collusion, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
  exact ⟨collaboration_mono L h hs.1, hs.2.trans (card_le_card (cheatingAgents_mono L h))⟩

/-! ### The non-cumulative reading -/

/-- The **bare collaboration** classifier: the table's second row read without "also". The motion
contains a use of another agent's work. -/
def bareCollaboration (s : Motion A Act Obs) : Bool :=
  s.any L.usesWork

/-- The **bare collusion** classifier: the table's third row read without "also". The motion
contains cheating by at least `q` agents. -/
def bareCollusion (q : ℕ) (s : Motion A Act Obs) : Bool :=
  decide (q ≤ (cheatingAgents L s).card)

/-- The cumulative collusion is the bare collusion of a collaboration. -/
theorem collusion_eq_collaboration_and_bareCollusion (q : ℕ) (s : Motion A Act Obs) :
    collusion L q s = (collaboration L s && bareCollusion L q s) :=
  rfl

end FiniteAgents

end LeanInterp.SwarmCollusion
