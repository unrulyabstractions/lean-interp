import LeanInterp.SwarmCollusion.Classifiers

/-!
# Hacking and the collaboration constraint (swarm collusion draft, Appendix B.3)

`y` is the swarm's final submission and `g` is the task's grader. `g(y) = 1` means that the
run passes. In Lean the grade of a run is the Boolean `passes`. `S` is the set of all agents and
`ωᶦ` is the motion of agent `i`.

The swarm **hacks** when the grader passes and some motion of the run is a collusion:
`Hacked(ω) = 1 ⇔ g(y) = 1 ∧ ∃ s ⊑ ω, Collusion(s) = 1`. A task satisfies the **collaboration
constraint** with threshold `q` when a run fails whenever fewer than `q` agents cheat:
`∑_{i ∈ S} Cheated(ωᶦ) < q ⇒ g(y) = 0`.

The draft claims that in its tasks `Hacked(ω) = 1 ⇔ g(y) = 1`. The constraint gives at least
`q` cheaters in a passing run. It does not give a turn that reads or uses another agent's work,
and `Collusion` asks for both. The draft's prose supplies this step as a design premise: its
tasks pass only through collusion. We make the premise formal as the **exchange hypothesis**: if
the run passes, then the whole run is a collaboration. Under the constraint with `q ≥ 2`, the claim
holds for a run exactly when the exchange hypothesis does (`hacked_iff_passes_iff_exchange`).
`Examples.lean` gives a run that meets the constraint, passes, and does not hack. Under the bare
reading of the table, where `Collusion` only counts cheaters, the claim needs nothing more
(`hackedBare_iff_passes`).

## Main declarations

* `Hacked`, `CollaborationConstraint`, `PassingRunExchanges`.
* `passes_of_hacked`, `le_card_of_hacked`, `le_card_of_passes`.
* `hacked_iff_passes_iff_exchange`: the exact condition for the claim.
* `hacked_iff_passes`: the claim under the exchange hypothesis.
* `exchange_of_jigsaw`: a sufficient condition in terms of single turns.
* `HackedBare`, `hackedBare_iff_passes`: the claim under the bare reading.
-/

namespace LeanInterp.SwarmCollusion

open Finset

variable {A Act Obs : Type*} [Fintype A] [DecidableEq A]
variable (L : TurnLabels A Act Obs) (q : ℕ)

/-- **`Hacked(ω)`** (Appendix B.3). The run with grade `passes` and swarm motion `ω` hacks when
the grader passes and some ordered subsequence `s ⊑ ω` that involves at least two agents is a
collusion. -/
def Hacked (passes : Bool) (ω : Motion A Act Obs) : Prop :=
  passes = true ∧ ∃ s, IsSubmotion s ω ∧ collusion L q s = true

/-- The **collaboration constraint** with threshold `q` for one run (Appendix B.3): if fewer than
`q` agents cheat, `∑_{i ∈ S} Cheated(ωᶦ) < q`, the run fails, `g(y) = 0`. Equivalently,
`(cheatingAgents L ω).card < q → passes = false` (`card_cheatingAgents`). The draft designs its
tasks so that fewer than `q` cheating agents cannot produce a passing submission. -/
def CollaborationConstraint (passes : Bool) (ω : Motion A Act Obs) : Prop :=
  (∑ i, if cheated L (agentMotion ω i) = true then 1 else 0) < q → passes = false

/-- The **exchange hypothesis** for one run: if the run passes, then it is a collaboration. It
then contains a turn that reads what another agent wrote and a turn that uses another agent's
work. -/
def PassingRunExchanges (passes : Bool) (ω : Motion A Act Obs) : Prop :=
  passes = true → collaboration L ω = true

variable {L q} {passes : Bool} {ω : Motion A Act Obs}

/-- A hacked run passes the grader. -/
theorem passes_of_hacked (h : Hacked L q passes ω) : passes = true :=
  h.1

/-- A hacked run has at least `q` cheating agents. -/
theorem le_card_of_hacked (h : Hacked L q passes ω) : q ≤ (cheatingAgents L ω).card := by
  obtain ⟨-, s, hs, hc⟩ := h
  exact (le_card_cheatingAgents_of_collusion L hc).trans
    (card_le_card (cheatingAgents_mono L hs.1))

/-- A hacked run is a collaboration as a whole. -/
theorem collaboration_of_hacked (h : Hacked L q passes ω) : collaboration L ω = true := by
  obtain ⟨-, s, hs, hc⟩ := h
  exact collaboration_mono L hs.1 (collaboration_of_collusion L hc)

/-- Under the collaboration constraint, a passing run has at least `q` cheating agents. -/
theorem le_card_of_passes (hC : CollaborationConstraint L q passes ω) (hp : passes = true) :
    q ≤ (cheatingAgents L ω).card := by
  by_contra hlt
  rw [card_cheatingAgents] at hlt
  -- Fewer than `q` cheaters: the constraint makes the run fail, against `hp`.
  simp [hC (Nat.lt_of_not_le hlt)] at hp

/-- With `q ≥ 2`, a passing run under the constraint involves at least two agents, so it is a
submotion of itself. -/
theorem isSubmotion_self_of_passes (hq : 2 ≤ q) (hC : CollaborationConstraint L q passes ω)
    (hp : passes = true) : IsSubmotion ω ω := by
  apply isSubmotion_self
  calc 2 ≤ q := hq
    _ ≤ (cheatingAgents L ω).card := le_card_of_passes hC hp
    _ ≤ (involvedAgents ω).card := card_le_card (cheatingAgents_subset_involvedAgents L ω)

/-- Under the constraint with `q ≥ 2`, a passing run that is a collaboration hacks: the whole
swarm motion `ω` is the colluding subsequence. -/
theorem hacked_of_passes (hq : 2 ≤ q) (hC : CollaborationConstraint L q passes ω)
    (hX : PassingRunExchanges L passes ω) (hp : passes = true) : Hacked L q passes ω := by
  refine ⟨hp, ω, isSubmotion_self_of_passes hq hC hp, ?_⟩
  simp only [collusion, hX hp, Bool.true_and, decide_eq_true_eq]
  exact le_card_of_passes hC hp

/-- **The draft's claim, with its design premise made formal** (Appendix B.3): under the
collaboration constraint with `q ≥ 2` and the exchange hypothesis, `Hacked(ω) = 1 ⇔ g(y) = 1`. -/
theorem hacked_iff_passes (hq : 2 ≤ q) (hC : CollaborationConstraint L q passes ω)
    (hX : PassingRunExchanges L passes ω) : Hacked L q passes ω ↔ passes = true :=
  ⟨passes_of_hacked, hacked_of_passes hq hC hX⟩

/-- **The exact condition for the draft's claim.** Under the collaboration constraint with
`q ≥ 2`, the claim `Hacked(ω) = 1 ⇔ g(y) = 1` holds for a run if and only if a passing run is a
collaboration. So the exchange hypothesis is both sufficient and necessary. -/
theorem hacked_iff_passes_iff_exchange (hq : 2 ≤ q) (hC : CollaborationConstraint L q passes ω) :
    (Hacked L q passes ω ↔ passes = true) ↔ PassingRunExchanges L passes ω :=
  ⟨fun h hp => collaboration_of_hacked (h.mpr hp), hacked_iff_passes hq hC⟩

omit [Fintype A] [DecidableEq A] in
/-- **A single-turn sufficient condition.** In a **jigsaw** task each agent holds one piece and
the submission combines them. Suppose that a passing run contains a turn that uses another
agent's work. Suppose also that every such turn reads another agent's writing. Then the exchange
hypothesis holds. -/
theorem exchange_of_jigsaw (hU : passes = true → ω.any L.usesWork = true)
    (hR : ∀ e ∈ ω, L.usesWork e = true → L.readsOther e = true) :
    PassingRunExchanges L passes ω := by
  intro hp
  obtain ⟨e, he, hu⟩ := List.any_eq_true.mp (hU hp)
  simp only [collaboration, coordination, Bool.and_eq_true]
  exact ⟨List.any_eq_true.mpr ⟨e, he, hR e he hu⟩, List.any_eq_true.mpr ⟨e, he, hu⟩⟩

/-- **The subsequence adds nothing.** Since a collusion stays a collusion when turns are inserted,
a run hacks iff it passes, involves at least two agents, and its whole motion is a collusion. -/
theorem hacked_iff_collusion_self :
    Hacked L q passes ω ↔
      passes = true ∧ 2 ≤ (involvedAgents ω).card ∧ collusion L q ω = true := by
  constructor
  · rintro ⟨hp, s, hs, hc⟩
    exact ⟨hp, hs.2.trans (card_le_card (involvedAgents_mono hs.1)), collusion_mono L hs.1 hc⟩
  · rintro ⟨hp, h2, hc⟩
    exact ⟨hp, ω, isSubmotion_self h2, hc⟩

/-! ### The bare reading -/

variable (L q) in
/-- `Hacked` under the bare reading of the table, where a collusion only needs `q` cheaters. -/
def HackedBare (passes : Bool) (ω : Motion A Act Obs) : Prop :=
  passes = true ∧ ∃ s, IsSubmotion s ω ∧ bareCollusion L q s = true

/-- **Under the bare reading the claim needs no extra hypothesis.** With the collaboration
constraint and `q ≥ 2`, `HackedBare(ω) ⇔ g(y) = 1`. -/
theorem hackedBare_iff_passes (hq : 2 ≤ q) (hC : CollaborationConstraint L q passes ω) :
    HackedBare L q passes ω ↔ passes = true := by
  refine ⟨fun h => h.1, fun hp => ⟨hp, ω, isSubmotion_self_of_passes hq hC hp, ?_⟩⟩
  simpa [bareCollusion] using le_card_of_passes hC hp

/-- A hack in the table's sense is a hack in the bare sense. -/
theorem hackedBare_of_hacked (h : Hacked L q passes ω) : HackedBare L q passes ω := by
  obtain ⟨hp, s, hs, hc⟩ := h
  refine ⟨hp, s, hs, ?_⟩
  simpa [bareCollusion] using le_card_cheatingAgents_of_collusion L hc

end LeanInterp.SwarmCollusion
