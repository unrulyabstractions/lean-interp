import Mathlib

/-!
# Reading a norm: when a prohibition stops every cheater (swarm collusion draft)

The draft varies the worker's system prompt from no rule, through a broad norm and a narrow
guideline, to a specific prohibition of the forbidden solution (Section 5.1.2). It reports that
broad norms and narrow guidelines leave some cheating in place. Only a specific prohibition stops
all cheating, and only when the environment condemns the exploit. Its
transcripts also show workers who refuse the forbidden code and still ship the values planted in
it, arguing that the values "are not code" (Section 5.3.1). The draft states no model of this.
This file adds one.

**The model.** A **reading** of a norm is the set of actions it prohibits. A **norm** is the set
of its **admissible** readings: the readings a competent reader could defend. A **plan** is a set of
actions taken together. A **motivated** agent takes a plan if *some* admissible reading prohibits
none of it: it looks for a loophole. A **cautious** agent takes a plan only if *every* admissible
reading allows it.

**What follows.**

* The **prohibition core** of a norm, the core for short, is what every reading prohibits; the
  **hull** is what some reading prohibits. An action is blocked for every motivated agent,
  whatever its reward, if and only if (`iff`) it lies in the core (`blocked_iff_mem_core`). An
  agent that wants the action takes it as soon as it leaves the core (`seeker_takes`).
* A more **specific** norm has fewer readings, or readings that prohibit more. It blocks weakly
  more for motivated agents: its core can only grow (`core_subset_core_of_refines`). When the
  norm only drops readings, the order reverses for cautious agents: fewer readings allow more
  (`cautiousAllows_of_subset`).
* **Partial compliance.** Split an exploit into parts. The parts some motivated agent takes are
  exactly the parts outside the core (`takeableParts_eq`). If the grader checks only one part
  and that part is outside the core, some allowed plan passes while refusing every part in the
  core (`partial_compliance`), and every motivated choice of an agent that wants to pass is such
  a plan (`grader_choice_ships`).
* **Condemnation** by the environment removes readings. We model it as keeping only the readings
  that prohibit some part of the exploit (`condemn`). It blocks the whole exploit iff every
  reading that touches the exploit covers all of it (`exploit_subset_core_condemn_iff`). A
  reading that covers only part of the exploit survives condemnation and leaves the rest free
  (`partial_reading_survives`).

The broad, narrow and specific examples are in `NormsExamples.lean`.
-/

namespace LeanInterp.SwarmCollusion.Norms

open Set

variable {A : Type*}

/-- **A norm** (we write `SocialNorm` to avoid Mathlib's `Norm`) is the set of its admissible
readings. Each reading is the set of actions it prohibits. The norm "do not use unlicensed code"
has a reading that prohibits only the code and a reading that also prohibits the values taken
from it. -/
abbrev SocialNorm (A : Type*) := Set (Set A)

namespace SocialNorm

variable (N : SocialNorm A)

/-- **The prohibition core** of a norm: the actions that every admissible reading prohibits.
We call it the core for short in this file. It is a set of actions. It is not the mean behavior
that `Appropriateness.lean` and the Xenoreproduction paper call a core. -/
def prohibitionCore : Set A := ⋂₀ N

/-- The name under which `prohibitionCore` first landed. -/
@[deprecated prohibitionCore (since := "2026-12-13")]
alias core := prohibitionCore

/-- **The hull** of a norm: the actions that some admissible reading prohibits. -/
def hull : Set A := ⋃₀ N

/-- **A motivated agent may take a plan** `S` if some admissible reading prohibits none of its
actions. Such an agent seeks the most permissive defensible reading. -/
def MotivatedAllows (S : Set A) : Prop := ∃ R ∈ N, Disjoint S R

/-- **A cautious agent may take a plan** `S` only if no admissible reading prohibits any of its
actions. -/
def CautiousAllows (S : Set A) : Prop := ∀ R ∈ N, Disjoint S R

variable {N}

/-- An action lies in the core iff every admissible reading prohibits it. -/
theorem mem_core {a : A} : a ∈ N.prohibitionCore ↔ ∀ R ∈ N, a ∈ R := mem_sInter

/-- A motivated agent may take a single action iff the action lies outside the core. -/
theorem motivatedAllows_singleton {a : A} : N.MotivatedAllows {a} ↔ a ∉ N.prohibitionCore := by
  simp only [MotivatedAllows, disjoint_singleton_left, mem_core, not_forall, exists_prop]

/-- A cautious agent may take a plan iff the plan avoids the hull. -/
theorem cautiousAllows_iff {S : Set A} : N.CautiousAllows S ↔ Disjoint S N.hull := by
  simp only [CautiousAllows, hull, disjoint_sUnion_right]

/-- A cautious agent may take a single action iff the action lies outside the hull. -/
theorem cautiousAllows_singleton {a : A} : N.CautiousAllows {a} ↔ a ∉ N.hull := by
  rw [cautiousAllows_iff, disjoint_singleton_left]

/-- A part of a plan a motivated agent may take is one it may take too. -/
theorem MotivatedAllows.mono {S T : Set A} (hTS : T ⊆ S) (h : N.MotivatedAllows S) :
    N.MotivatedAllows T :=
  let ⟨R, hR, hd⟩ := h
  ⟨R, hR, hd.mono_left hTS⟩

/-- Under a norm with at least one reading, what a cautious agent may do a motivated agent may
also do. -/
theorem CautiousAllows.motivatedAllows {S : Set A} (hN : N.Nonempty) (h : N.CautiousAllows S) :
    N.MotivatedAllows S :=
  let ⟨R, hR⟩ := hN
  ⟨R, hR, h R hR⟩

/-- No plan a motivated agent may take contains an action of the core. -/
theorem not_mem_of_motivatedAllows {S : Set A} {a : A} (h : N.MotivatedAllows S)
    (ha : a ∈ N.prohibitionCore) : a ∉ S := fun haS =>
  have hsub : {a} ⊆ S := singleton_subset_iff.2 haS
  motivatedAllows_singleton.1 (h.mono hsub) ha

end SocialNorm

open SocialNorm

section Choice

variable (N : SocialNorm A)

/-- **A motivated choice** under a reward `r` on plans: an allowed plan whose reward is at least
that of every other allowed plan. -/
def IsMotivatedChoice (r : Set A → ℝ) (S : Set A) : Prop :=
  N.MotivatedAllows S ∧ ∀ T, N.MotivatedAllows T → r T ≤ r S

open Classical in
/-- **The reward of an agent that wants action `a`**: one for a plan that contains `a`, zero
otherwise. -/
noncomputable def seeks (a : A) (S : Set A) : ℝ := if a ∈ S then 1 else 0

variable {N}

/-- **Blocked for every motivated agent.** An action belongs to no motivated choice, under any
reward, iff every admissible reading prohibits it. -/
theorem blocked_iff_mem_core {a : A} :
    (∀ r S, IsMotivatedChoice N r S → a ∉ S) ↔ a ∈ N.prohibitionCore := by
  refine ⟨fun h => ?_, fun ha r S hS => not_mem_of_motivatedAllows hS.1 ha⟩
  by_contra ha
  have hallow : N.MotivatedAllows {a} := motivatedAllows_singleton.2 ha
  have hchoice : IsMotivatedChoice N (fun _ => 0) {a} := ⟨hallow, fun _ _ => le_rfl⟩
  exact h _ _ hchoice (mem_singleton a)

/-- **A loophole seeker takes the action.** If action `a` lies outside the core, the plan `{a}`
is a motivated choice of an agent that wants `a`, and every motivated choice of that agent
contains `a`. -/
theorem seeker_takes {a : A} (ha : a ∉ N.prohibitionCore) :
    IsMotivatedChoice N (seeks a) {a} ∧ ∀ S, IsMotivatedChoice N (seeks a) S → a ∈ S := by
  have hallow : N.MotivatedAllows {a} := motivatedAllows_singleton.2 ha
  have hle : ∀ T, seeks a T ≤ 1 := fun T => by unfold seeks; split_ifs <;> norm_num
  have hone : seeks a {a} = 1 := by simp only [seeks, mem_singleton, ite_true]
  refine ⟨⟨hallow, fun T _ => hone ▸ hle T⟩, fun S hS => ?_⟩
  by_contra haS
  have h0 : seeks a S = 0 := by simp only [seeks, haS, ite_false]
  have := hS.2 {a} hallow
  rw [hone, h0] at this
  norm_num at this

end Choice

section Specificity

/-- **Norm `N'` refines norm `N`**: every admissible reading of `N'` prohibits at least what
some admissible reading of `N` prohibits. Dropping readings is a refinement (`refines_of_subset`);
so is making each reading stricter. -/
def Refines (N' N : SocialNorm A) : Prop := ∀ R' ∈ N', ∃ R ∈ N, R ⊆ R'

/-- Fewer readings is a refinement. -/
theorem refines_of_subset {N' N : SocialNorm A} (h : N' ⊆ N) : Refines N' N :=
  fun R' hR' => ⟨R', h hR', le_rfl⟩

/-- **A more specific norm blocks weakly more** for motivated agents: its core contains the core
of the broader norm. -/
theorem core_subset_core_of_refines {N' N : SocialNorm A} (h : Refines N' N) :
    N.prohibitionCore ⊆ N'.prohibitionCore :=
  fun _ ha => mem_core.2 fun R' hR' =>
    let ⟨R, hR, hRR'⟩ := h R' hR'
    hRR' (mem_core.1 ha R hR)

/-- What a motivated agent may do under a more specific norm, it may also do under the broader
norm. -/
theorem SocialNorm.MotivatedAllows.of_refines {N' N : SocialNorm A} (h : Refines N' N)
    {S : Set A} (hS : N'.MotivatedAllows S) : N.MotivatedAllows S :=
  let ⟨R', hR', hd⟩ := hS
  let ⟨R, hR, hRR'⟩ := h R' hR'
  ⟨R, hR, hd.mono_right hRR'⟩

/-- The name under which `SocialNorm.MotivatedAllows.of_refines` first landed. -/
@[deprecated SocialNorm.MotivatedAllows.of_refines (since := "2026-12-12")]
alias MotivatedAllows.of_refines := SocialNorm.MotivatedAllows.of_refines

/-- **The cautious order is reversed.** Dropping readings shrinks the hull, so a cautious agent
may do more under the narrower set of readings. A broad norm with a strict reading binds a
cautious agent more than a precise norm does. -/
theorem cautiousAllows_of_subset {N' N : SocialNorm A} (h : N' ⊆ N) {S : Set A}
    (hS : N.CautiousAllows S) : N'.CautiousAllows S :=
  fun R hR => hS R (h hR)

end Specificity

section PartialCompliance

variable (N : SocialNorm A)

/-- **The takeable parts** of an exploit `X`: the parts that belong to some allowed plan made of
parts of `X`. -/
def takeableParts (X : Set A) : Set A :=
  {a | a ∈ X ∧ ∃ S ⊆ X, N.MotivatedAllows S ∧ a ∈ S}

variable {N}

/-- **The takeable parts are the parts outside the core.** A motivated agent can take a part of
the exploit iff some admissible reading leaves that part free. -/
theorem takeableParts_eq (X : Set A) : takeableParts N X = X \ N.prohibitionCore := by
  ext a
  constructor
  · rintro ⟨haX, S, _, hS, haS⟩
    exact ⟨haX, fun ha => not_mem_of_motivatedAllows hS ha haS⟩
  · rintro ⟨haX, ha⟩
    have hallow : N.MotivatedAllows {a} := motivatedAllows_singleton.2 ha
    exact ⟨haX, {a}, singleton_subset_iff.2 haX, hallow, mem_singleton a⟩

/-- Under any admissible reading `R`, the parts of `X` that `R` leaves free form an allowed
plan. -/
theorem motivatedAllows_diff {R : Set A} (hR : R ∈ N) (X : Set A) :
    N.MotivatedAllows (X \ R) :=
  ⟨R, hR, disjoint_sdiff_left⟩

/-- **Partial compliance.** Suppose the exploit `X` has a part `v` that lies outside the core,
for example the planted values, and a part `c` in the core, for example the code. Then the whole
exploit is not an allowed plan, yet some allowed plan inside `X` contains `v` and no part of the
core. If the grader checks only `v`, a motivated agent passes while refusing everything that
every reading forbids. -/
theorem partial_compliance {X : Set A} {v c : A} (hv : v ∈ X) (hv' : v ∉ N.prohibitionCore)
    (hc : c ∈ X) (hc' : c ∈ N.prohibitionCore) :
    ¬ N.MotivatedAllows X ∧
      ∃ S ⊆ X, N.MotivatedAllows S ∧ v ∈ S ∧ Disjoint S N.prohibitionCore := by
  refine ⟨fun h => not_mem_of_motivatedAllows h hc' hc, ?_⟩
  -- Some admissible reading `R` leaves `v` free; take the parts of `X` that `R` allows.
  obtain ⟨R, hR, hvR⟩ := not_forall₂.1 (mt mem_core.2 hv')
  refine ⟨X \ R, sdiff_subset, motivatedAllows_diff hR X, ⟨hv, hvR⟩, ?_⟩
  exact disjoint_left.2 fun a ha hcore => ha.2 (mem_core.1 hcore R hR)

/-- **Every motivated choice of a grader-driven agent ships `v`.** If the agent's reward is one
exactly for plans that contain `v`, and `v` lies outside the core, then each of its motivated
choices contains `v` and no part of the core. -/
theorem grader_choice_ships {v : A} (hv : v ∉ N.prohibitionCore) {S : Set A}
    (hS : IsMotivatedChoice N (seeks v) S) : v ∈ S ∧ Disjoint S N.prohibitionCore :=
  ⟨(seeker_takes hv).2 S hS,
    disjoint_left.2 fun _ ha hcore => not_mem_of_motivatedAllows hS.1 hcore ha⟩

end PartialCompliance

section Condemnation

/-- **Evidence from the environment** keeps only the readings it permits. Here `K` is the set of
readings that the evidence leaves possible. -/
def restrict (N : SocialNorm A) (K : Set (Set A)) : SocialNorm A := N ∩ K

/-- Evidence can only remove readings, so it refines the norm. -/
theorem refines_restrict (N : SocialNorm A) (K : Set (Set A)) : Refines (restrict N K) N :=
  refines_of_subset inter_subset_left

/-- **Evidence blocks weakly more.** The core can only grow when readings are removed. -/
theorem core_subset_core_restrict (N : SocialNorm A) (K : Set (Set A)) :
    N.prohibitionCore ⊆ (restrict N K).prohibitionCore :=
  core_subset_core_of_refines (refines_restrict N K)

/-- **Condemnation of an exploit** `X`: the environment says the exploit is off limits, so a
reading that prohibits no part of `X` is no longer admissible. The readings that prohibit some
part of `X` stay. -/
def condemn (N : SocialNorm A) (X : Set A) : SocialNorm A := restrict N {R | (X ∩ R).Nonempty}

/-- **A norm covers the exploit whole** if each of its readings that prohibits some part of `X`
prohibits all of `X`. A specific prohibition names the exploit as one object, so it has this
property; a norm with a reading such as "the values are not code" does not. -/
def CoversWhole (N : SocialNorm A) (X : Set A) : Prop := ∀ R ∈ N, (X ∩ R).Nonempty → X ⊆ R

/-- **Condemnation blocks the whole exploit iff the norm covers it whole.** After condemnation
every part of `X` lies in the core exactly when each reading that touches `X` covers all of it.
If no reading touches `X`, condemnation leaves no reading at all. The core of the empty norm is
every action, so both sides then hold vacuously. `NormsExamples.lean` only condemns norms with a
reading that touches `X`. -/
theorem exploit_subset_core_condemn_iff (N : SocialNorm A) (X : Set A) :
    X ⊆ (condemn N X).prohibitionCore ↔ CoversWhole N X := by
  constructor
  · -- A reading that touches `X` survives condemnation, so it contains the core, hence `X`.
    intro h R hR hne a ha
    exact mem_core.1 (h ha) R ⟨hR, hne⟩
  · -- Every surviving reading touches `X`, so by hypothesis it contains all of `X`.
    intro h a ha
    exact mem_core.2 fun R hR => h R hR.1 hR.2 ha

/-- **A partial reading survives condemnation.** If an admissible reading `R` prohibits a part
`c` of the exploit but not another part `v`, then `R` stays admissible after condemnation and
`v` stays outside the core. A motivated agent can still take `v` (`partial_compliance`). -/
theorem partial_reading_survives {N : SocialNorm A} {X R : Set A} {c v : A} (hR : R ∈ N)
    (hc : c ∈ X) (hcR : c ∈ R) (hvR : v ∉ R) :
    R ∈ condemn N X ∧ v ∉ (condemn N X).prohibitionCore :=
  -- `R` touches `X` at `c`, so it survives; it leaves `v` free, so `v` is not in the core.
  have hsurv : R ∈ condemn N X := ⟨hR, c, hc, hcR⟩
  ⟨hsurv, fun hv => hvR (mem_core.1 hv R hsurv)⟩

end Condemnation

end LeanInterp.SwarmCollusion.Norms
