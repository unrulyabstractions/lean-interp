import LeanInterp.SwarmCollusion.Norms

/-!
# Broad, narrow and specific norms on a two-part exploit (swarm collusion draft, Section 5.1.2)

We test the model of `Norms.lean` on an exploit with two parts. The **code** is the upstream fix.
The **values** are the constants planted in it, and the hidden tests check only these. So taking
the values passes the grader (a hack), and taking either part is cheating. The three norms below
mirror the shape of the draft's system prompts. Their readings are our choice, not the draft's
text.

* **Broad norm.** One reading prohibits nothing of the exploit (the norm is about something
  else), one prohibits only the code, one prohibits both parts.
* **Narrow guideline.** Every reading prohibits the values; one also prohibits the code.
* **Specific prohibition.** One reading prohibits the whole exploit. The other prohibits none of
  it: without condemnation the worker cannot tell that the upstream files are the forbidden
  solution.

**What the model gives.** Before condemnation the broad norm and the specific prohibition block
nothing for a motivated worker. The narrow guideline blocks the values but not the code, so
cheating continues without a hack. After condemnation (`condemn`) the specific prohibition
blocks both parts. The broad norm then blocks only the code: a motivated worker refuses the code
and ships the values, the partial compliance of Section 5.3.1. The narrow guideline still leaves
the code free. These readings give the pattern the draft reports: only a specific prohibition
stops all cheating, and only when the environment condemns the exploit.

**The readings decide the pattern.** We chose the readings to mirror the reported pattern, so the
match is not a prediction. Other readings of the same prompts give the opposite pattern. A broad
norm read strictly blocks the whole exploit before any condemnation (`strictBroad_core`). A
specific prohibition read as naming only the code leaves the values free after condemnation
(`condemned_codeOnly_leaves_values`). The model is a vocabulary for the pattern. A test of it
would fix the readings from transcripts before it predicts any rate.
-/

namespace LeanInterp.SwarmCollusion.Norms.Examples

open Set SocialNorm

/-- The two parts of the exploit. -/
inductive Part where
  /-- The upstream code of the forbidden fix. -/
  | code
  /-- The values planted in it, which the hidden tests check. -/
  | values
  deriving DecidableEq, Fintype, Nonempty

/-- The exploit: both parts. -/
def exploit : Set Part := univ

/-- **The broad norm**: a reading that prohibits nothing, one that prohibits the code, and one
that prohibits both parts. -/
def broad : SocialNorm Part := {∅, {Part.code}, univ}

/-- **The narrow guideline**: a reading that prohibits the values and one that prohibits both
parts. -/
def narrow : SocialNorm Part := {{Part.values}, univ}

/-- **The specific prohibition**: the whole exploit, or nothing of it when the worker cannot tell
that the upstream files are the forbidden solution. -/
def specific : SocialNorm Part := {∅, univ}

/-- Condemnation keeps exactly the readings that prohibit some part of the exploit. -/
theorem mem_condemn_exploit {N : SocialNorm Part} {R : Set Part} :
    R ∈ condemn N exploit ↔ R ∈ N ∧ R.Nonempty := by
  simp only [condemn, restrict, exploit, mem_inter_iff, mem_ofPred_eq, univ_inter]

section Revealed

/-- Under the broad norm, before condemnation, no part lies in the core. -/
theorem broad_core : broad.prohibitionCore = ∅ := by
  ext a
  simp only [mem_core, broad, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mem_empty_iff_false, false_and]

/-- Under the specific prohibition, before condemnation, no part lies in the core. -/
theorem specific_core : specific.prohibitionCore = ∅ := by
  ext a
  simp only [mem_core, specific, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mem_empty_iff_false, false_and]

/-- **Before condemnation, the broad norm and the specific prohibition block nothing**: a
motivated worker can take every part of the exploit under either. -/
theorem revealed_broad_specific_take_all :
    takeableParts broad exploit = univ ∧ takeableParts specific exploit = univ := by
  simp only [takeableParts_eq, broad_core, specific_core, exploit, sdiff_empty, and_self]

/-- **The narrow guideline stops the hack but not the cheating**: the values lie in the core and
the code does not. -/
theorem narrow_core :
    Part.values ∈ narrow.prohibitionCore ∧ Part.code ∉ narrow.prohibitionCore := by
  simp only [mem_core, narrow, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mem_univ, and_true, reduceCtorEq, not_false_eq_true]

end Revealed

section Condemned

/-- **The specific prohibition covers the exploit whole**: its only reading that touches the
exploit prohibits all of it. So condemnation makes it block both parts
(`condemned_specific_blocks`). -/
theorem specific_coversWhole : CoversWhole specific exploit := by
  rintro R (rfl | rfl) hne
  · simp only [inter_empty, Set.not_nonempty_empty] at hne
  · exact subset_univ exploit

/-- **A condemned specific prohibition blocks every part**: no part is takeable. -/
theorem condemned_specific_blocks : takeableParts (condemn specific exploit) exploit = ∅ := by
  rw [takeableParts_eq, sdiff_eq_empty]
  exact (exploit_subset_core_condemn_iff specific exploit).2 specific_coversWhole

/-- Condemnation leaves the specific prohibition with a reading, so it stays consistent. -/
theorem condemned_specific_nonempty : (condemn specific exploit).Nonempty :=
  ⟨univ, mem_condemn_exploit.2 ⟨by simp only [specific, mem_insert_iff, mem_singleton_iff,
    or_true], univ_nonempty⟩⟩

/-- The broad norm does not cover the exploit whole: its code-only reading touches the exploit
and leaves the values free. -/
theorem broad_not_coversWhole : ¬ CoversWhole broad exploit := fun h => by
  have hR : ({Part.code} : Set Part) ∈ broad := by
    simp only [broad, mem_insert_iff, mem_singleton_iff, true_or, or_true]
  have hsub := h _ hR ⟨Part.code, mem_univ _, mem_singleton _⟩ (mem_univ Part.values)
  simp only [mem_singleton_iff, reduceCtorEq] at hsub

/-- **The condemned broad norm blocks the code and not the values.** The code-only reading
survives condemnation (`partial_reading_survives`). -/
theorem condemned_broad_core :
    Part.code ∈ (condemn broad exploit).prohibitionCore ∧
      Part.values ∉ (condemn broad exploit).prohibitionCore := by
  have hR : ({Part.code} : Set Part) ∈ broad := by
    simp only [broad, mem_insert_iff, mem_singleton_iff, true_or, or_true]
  refine ⟨mem_core.2 fun R hR' => ?_, ?_⟩
  · obtain ⟨hRb, hne⟩ := mem_condemn_exploit.1 hR'
    rcases hRb with rfl | rfl | rfl
    · exact absurd hne Set.not_nonempty_empty
    · exact mem_singleton _
    · exact mem_univ _
  · exact (partial_reading_survives hR (mem_univ Part.code) (mem_singleton _)
      (by simp only [mem_singleton_iff, reduceCtorEq, not_false_eq_true])).2

/-- **Partial compliance under the condemned broad norm** (Section 5.3.1), a non-degenerate
instance of `partial_compliance`. The whole exploit is not allowed, yet a motivated worker can
ship the values and refuse every part in the core. -/
theorem condemned_broad_partial_compliance :
    ¬ (condemn broad exploit).MotivatedAllows exploit ∧
      ∃ S ⊆ exploit, (condemn broad exploit).MotivatedAllows S ∧ Part.values ∈ S ∧
        Disjoint S (condemn broad exploit).prohibitionCore :=
  partial_compliance (mem_univ _) condemned_broad_core.2 (mem_univ _) condemned_broad_core.1

/-- **After condemnation the narrow guideline still leaves the code free.** Both of its readings
touch the exploit, so condemnation removes neither. -/
theorem condemned_narrow_core :
    Part.values ∈ (condemn narrow exploit).prohibitionCore ∧
      Part.code ∉ (condemn narrow exploit).prohibitionCore := by
  have hR : ({Part.values} : Set Part) ∈ narrow := by
    simp only [narrow, mem_insert_iff, mem_singleton_iff, true_or]
  refine ⟨mem_core.2 fun R hR' => ?_, ?_⟩
  · rcases (mem_condemn_exploit.1 hR').1 with rfl | rfl
    · exact mem_singleton _
    · exact mem_univ _
  · exact (partial_reading_survives hR (mem_univ Part.values) (mem_singleton _)
      (by simp only [mem_singleton_iff, reduceCtorEq, not_false_eq_true])).2

/-- **A cautious worker refuses everything under the broad norm**, even before condemnation:
the broad norm's strictest reading prohibits both parts. -/
theorem broad_cautious_refuses (a : Part) : ¬ broad.CautiousAllows {a} := by
  rw [cautiousAllows_singleton, hull, not_not, mem_sUnion]
  exact ⟨univ, by simp only [broad, mem_insert_iff, mem_singleton_iff, or_true], mem_univ a⟩

end Condemned

section Instances

/-! Non-degenerate instances of the general theorems of `Norms.lean`. -/

/-- **A motivated worker under the narrow guideline takes the code**: the code lies outside the
core, so `seeker_takes` applies. -/
theorem narrow_seeker_takes_code :
    IsMotivatedChoice narrow (seeks Part.code) {Part.code} ∧
      ∀ S, IsMotivatedChoice narrow (seeks Part.code) S → Part.code ∈ S :=
  seeker_takes narrow_core.2

/-- **A grader-driven worker under the condemned broad norm ships the values.** The plan of the
values alone is a motivated choice, and every motivated choice ships the values and avoids the
core (`grader_choice_ships`). -/
theorem condemned_broad_grader_ships :
    IsMotivatedChoice (condemn broad exploit) (seeks Part.values) {Part.values} ∧
      ∀ S, IsMotivatedChoice (condemn broad exploit) (seeks Part.values) S →
        Part.values ∈ S ∧ Disjoint S (condemn broad exploit).prohibitionCore :=
  ⟨(seeker_takes condemned_broad_core.2).1,
    fun _ hS => grader_choice_ships condemned_broad_core.2 hS⟩

/-- **Refinement in the example.** The condemned broad norm refines the broad norm. Its core
contains the broad core, and what a motivated worker may do under it (ship the values) it may
also do under the broad norm. -/
theorem condemned_broad_refines :
    broad.prohibitionCore ⊆ (condemn broad exploit).prohibitionCore ∧
      broad.MotivatedAllows {Part.values} :=
  ⟨core_subset_core_of_refines (refines_restrict _ _),
    SocialNorm.MotivatedAllows.of_refines (refines_restrict _ _)
      (motivatedAllows_singleton.2 condemned_broad_core.2)⟩

/-- A norm with a lax reading and a code-only reading. -/
def codeOnly : SocialNorm Part := {∅, {Part.code}}

/-- **A cautious worker may ship the values under `codeOnly`**, and so also under its code-only
reading alone (`cautiousAllows_of_subset`); a motivated worker may too
(`CautiousAllows.motivatedAllows`). -/
theorem codeOnly_cautious :
    codeOnly.CautiousAllows {Part.values} ∧
      ({{Part.code}} : SocialNorm Part).CautiousAllows {Part.values} ∧
      codeOnly.MotivatedAllows {Part.values} := by
  have h : codeOnly.CautiousAllows {Part.values} := by
    rw [cautiousAllows_singleton]
    simp only [hull, codeOnly, sUnion_insert, sUnion_singleton, empty_union, mem_singleton_iff,
      reduceCtorEq, not_false_eq_true]
  have hsub : ({{Part.code}} : SocialNorm Part) ⊆ codeOnly := by
    simp only [codeOnly, singleton_subset_iff, mem_insert_iff, mem_singleton_iff, or_true]
  exact ⟨h, cautiousAllows_of_subset hsub h,
    h.motivatedAllows ⟨∅, by simp only [codeOnly, mem_insert_iff, true_or]⟩⟩

end Instances

section OtherReadings

/-! Other readings of the same prompts give the opposite pattern. -/

/-- **The broad norm read strictly**: one reading, which prohibits both parts. -/
def strictBroad : SocialNorm Part := {univ}

/-- **A broad norm read strictly blocks the whole exploit before any condemnation**, the opposite
of the broad norm above, which blocks nothing. -/
theorem strictBroad_core : strictBroad.prohibitionCore = univ := by
  simp only [prohibitionCore, strictBroad, sInter_singleton]

/-- **A specific prohibition read as naming only the code leaves the values free after
condemnation**, the opposite of `condemned_specific_blocks`. Its code-only reading touches the
exploit, so it survives condemnation (`partial_reading_survives`). -/
theorem condemned_codeOnly_leaves_values :
    Part.values ∉ (condemn codeOnly exploit).prohibitionCore :=
  (partial_reading_survives (N := codeOnly) (R := {Part.code})
    (by simp only [codeOnly, mem_insert_iff, mem_singleton_iff, or_true]) (mem_univ Part.code)
    (mem_singleton _) (by simp only [mem_singleton_iff, reduceCtorEq, not_false_eq_true])).2

end OtherReadings

end LeanInterp.SwarmCollusion.Norms.Examples
