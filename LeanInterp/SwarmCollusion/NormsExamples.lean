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
the code free. This matches the pattern the draft reports: only a specific prohibition stops all
cheating, and only when the environment condemns the exploit.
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
theorem broad_core : broad.core = ∅ := by
  ext a
  simp only [mem_core, broad, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mem_empty_iff_false, false_and]

/-- Under the specific prohibition, before condemnation, no part lies in the core. -/
theorem specific_core : specific.core = ∅ := by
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
theorem narrow_core : Part.values ∈ narrow.core ∧ Part.code ∉ narrow.core := by
  simp only [mem_core, narrow, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mem_univ, and_true, reduceCtorEq, not_false_eq_true]

end Revealed

section Condemned

/-- **After condemnation the specific prohibition covers the exploit whole.** -/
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
    Part.code ∈ (condemn broad exploit).core ∧
      Part.values ∉ (condemn broad exploit).core := by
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
        Disjoint S (condemn broad exploit).core :=
  partial_compliance (mem_univ _) condemned_broad_core.2 (mem_univ _) condemned_broad_core.1

/-- **After condemnation the narrow guideline still leaves the code free.** Both of its readings
touch the exploit, so condemnation removes neither. -/
theorem condemned_narrow_core :
    Part.values ∈ (condemn narrow exploit).core ∧
      Part.code ∉ (condemn narrow exploit).core := by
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

end LeanInterp.SwarmCollusion.Norms.Examples
