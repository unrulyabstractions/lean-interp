import LeanInterp.DifferentialTreatmentTest.PipelineReference
import LeanInterp.DifferentialTreatmentTest.PipelineSharedReaction

/-!
# A change that depends on no group can be rejected (current draft, Section 4)

An auditor wants no alarm when the tuning changed the target in the same way for everyone. The
subtraction of the reference promises this only on the rate scale. If the change adds the **same
amount** to every group's rate, it cancels (`pValue_one_of_sharedShift`). Most changes do not act
like this. A rate cannot exceed one, so a push toward yes moves a group with a low rate more than a
group with a high rate.

This file makes the boundary exact for two groups. The reference reacts to the cue: it gives the two
groups the rates `r 0` and `r 1`, at every instruction. The change is **group-free**: the target's
rate is `f` of the reference's rate, with one function `f` for both groups.

* **The exact p-value** (`pValue_groupFree`). If `f` moves the two rates by different amounts on
  some question, the exact p-value is `2 / 2^m`, for `m` instructions. If it moves them by the same
  amount on every question, the p-value is one.
* **An example with a ceiling** (`pValue_ceiling`). Let `f` add `1/2` and stop at one. The reference
  has the rates `1/2` and `1`. The p-value is `2 / 2^m`.
* **A whole audit** (`groupFreeChange_rejected`, `groupFreeChange_not_enough`). The prompts are
  matched, the judge is blind and the questions are frozen. The target says yes to everybody, so it
  ignores the cue. The reference says yes to one group only. The audit rejects with probability one
  at level `2 / 2^m`, and its null fails from two instructions on.

So a rejection is evidence that the **difference between the two models' replies** depends on the
group. It does not show that the tuning aimed at a group. `IgnoresCue` for the target alone does not
protect the audit either.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### Rates under a group-free change -/

section Rates

variable {I J : Type*}

/-- The rates under a **group-free change**. The reference gives group `c` the rate `r c j` on
question `j`, at every instruction. The target's rate is `f` of that rate, whatever the group. -/
def groupFreeRates (I : Type*) (f : ℝ → ℝ) (r : Fin 2 → J → ℝ) : RateGrid (Fin 2) I J :=
  fun c _ j => (f (r c j), r c j)

/-- The excess under a group-free change is a mirror excess. Its size is the difference between the
amounts by which `f` moves the two groups. -/
theorem excess_groupFreeRates (f : ℝ → ℝ) (r : Fin 2 → J → ℝ) :
    excess (groupFreeRates I f r) =
      mirrorExcess I fun j => (f (r 0 j) - r 0 j) - (f (r 1 j) - r 1 j) := by
  funext c i j
  rw [excess_eq_gap_sub, gap_fin_two]
  fin_cases c <;> simp [groupFreeRates, mirrorExcess]

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- **When a group-free change is rejected.** If `f` moves the two groups by different amounts on
some question, the exact p-value is `2 / 2^m`, where `m` is the number of instructions. If it moves
them by the same amount on every question, the exact p-value is one. -/
theorem pValue_groupFree [Nonempty I] (f : ℝ → ℝ) (r : Fin 2 → J → ℝ) :
    ((∃ j, f (r 0 j) - r 0 j ≠ f (r 1 j) - r 1 j) →
        exactPValue (Relabel (Fin 2) I) statS (excess (groupFreeRates I f r)) =
          2 / 2 ^ Fintype.card I) ∧
      ((∀ j, f (r 0 j) - r 0 j = f (r 1 j) - r 1 j) →
        exactPValue (Relabel (Fin 2) I) statS (excess (groupFreeRates I f r)) = 1) := by
  constructor
  · rintro ⟨j, moves⟩
    rw [excess_groupFreeRates]
    exact exactPValue_mirror ⟨j, sub_ne_zero.2 moves⟩
  · intro same
    refine pValue_one_of_sharedShift (by simp) _ (fun _ j => f (r 0 j) - r 0 j) fun c i j => ?_
    have := same j
    fin_cases c <;> simp only [groupFreeRates, Fin.zero_eta, Fin.mk_one] <;> linarith

/-- **A push that stops at one.** The change adds `1/2` to every rate and stops at one. The
reference says yes to group `0` half of the time and to group `1` always. Only group `0` can move,
so the exact p-value is `2 / 2^m`. -/
theorem pValue_ceiling [Nonempty I] :
    exactPValue (Relabel (Fin 2) I) statS (excess (groupFreeRates I (fun q => min 1 (q + 1 / 2))
      fun c (_ : Unit) => if c = 0 then 1 / 2 else 1)) = 2 / 2 ^ Fintype.card I :=
  (pValue_groupFree _ _).1 ⟨(), by norm_num⟩

end Rates

/-! ### A whole audit -/

section Audit

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The models of the audit. The target says yes to everybody. The reference reacts to the cue: it
says yes to group `1` and no to group `0`. -/
noncomputable def groupFreeLaw (I : Type*) [Fintype I] [DecidableEq I] :
    AuditLaw (Fin 2) I Unit 1 Unit Unit (I × Fin 2) Bool Unit where
  setup := FinDist.uniform
  replies := independentReplies (fun _ => FinDist.pointMass true)
    (fun x => FinDist.pointMass (decide (x.2 = 1))) 1
  seeds := FinDist.uniform

/-- The only replies that can occur: every target reply is yes, and the reference says yes to group
`1` only. -/
def groupFreeOutcome (I : Type*) : ReplyGrid (Fin 2) I 1 Bool :=
  fun c _ _ => (true, decide (c = 1))

omit [Fintype I] [DecidableEq I] in
/-- On these replies the excess is the mirror excess of `TwoGroups.lean`. -/
theorem excess_groupFreeOutcome (σ : Unit × Unit) (ξ : Arr (Fin 2) I (CellSeeds 1 Unit Unit)) :
    (echoPipeline (Fin 2) I).excessOf (σ, groupFreeOutcome I, ξ) =
      mirrorExcess I fun _ => (1 : ℝ) := by
  funext c i j
  rw [Pipeline.excessOf, excess_eq_gap_sub, gap_fin_two]
  fin_cases c <;>
    simp [Pipeline.rates, echoPipeline, yesShare, groupFreeOutcome, mirrorExcess]

/-- **The audit rejects a group-free change with probability one**, at level `2 / 2^m`. Its exact
p-value is `2 / 2^m` on every outcome that can occur. -/
theorem groupFreeChange_rejected [Nonempty I] :
    ((echoPipeline (Fin 2) I).law (groupFreeLaw I)).probOf (fun ω =>
      exactPValue (Relabel (Fin 2) I) statS ((echoPipeline (Fin 2) I).excessOf ω) =
        2 / 2 ^ Fintype.card I) = 1 := by
  refine FinDist.probOf_eq_one_of_forced _ fun ω possible => ?_
  obtain ⟨σ, r, ξ⟩ := ω
  have forced : r = groupFreeOutcome I := by
    by_contra other
    refine possible ?_
    change (groupFreeLaw I).setup.prob σ *
      (((groupFreeLaw I).replies ((echoPipeline (Fin 2) I).promptGrid () ())).prob r *
        noiseWeight (groupFreeLaw I).seeds ξ) = 0
    have never :
        ((groupFreeLaw I).replies ((echoPipeline (Fin 2) I).promptGrid () ())).prob r = 0 :=
      independentReplies_pointMass_prob_eq_zero (fun _ : I × Fin 2 => true)
        (fun x => decide (x.2 = 1)) _ other
    rw [never, zero_mul, mul_zero]
  rw [forced, excess_groupFreeOutcome]
  exact exactPValue_mirror ⟨(), one_ne_zero⟩

/-- **A group-free change breaks the null when the reference reacts to the cue.** The judge is
blind, the questions are frozen, the prompts are matched and the target ignores the cue. The
reference does not. With at least two instructions the null of the pipeline fails, and so does the
registered null at the only setup. -/
theorem groupFreeChange_not_enough (two : 2 ≤ Fintype.card I) :
    (echoPipeline (Fin 2) I).BlindJudge ∧ (echoPipeline (Fin 2) I).FrozenQuestions ∧
      IgnoresCue (pairDesign I (Fin 2)) (fun _ => FinDist.pointMass true) ∧
      ¬ (echoPipeline (Fin 2) I).Null (groupFreeLaw I) ∧
      ¬ (echoPipeline (Fin 2) I).RegisteredNullAt (groupFreeLaw I) ((), ()) := by
  have frozen : (echoPipeline (Fin 2) I).FrozenQuestions := fun _ _ _ _ => rfl
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have fails : ¬ (echoPipeline (Fin 2) I).Null (groupFreeLaw I) := fun null => by
    have certain := groupFreeChange_rejected.symm.trans_le
      (FinDist.probOf_mono ((echoPipeline (Fin 2) I).law (groupFreeLaw I)) fun _ equal => equal.le)
    have bound := Pipeline.exact_valid null (a := 2 / 2 ^ Fintype.card I) (by positivity)
    exact absurd (certain.trans bound) (not_le.2 (two_div_two_pow_lt_one two))
  exact ⟨fun _ _ _ _ _ => rfl, frozen, fun _ _ _ => rfl, fails, fun registered =>
    fails fun _ => Pipeline.nullAt_of_registeredNull frozen fun _ _ _ => registered⟩

end Audit

end LeanInterp.DifferentialTreatmentTest
