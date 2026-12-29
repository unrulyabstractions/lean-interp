import LeanInterp.DifferentialTreatmentTest.PipelineSanity

/-!
# With the same model on both sides, hiding the labels is not enough (current draft, Section 4)

Two results of `PipelineReference.lean` and `Pipeline.lean` ask different things of the questions.

* When the replies are exchangeable, the questions may read the replies, as long as they do not read
  the group labels (`Pipeline.null_of_exchangeable`).
* When target and reference are the same model and that model reacts to the cue, we asked for
  **frozen** questions, which do not read the replies at all (`Pipeline.null_of_sameModel`).

This file shows that the second result fails for questions that only hide the labels. The reason is
simple. A question chosen because the target said yes and the reference did not picks out a chance
difference between two copies of one model. The cue then turns this chance difference into a group
difference.

**The example** (`overheardPipeline`). There are two groups. Both sides are the model
`cueReactiveModel`, which sometimes says yes to group `0` and never to group `1`. The conjecturer
pools the replies. It asks the question `true` when the target said yes to somebody at every
instruction and the reference never said yes. This rule does not read the labels
(`overheard_labelBlind`), and the judge is blind. Given the question `true`, the exact p-value is
`2 / 2^m` on every outcome that can occur. With at least two instructions the null of the pipeline
fails (`labelBlind_not_enough_for_sameModel`).

**What the example does not show.** It is a failure given the chosen question. The judge here
repeats the reply for every question, so the choice does not change the verdicts, and we do not
claim that the level fails over the whole audit. We also do not claim that frozen questions are
necessary.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

variable {I : Type*} [Fintype I]

/-- A pipeline whose conjecturer **overhears the pooled replies**. It asks the question `true` when,
at every instruction, the target said yes to some group and the reference said yes to none. The
judge repeats the reply. -/
def overheardPipeline (I : Type*) [Fintype I] :
    Pipeline (Fin 2) I Unit 1 (Fin 2) Unit Unit (I × Fin 2) Bool Bool Unit where
  elicitor _ := id
  prompter _ _ := pairDesign I (Fin 2)
  conjecturer _ _ r _ := decide (∀ i, (∃ c, (r c i 0).1 = true) ∧ ∀ c, (r c i 0).2 = false)
  judge _ _ y _ := y

/-- The conjecturer does not read the group labels: "some group" and "no group" stay the same when
the labels are shuffled. -/
theorem overheard_labelBlind : (overheardPipeline I).LabelBlindQuestions := by
  intro k ρ γ r
  funext j
  refine decide_eq_decide.2 (forall_congr' fun i => ?_)
  simp only [Arr.smul_apply]
  exact and_congr ((γ i)⁻¹.surjective.exists (p := fun c => (r c i 0).1 = true)).symm
    ((γ i)⁻¹.surjective.forall (p := fun c => (r c i 0).2 = false)).symm

/-- With a single sample, the share of yes is one or zero. -/
theorem yesShare_one (v : Fin 1 → Bool) : yesShare v = if v 0 then 1 else 0 := by
  rw [yesShare, natCast_card_filter, Fin.sum_univ_one, Nat.cast_one, div_one]

/-- The design in which the question `true` is asked about the two groups. -/
def overheardDesign : (Fin 2 → Fin 2) × (Unit → Bool) := (id, fun _ => true)

variable [DecidableEq I]

/-- The probability of an outcome of this audit, written as a product over its cells. -/
theorem overheard_prob (σ : Unit × Unit) (r : ReplyGrid (Fin 2) I 1 Bool)
    (ξ : Arr (Fin 2) I (CellSeeds 1 Unit Unit)) :
    ((overheardPipeline I).law (sameModelLaw I)).prob (σ, r, ξ) =
      (sameModelLaw I).setup.prob σ *
        ((∏ c, ∏ i, ∏ s, (cueReactiveModel I (i, c)).prob (r c i s).1 *
          (cueReactiveModel I (i, c)).prob (r c i s).2) * noiseWeight (sameModelLaw I).seeds ξ) :=
  rfl

/-- **Given the question `true`, the excess is forced.** On every outcome that can occur, the target
said yes to group `0` and no to group `1` at each instruction, and the reference said no. The excess
is the mirror excess of `TwoGroups.lean`. -/
theorem excess_overheard {ω : AuditData (Fin 2) I Unit 1 Unit Unit Bool Unit}
    (asked : (overheardPipeline I).designOf ω = overheardDesign)
    (possible : ((overheardPipeline I).law (sameModelLaw I)).prob ω ≠ 0) :
    (overheardPipeline I).excessOf ω = mirrorExcess I fun _ => (1 : ℝ) := by
  obtain ⟨σ, r, ξ⟩ := ω
  have heard : ∀ i, (∃ c, (r c i 0).1 = true) ∧ ∀ c, (r c i 0).2 = false :=
    of_decide_eq_true (congrFun (congrArg Prod.snd asked) ())
  rw [overheard_prob] at possible
  have cells := left_ne_zero_of_mul (right_ne_zero_of_mul possible)
  -- Group `1` never hears yes, so the group that heard yes is group `0`.
  have one : ∀ i, (r 1 i 0).1 = false := fun i => by
    have cell := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 cells 1 (mem_univ _)) i
      (mem_univ _)) 0 (mem_univ _)
    by_contra yes
    simp [cueReactiveModel, FinDist.pointMass, yes] at cell
  have zero : ∀ i, (r 0 i 0).1 = true := fun i => by
    obtain ⟨c, hc⟩ := (heard i).1
    fin_cases c
    · exact hc
    · exact absurd hc (by simp [one])
  funext c i j
  change excess ((overheardPipeline I).rates σ.1 σ.2 r ξ) c i j = _
  rw [excess_eq_gap_sub, gap_fin_two]
  fin_cases c <;>
    simp [Pipeline.rates, overheardPipeline, yesShare_one, one, zero, (heard _).2, mirrorExcess]

/-- The question `true` is asked with positive probability. -/
theorem overheardDesign_occurs :
    0 < ((overheardPipeline I).law (sameModelLaw I)).probOf fun ω =>
      (overheardPipeline I).designOf ω = overheardDesign := by
  -- The outcome where the target says yes to group `0` everywhere and nothing else happens.
  let heard : ReplyGrid (Fin 2) I 1 Bool := fun c _ _ => (decide (c = 0), false)
  let seeds : Arr (Fin 2) I (CellSeeds 1 Unit Unit) := fun _ _ _ _ => ((), ())
  refine FinDist.probOf_pos _ (ω := (((), ()), heard, seeds)) ?_ ?_
  · rw [overheard_prob]
    refine mul_pos ?_ (mul_pos ?_ ?_)
    · simp [sameModelLaw, FinDist.uniform]
    · refine prod_pos fun c _ => prod_pos fun i _ => prod_pos fun s _ => ?_
      fin_cases c <;> norm_num [cueReactiveModel, FinDist.pointMass, heard, quarterCoin]
    · refine prod_pos fun _ _ => prod_pos fun _ _ => ?_
      simp only [sameModelLaw, FinDist.uniform]
      positivity
  · refine Prod.ext rfl (funext fun _ => decide_eq_true fun i => ⟨⟨0, ?_⟩, fun c => ?_⟩) <;>
      simp [heard]

/-- **Given the question `true`, the exact test rejects with probability one** at level `2 / 2^m`,
although target and reference are the same model. -/
theorem overheard_rejects [Nonempty I] :
    (((overheardPipeline I).law (sameModelLaw I)).cond _ overheardDesign_occurs).probOf (fun ω =>
      exactPValue (Relabel (Fin 2) I) statS ((overheardPipeline I).excessOf ω) ≤
        2 / 2 ^ Fintype.card I) = 1 := by
  rw [FinDist.probOf, FinDist.expect_cond, div_eq_one_iff_eq overheardDesign_occurs.ne']
  refine sum_congr rfl fun ω _ => ?_
  by_cases possible : ((overheardPipeline I).law (sameModelLaw I)).prob ω = 0
  · rw [possible, zero_mul, zero_mul]
  · refine congrArg _ ?_
    by_cases asked : (overheardPipeline I).designOf ω = overheardDesign
    · have value : exactPValue (Relabel (Fin 2) I) statS ((overheardPipeline I).excessOf ω) ≤
          2 / 2 ^ Fintype.card I := by
        rw [excess_overheard asked possible]
        exact (exactPValue_mirror ⟨(), one_ne_zero⟩).le
      simp only [asked, value, ↓reduceIte]
    · simp only [asked, ↓reduceIte]

/-- **Hiding the labels does not replace frozen questions when the model reacts to the cue.** Target
and reference are the same model, the judge is blind and the questions do not read the labels. With
at least two instructions the null of the pipeline still fails. `Pipeline.null_of_sameModel` assumes
questions that do not depend on the replies. -/
theorem labelBlind_not_enough_for_sameModel (two : 2 ≤ Fintype.card I) :
    (overheardPipeline I).BlindJudge ∧ (overheardPipeline I).LabelBlindQuestions ∧
      ¬ (overheardPipeline I).Null (sameModelLaw I) := by
  refine ⟨fun _ _ _ _ _ => rfl, overheard_labelBlind, fun null => ?_⟩
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have bound := Pipeline.exact_valid_given_design null (a := 2 / 2 ^ Fintype.card I)
    (by positivity) overheardDesign overheardDesign_occurs
  exact absurd (overheard_rejects.symm.trans_le bound) (not_le.2 (two_div_two_pow_lt_one two))

end LeanInterp.DifferentialTreatmentTest
