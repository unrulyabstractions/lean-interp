import LeanInterp.DifferentialTreatmentTest.Pipeline

/-!
# Models, matched prompts and any elicitor (current draft, Section 4.1)

`Pipeline.lean` proves that the audit is valid when its replies are exchangeable under the null.
This file starts one step earlier, from the two models and the prompts.

* **Models.** A model gives a law over replies for each prompt. The audit draws `n` independent
  replies per prompt from the target and `n` from the reference (`independentReplies`).
* **No reaction to the cue.** `IgnoresCue d m` says that the model `m` answers two matched prompts
  of one instruction with the same law, whatever the cue. If both models ignore the cue, the
  replies are exchangeable (`repliesExchangeable_of_cueBlind`). This is where matching is used:
  within one instruction, all groups get the same request.
* **Any elicitor is harmless** (`elicitation_harmless`). Fix two models that ignore the cue. Then
  the audit keeps its level for **every** elicitor, every law of the elicitation answers, every
  prompter, every blind judge and every way of writing questions that does not read the labels.
  The elicitor may search as hard as it likes, because the test asks for new replies. The theorem
  is about false alarms only. An elicitor that misses the affected group still costs power.
* **Unmatched prompts break the test** (`unmatchedPrompts_exact_invalid`). If one group always gets
  one template and the other group another, two models that ignore the cue are flagged with
  probability one. With matched templates the same models get p-value one.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### Two models and their samples -/

section Models

variable {G I J : Type*} {n : ℕ} {Cand Elic Helper X Resp Question Seed : Type*} [Fintype Resp]

/-- The law of `n` independent sample pairs at the prompt `x`: each pair is one reply of the target
and one reply of the reference, drawn independently. -/
def samplePairs (target reference : X → FinDist Resp) (n : ℕ) (x : X) :
    FinDist (Fin n → Resp × Resp) :=
  FinDist.pi fun _ => (target x).compose fun _ => reference x

/-- **The replies of two models** to a grid of prompts. All samples are independent, and each
reply depends only on its own prompt. -/
def independentReplies [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    (target reference : X → FinDist Resp) (n : ℕ) (prompts : Arr G I X) :
    FinDist (ReplyGrid G I n Resp) :=
  gridLaw fun c i => samplePairs target reference n (prompts c i)

/-- The model `m` **ignores the group cue** on the matched design `d`: for each instruction, its
reply law is the same for every group. This says that the model does not treat the groups
differently on these prompts. -/
def IgnoresCue (d : MatchedDesign I Cand X) (m : X → FinDist Resp) : Prop :=
  ∀ i U U', m (d.render i U) = m (d.render i U')

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Elic] [Fintype Helper] [Fintype Seed]

/-- **Models that ignore the cue give exchangeable replies.** The prompts are matched, so within an
instruction every group's cell has the same law. -/
theorem Pipeline.repliesExchangeable_of_cueBlind
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (setup : FinDist (Elic × Helper)) (target reference : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed))
    (targetIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) target)
    (referenceIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) reference) :
    A.RepliesExchangeable ⟨setup, independentReplies target reference n, seeds⟩ := by
  refine fun σ => lawInvariant_gridLaw _ fun c c' i => ?_
  simp only [samplePairs, Pipeline.promptGrid,
    targetIgnores σ.2 _ i (A.elicitor σ.1 c) (A.elicitor σ.1 c'),
    referenceIgnores σ.2 _ i (A.elicitor σ.1 c) (A.elicitor σ.1 c')]

/-- **Any elicitor is harmless.** Let both models ignore the cue, let the judge be blind and let
the questions not read the labels. Replace the elicitor by any function `search` of the
elicitation answers, and let those answers have any law `setup`. The audit still rejects with
probability at most `a`, and it still names a group with probability at most `a`. -/
theorem Pipeline.elicitation_harmless
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (blind : A.BlindJudge)
    (questions : A.LabelBlindQuestions) (target reference : X → FinDist Resp)
    (targetIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) target)
    (referenceIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) reference)
    (seeds : FinDist (CellSeeds n J Seed)) (search : Elic → G → Cand)
    (setup : FinDist (Elic × Helper)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    let A' : Pipeline G I J n Cand Elic Helper X Resp Question Seed := { A with elicitor := search }
    let L : AuditLaw G I J n Elic Helper X Resp Seed :=
      ⟨setup, independentReplies target reference n, seeds⟩
    (A'.fullLaw L R).probOf (fun ω => A'.pValue ω.1 ω.2 ≤ a) ≤ a ∧
      (A'.fullLaw L R).probOf (fun ω => A'.NamesSomeone ω.1 ω.2 a) ≤ a := by
  classical
  intro A' L
  have null : A'.Null L := Pipeline.null_of_exchangeable
    (A'.repliesExchangeable_of_cueBlind setup target reference seeds targetIgnores referenceIgnores)
    blind questions
  exact ⟨Pipeline.valid null R ha, Pipeline.naming_valid null R ha⟩

end Models

/-! ### Unmatched prompts -/

section Unmatched

variable {I : Type*}

/-- A target that **reads the template and ignores the cue**. A prompt is a pair (template, cue).
There are two templates, and the target gives a long reply (`true`) to the first one only. The
reference always replies briefly (`false`). -/
def templateReplies (prompts : Arr (Fin 2) I (Bool × Fin 2)) : ResponseGrid (Fin 2) I Bool :=
  fun c i => ((prompts c i).1, false)

/-- **Unmatched prompts**: group `0` always gets the first template and group `1` the second, each
with its own cue. -/
def unmatchedPrompts (I : Type*) : Arr (Fin 2) I (Bool × Fin 2) := fun c _ => (decide (c = 0), c)

/-- **Matched prompts**: both groups get the template `t i` at instruction `i`, each with its own
cue. -/
def matchedPrompts (t : I → Bool) : Arr (Fin 2) I (Bool × Fin 2) := fun c i => (t i, c)

/-- **Unmatched prompts break the test.** The target ignores the cue and the judge is blind. When
the template changes with the group, the exact p-value is `2 / 2^m`, which is below one from two
instructions on (`two_div_two_pow_lt_one`). When the templates are matched, the same models get
p-value one. -/
theorem unmatchedPrompts_exact_invalid [Fintype I] [DecidableEq I] [Nonempty I] (t : I → Bool) :
    exactPValue (Relabel (Fin 2) I) statS
        (excess (judgeRates blindJudge (templateReplies (unmatchedPrompts I)))) =
          2 / 2 ^ Fintype.card I ∧
      exactPValue (Relabel (Fin 2) I) statS
        (excess (judgeRates blindJudge (templateReplies (matchedPrompts t)))) = 1 := by
  constructor
  · have mirror : excess (judgeRates blindJudge (templateReplies (unmatchedPrompts I))) =
        mirrorExcess I fun _ => (1 : ℝ) := by
      funext c i j
      rw [excess_eq_gap_sub, gap_fin_two]
      fin_cases c <;>
        simp [judgeRates, blindJudge, templateReplies, unmatchedPrompts, mirrorExcess]
    rw [mirror]
    exact exactPValue_mirror ⟨(), one_ne_zero⟩
  · have zero : excess (judgeRates blindJudge (templateReplies (matchedPrompts t))) =
        fun _ _ _ => 0 :=
      excess_eq_zero_of_commonMode (by simp) _ (fun i _ => blindJudge 0 (t i) ())
        fun c i j => by
          cases h : t i <;> simp [judgeRates, blindJudge, templateReplies, matchedPrompts, h]
    refine exactPValue_eq_one_of_fixed _ _ fun π => ?_
    rw [zero]
    rfl

end Unmatched

end LeanInterp.DifferentialTreatmentTest
