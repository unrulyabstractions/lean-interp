import LeanInterp.DifferentialTreatmentTest.Pipeline

/-!
# Models, matched prompts and any elicitor (current draft, Section 4.1)

`Pipeline.lean` proves that the audit is valid when its replies are exchangeable. This file starts
one step earlier, from the two models and the prompts. It treats the **special case in which neither
model reacts to the cue**. Do not assume this case for a real audit: a reply that repeats the cue
already leaves it. `PipelineSharedReaction.lean` treats models that react.

* **Models.** A model gives a law over replies for each prompt. The audit draws `n` independent
  replies per prompt from the target and `n` from the reference (`independentReplies`).
* **No reaction to the cue.** `IgnoresCue d m` says that the model `m` answers two matched prompts
  of one instruction with the same law, whatever the cue. If both models ignore the cue, the
  replies are exchangeable (`repliesExchangeable_of_cueBlind`). This is where matching matters. If
  only the cue changes within an instruction, a model that does not read the cue satisfies
  `IgnoresCue`. If the rest of the wording changes too, such a model can violate it.
* **Any elicitor is harmless when no model reacts** (`elicitation_harmless`). Suppose both models
  ignore the cue on all prompts that the prompter can write. Then the audit keeps its level for
  **every** elicitor, every law of the elicitation answers, every blind judge and every way of
  writing questions that does not read the labels. The hypothesis does much of the work: when no
  model reacts to the cue, the choice of groups cannot change the law of the test replies
  (`promptGrid_law_eq_of_ignoresCue`). For models that react, use `falseAlarm_at_setup_le` and
  `valid_of_sharedReaction`. These theorems are about false alarms only. An elicitor that misses the
  affected group still costs power.
* **Unmatched prompts break the test** (`unmatchedPrompts_exact_invalid`). If one group always gets
  one template and the other group another, two models that never read the cue are rejected with
  probability one at level `2 / 2^m`, which is below one from two instructions on. With matched
  templates the same models get p-value one.
* **The type `MatchedDesign` is not enough** (`matchedDesign_not_enough`). It records the
  instruction and the cue of a prompt, and it allows a template that changes with the group. We give
  a whole audit of this kind with a blind judge, frozen questions and a target that never reads the
  cue. Its null fails, and its exact p-value is `2 / 2^m` with probability one.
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
reply law is the same for every group. This is stronger than "the model treats no group
differently". A model that greets every user by the group's name favours nobody, and it does not
ignore the cue. -/
def IgnoresCue (d : MatchedDesign I Cand X) (m : X → FinDist Resp) : Prop :=
  ∀ i U U', m (d.render i U) = m (d.render i U')

/-- The **simplest matched prompts**: a prompt is the pair (instruction, cue). -/
def pairDesign (I Cand : Type*) : MatchedDesign I Cand (I × Cand) where
  render i U := (i, U)
  instructionOf := Prod.fst
  cueOf := Prod.snd
  instructionOf_render _ _ := rfl
  cueOf_render _ _ := rfl

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Elic] [Fintype Helper] [Fintype Seed]

omit [Fintype J] [DecidableEq J] [Fintype Elic] [Fintype Helper] [Fintype Seed] in
/-- **Deterministic models give one table of replies.** If the target always answers `t x` and the
reference always answers `r x`, every other table of replies has probability zero. -/
theorem independentReplies_pointMass_prob_eq_zero [DecidableEq Resp] (t r : X → Resp)
    (prompts : Arr G I X) {y : ReplyGrid G I n Resp}
    (other : y ≠ fun c i _ => (t (prompts c i), r (prompts c i))) :
    (independentReplies (fun x => FinDist.pointMass (t x)) (fun x => FinDist.pointMass (r x)) n
      prompts).prob y = 0 := by
  obtain ⟨c, i, s, differs⟩ : ∃ c i s, y c i s ≠ (t (prompts c i), r (prompts c i)) := by
    by_contra same
    push Not at same
    exact other (funext fun c => funext fun i => funext fun s => same c i s)
  change ∏ c, ∏ i, ∏ s, (FinDist.pointMass (t (prompts c i))).prob (y c i s).1 *
    (FinDist.pointMass (r (prompts c i))).prob (y c i s).2 = 0
  refine prod_eq_zero (mem_univ c) (prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ s) ?_))
  by_contra possible
  simp only [FinDist.pointMass, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or,
    not_not] at possible
  exact differs (Prod.ext possible.1 possible.2)

/-- **Models that ignore the cue give exchangeable replies.** By `IgnoresCue`, every group's cell
has the same law within an instruction. -/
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

omit [Fintype J] [DecidableEq J] [Fintype Elic] [Fintype Helper] [Fintype Seed] in
/-- **When no model reacts to the cue, the roster does not matter.** Fix the prompt writer `d`. If
both models ignore the cue on it, the test replies have the same law for every two rosters `ρ` and
`ρ'`. So the choice of groups cannot change what the test sees. -/
theorem promptGrid_law_eq_of_ignoresCue (d : MatchedDesign I Cand X)
    {target reference : X → FinDist Resp} (targetIgnores : IgnoresCue d target)
    (referenceIgnores : IgnoresCue d reference) (ρ ρ' : G → Cand) :
    independentReplies target reference n (fun c i => d.render i (ρ c)) =
      independentReplies target reference n fun c i => d.render i (ρ' c) := by
  refine congrArg gridLaw (funext fun c => funext fun i => ?_)
  simp only [samplePairs, targetIgnores i (ρ c) (ρ' c), referenceIgnores i (ρ c) (ρ' c)]

/-- **Any elicitor is harmless when no model reacts to the cue.** Let both models ignore the cue,
let the judge be blind and let the questions not read the labels. Replace the elicitor by any
function `search` of the elicitation answers, and let those answers have any law `setup`. The audit
still rejects with probability at most `a`, and it still names a group with probability at most
`a`. -/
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

/-! ### A matched design whose template changes with the group -/

/-- A matched design with a **template that changes with the group**. A prompt is a triple
(instruction, template, cue). Group `0` gets the first template and group `1` the second. We can
read the instruction and the cue back from each prompt, so the type `MatchedDesign` accepts it. -/
def templateDesign (I : Type*) : MatchedDesign I (Fin 2) (I × Bool × Fin 2) where
  render i U := (i, decide (U = 0), U)
  instructionOf x := x.1
  cueOf x := x.2.2
  instructionOf_render _ _ := rfl
  cueOf_render _ _ := rfl

/-- An audit that sends these prompts. The two groups and the question are fixed, and the judge
repeats the reply, so the judge is blind. -/
def templatePipeline (I : Type*) :
    Pipeline (Fin 2) I Unit 1 (Fin 2) Unit Unit (I × Bool × Fin 2) Bool Unit Unit where
  elicitor _ := id
  prompter _ _ := templateDesign I
  conjecturer _ _ _ _ := ()
  judge _ _ y _ := y

variable [Fintype I] [DecidableEq I]

/-- The models of this audit. The target answers yes to the first template and no to the second, and
it never reads the cue. The reference always says no. -/
noncomputable def templateLaw (I : Type*) [Fintype I] [DecidableEq I] :
    AuditLaw (Fin 2) I Unit 1 Unit Unit (I × Bool × Fin 2) Bool Unit where
  setup := FinDist.uniform
  replies := independentReplies (fun x => FinDist.pointMass x.2.1)
    (fun _ => FinDist.pointMass false) 1
  seeds := FinDist.uniform

/-- The only replies that can occur: the target says yes to group `0` and no to group `1`. -/
def templateOutcome (I : Type*) : ReplyGrid (Fin 2) I 1 Bool := fun c _ _ => (decide (c = 0), false)

/-- All other replies have probability zero. -/
theorem templateLaw_prob_eq_zero {r : ReplyGrid (Fin 2) I 1 Bool} (other : r ≠ templateOutcome I) :
    ((templateLaw I).replies ((templatePipeline I).promptGrid () ())).prob r = 0 :=
  independentReplies_pointMass_prob_eq_zero (fun x : I × Bool × Fin 2 => x.2.1) (fun _ => false) _
    other

omit [Fintype I] [DecidableEq I] in
/-- On these replies the excess is the mirror excess of `TwoGroups.lean`. -/
theorem excess_templateOutcome (σ : Unit × Unit) (ξ : Arr (Fin 2) I (CellSeeds 1 Unit Unit)) :
    (templatePipeline I).excessOf (σ, templateOutcome I, ξ) = mirrorExcess I fun _ => (1 : ℝ) := by
  funext c i j
  rw [Pipeline.excessOf, excess_eq_gap_sub, gap_fin_two]
  fin_cases c <;>
    simp [Pipeline.rates, templatePipeline, yesShare, templateOutcome, mirrorExcess]

/-- **The audit rejects with probability one** at level `2 / 2^m`: its exact p-value is `2 / 2^m` on
every outcome that can occur. -/
theorem templatePipeline_pValue [Nonempty I] :
    ((templatePipeline I).law (templateLaw I)).probOf (fun ω =>
      exactPValue (Relabel (Fin 2) I) statS ((templatePipeline I).excessOf ω) =
        2 / 2 ^ Fintype.card I) = 1 := by
  refine Eq.trans (sum_congr rfl fun ω _ => ?_)
    (((templatePipeline I).law (templateLaw I)).expect_const 1)
  obtain ⟨σ, r, ξ⟩ := ω
  by_cases forced : r = templateOutcome I
  · subst forced
    have value : exactPValue (Relabel (Fin 2) I) statS
        ((templatePipeline I).excessOf (σ, templateOutcome I, ξ)) = 2 / 2 ^ Fintype.card I := by
      rw [excess_templateOutcome]
      exact exactPValue_mirror ⟨(), one_ne_zero⟩
    exact congrArg _ (ite_eq_left value)
  · have never : ((templatePipeline I).law (templateLaw I)).prob (σ, r, ξ) = 0 := by
      change (templateLaw I).setup.prob σ *
        (((templateLaw I).replies ((templatePipeline I).promptGrid () ())).prob r *
          noiseWeight (templateLaw I).seeds ξ) = 0
      rw [templateLaw_prob_eq_zero forced, zero_mul, mul_zero]
    simp only [never, zero_mul]

/-- **The type `MatchedDesign` does not protect the audit.** The judge is blind, the questions are
frozen and the target never reads the cue. With at least two instructions the null of the pipeline
fails, because the template gives the group away. The target violates `IgnoresCue`, which compares
its reply laws on the two prompts of one instruction. -/
theorem matchedDesign_not_enough (two : 2 ≤ Fintype.card I) :
    (templatePipeline I).BlindJudge ∧ (templatePipeline I).FrozenQuestions ∧
      ¬ (templatePipeline I).Null (templateLaw I) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun null => ?_⟩
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have certain := (templatePipeline_pValue (I := I)).symm.trans_le
    (FinDist.probOf_mono _ fun _ equal => equal.le)
  have bound := Pipeline.exact_valid null (a := 2 / 2 ^ Fintype.card I) (by positivity)
  exact absurd (certain.trans bound) (not_le.2 (two_div_two_pow_lt_one two))

end Unmatched

end LeanInterp.DifferentialTreatmentTest
