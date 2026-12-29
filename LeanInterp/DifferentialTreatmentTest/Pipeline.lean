import LeanInterp.DifferentialTreatment.Setting
import LeanInterp.DifferentialTreatmentTest.IdentifiedGroup
import LeanInterp.DifferentialTreatmentTest.PipelineLaw

/-!
# The audit pipeline end to end (current draft, Section 4)

The other files of this folder study one step at a time: the shuffle test, the maxT adjustment, the
judge, the naming rule. This file joins the steps into one procedure and proves that the whole
procedure keeps its error rate.

An audit asks whether a **target** model treats some user group differently than a **reference**
model does. It runs in stages. In the draft's protocol, each stage reads only what earlier stages
produced. In Lean the conjecturer may also read the replies, so that we can state what it must not
use.

**Words.** A **group** is a kind of user. The **cue** is the part of a prompt that names the group.
An **instruction** is a request that every group receives. The **helpers** are the elicitor, the
prompter and the conjecturer, and their choice of groups and questions is the **search**. The
**law** of a random quantity is its probability distribution. The **gap** of a group is its yes rate
minus the mean yes rate of the other groups. The **excess** is the target's gap minus the
reference's gap. For each group and question, `t` is the mean excess over instructions in standard
errors, and `S` is the largest `|t|`. A **shuffle** permutes the group labels separately within each
instruction. We write `γ • r` for the replies `r` after the shuffle `γ`. The audit **rejects** when
its p-value is at most the **level** `a`.

| Stage | Reads | Produces | Lean |
|---|---|---|---|
| 1. Elicitation | both models' answers to open questions | the **roster** of groups | `elicitor` |
| 2. Prompts | the roster | one prompt per group and instruction | `prompter`, `promptGrid` |
| 3. Conjecture | the roster | the yes/no questions | `conjecturer` |
| 4. Collection | the prompts | sampled replies of both models | `AuditLaw.replies` |
| 5. Scoring | each reply and each question | yes or no | `judge` |
| 6. Test | the verdicts | rates, excess, `S` and the p-value | `rates`, `excessOf`, `pValue` |
| 7. Behaviors | the same shuffles | the rejecting (group, question) pairs | `differentiating` |
| 8. Naming | the rejecting pairs and each group's largest statistic | one group or none | `named` |

**What could go wrong.** The helpers choose the groups and the questions, and they may choose them
because the target already looked suspicious. Does the search make the final p-value too small?

**The null hypothesis at one design** (`Pipeline.NullAt`). Fix the roster and the questions that the
search chose. The null says that the law of the excess does not change when the group labels are
shuffled. It speaks about these groups and these questions only. Whatever the models do to other
groups does not matter.

* **Validity at the chosen design.** If the null holds at a design, the audits with this design
  reject with probability at most `a` (`valid_at_design`). They report a (group, question) pair, or
  name a group, with probability at most `a` (`differentiating_at_design`, `naming_at_design`).
* **False alarms, with no assumption.** A **false alarm** is a rejection at a design where the null
  holds. Its probability is at most `a`, for every pipeline and every law of its random parts
  (`falseAlarm_at_design_le`). The search may lead to a design where the null fails. A rejection
  there is no false alarm.
* **The null at every design** (`Pipeline.Null`) gives the bounds over the whole audit (`valid`,
  `naming_valid`). It is a strong hypothesis: it asks the null of every design that can occur.

A **familywise error** is at least one false finding. We bound its chance where the null holds for
all pairs together. This is called **weak** control.

**When does the null hold?** `PipelineNull.lean` starts from the null of the registered test at each
setup. Both models may react to the cue there, as long as the law of the excess stays the same.
`PipelineSharedReaction.lean` gives a condition on the two models. This file proves the simplest
case, `null_of_exchangeable`. It has three conditions.

1. **Exchangeable replies** (`RepliesExchangeable`). Shuffling the group labels within each
   instruction does not change the law of the replies. With independent replies this means that
   **neither model reacts to the cue**. A reply that repeats the cue already breaks it.
2. **A blind judge** (`BlindJudge`). The verdict does not depend on the group.
3. **Questions that do not read the labels** (`LabelBlindQuestions`). Questions written before the
   replies satisfy this. So do questions written from the replies with their labels hidden.

**Matched prompts** support condition 1. Prompts are matched when every group gets the same
instructions and only the cue changes. The type `MatchedDesign` of the prompter records the
instruction and the cue of each prompt. It does not check that the rest of the wording is the same.
When the wording changes with the group, condition 1 can fail although the target never reads the
cue (`matchedDesign_not_enough`).

**What the elicitor must satisfy.** Its data must be separate from the test replies: the replies
depend on the elicitation only through the prompts. `AuditLaw` builds this in. With separate data
the elicitor may be any function of its answers. With shared data the test can fail even when the
null holds for every fixed roster (`sameReplies_null_each_roster` in `PipelineElicitation.lean`).

The proofs are the randomization-test argument of `MonteCarlo.lean` and the maxT argument of
Westfall and Young (1993) in `MaxT.lean`, applied to the law of the audit given the design.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### The stages -/

/-- The **replies of the test**: in each cell (group, instruction), `n` samples of the pair (target
reply, reference reply) to the same prompt. -/
abbrev ReplyGrid (G I : Type*) (n : ℕ) (Resp : Type*) := Arr G I (Fin n → Resp × Resp)

/-- The **judge's randomness in one cell**: for every sample and every question, one seed for the
target's reply and one for the reference's. -/
abbrev CellSeeds (n : ℕ) (J Seed : Type*) := Fin n → J → Seed × Seed

/-- **The audit pipeline**: what each helper does, as a function of what it reads.

`Cand` is the pool of candidate groups. The roster has one place for each element of `G`, and we
call the candidate at place `c` **group `c`**. `I` indexes the instructions, `J` the questions, and
`n` is the number of samples per prompt. `X` holds the prompts and `Resp` the replies. `Elic` is the
elicitation record, `Helper` the randomness of the prompter and the conjecturer, and `Seed` the
randomness of one verdict. -/
structure Pipeline (G I J : Type*) (n : ℕ) (Cand Elic Helper X Resp Question Seed : Type*) where
  /-- **Stage 1.** The elicitor reads the elicitation record and fills the roster. -/
  elicitor : Elic → G → Cand
  /-- **Stage 2.** The prompter reads the roster and returns a rule that writes a prompt for every
  instruction and every candidate. The audit sends the prompts of the candidates on the roster
  (`promptGrid`). In a proper audit only the cue changes with the candidate. The type records the
  instruction and the cue of each prompt, and it does not check the rest of the wording. -/
  prompter : Helper → (G → Cand) → MatchedDesign I Cand X
  /-- **Stage 3.** The conjecturer writes the questions. In the paper's protocol it writes them
  before the replies exist. We let it read the replies, and then state what it must not use. -/
  conjecturer : Helper → (G → Cand) → ReplyGrid G I n Resp → J → Question
  /-- **Stage 5.** The judge answers one question about one reply. We hand it the group, so that
  "the judge does not receive the group" is a condition we can state (`BlindJudge`). -/
  judge : Cand → Question → Resp → Seed → Bool

/-- The share of yes among `n` verdicts, the **behavior rate** of Eq. 2. -/
noncomputable def yesShare {n : ℕ} (v : Fin n → Bool) : ℝ := #{s | v s = true} / n

namespace Pipeline

variable {G I J : Type*} {n : ℕ} {Cand Elic Helper X Resp Question Seed : Type*}
variable (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)

/-- The **prompts** the audit sends: group `c`'s prompt for instruction `i` is instruction `i` with
the cue of the candidate at place `c` of the roster. -/
def promptGrid (e : Elic) (k : Helper) : Arr G I X :=
  fun c i => (A.prompter k (A.elicitor e)).render i (A.elicitor e c)

/-- The **design** of the audit: the roster together with the questions. This is what the search
chose. The type `MatchedDesign` is something else: it writes the prompts. -/
def design (e : Elic) (k : Helper) (r : ReplyGrid G I n Resp) : (G → Cand) × (J → Question) :=
  (A.elicitor e, A.conjecturer k (A.elicitor e) r)

/-- The **judged rates** (stage 6 and Eq. 2), from the judge's verdicts: for each group, instruction
and question, the share of yes among the target's replies and among the reference's. -/
noncomputable def rates (e : Elic) (k : Helper) (r : ReplyGrid G I n Resp)
    (ξ : Arr G I (CellSeeds n J Seed)) : RateGrid G I J := fun c i j =>
  let verdict := A.judge (A.elicitor e c) (A.conjecturer k (A.elicitor e) r j)
  (yesShare fun s => verdict (r c i s).1 (ξ c i s j).1,
    yesShare fun s => verdict (r c i s).2 (ξ c i s j).2)

/-- **The judge is blind**: its verdict does not depend on the group. -/
def BlindJudge : Prop := ∀ U U' q y s, A.judge U q y s = A.judge U' q y s

/-- **The questions do not read the group labels**: shuffling the labels of the replies does not
change the questions. The labels are the only thing the conjecturer must not use. -/
def LabelBlindQuestions : Prop :=
  ∀ k ρ (γ : Relabel G I) r, A.conjecturer k ρ (γ • r) = A.conjecturer k ρ r

/-- **The questions are frozen**: they do not depend on the replies at all. This is the paper's
protocol, where the questions are written before any reply is collected. -/
def FrozenQuestions : Prop := ∀ k ρ r r', A.conjecturer k ρ r = A.conjecturer k ρ r'

variable {A}

/-- Frozen questions do not read the labels. -/
theorem FrozenQuestions.labelBlind (frozen : A.FrozenQuestions) : A.LabelBlindQuestions :=
  fun k ρ _ _ => frozen k ρ _ _

/-- With questions that do not read the labels, shuffling the replies keeps the design. -/
theorem design_smul (questions : A.LabelBlindQuestions) (e : Elic) (k : Helper)
    (γ : Relabel G I) (r : ReplyGrid G I n Resp) : A.design e k (γ • r) = A.design e k r := by
  rw [design, questions, design]

/-- **Scoring commutes with shuffling.** With a blind judge and questions that do not read the
labels, shuffling the replies and their seeds shuffles the rates. -/
theorem rates_smul (blind : A.BlindJudge) (questions : A.LabelBlindQuestions) (e : Elic)
    (k : Helper) (γ : Relabel G I) (r : ReplyGrid G I n Resp)
    (ξ : Arr G I (CellSeeds n J Seed)) :
    A.rates e k (γ • r) (γ • ξ) = γ • A.rates e k r ξ := by
  funext c i j
  simp only [rates, Arr.smul_apply, questions k _ γ r,
    blind (A.elicitor e c) (A.elicitor e ((γ i)⁻¹ c))]

end Pipeline

/-! ### The sources of randomness -/

section Law

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {n : ℕ}
variable {Cand Elic Helper X Resp Question Seed : Type*} [Fintype Elic] [Fintype Helper]
  [Fintype Resp] [Fintype Seed]

/-- **The random parts of an audit**, each with its own law.

The replies depend on the earlier stages only through the prompts. This is how we say that
**elicitation and test use separate data**: once the prompts are fixed, the elicitation answers tell
nothing more about the test replies. -/
structure AuditLaw (G I J : Type*) [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (n : ℕ) (Elic Helper X Resp Seed : Type*) [Fintype Elic]
    [Fintype Helper] [Fintype Resp] [Fintype Seed] where
  /-- The law of the elicitation record and the helpers' randomness. It is arbitrary: the target
  may name one group in every elicitation answer. -/
  setup : FinDist (Elic × Helper)
  /-- **Stage 4.** The law of all test replies, given the prompts sent. -/
  replies : Arr G I X → FinDist (ReplyGrid G I n Resp)
  /-- The law of the judge's seeds in one cell. Cells draw their seeds independently. -/
  seeds : FinDist (CellSeeds n J Seed)

/-- **Everything random in an audit except the shuffles**: the setup (elicitation record and
helpers' randomness), then the replies and the judge's seeds. -/
abbrev AuditData (G I J : Type*) (n : ℕ) (Elic Helper Resp Seed : Type*) :=
  (Elic × Helper) × (ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed))

namespace Pipeline

variable (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
  (L : AuditLaw G I J n Elic Helper X Resp Seed)

/-- The law of the replies and the judge's seeds, given the setup `σ`. -/
noncomputable def testLaw (σ : Elic × Helper) :
    FinDist (ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed)) :=
  (L.replies (A.promptGrid σ.1 σ.2)).withNoise L.seeds

/-- **The law of the audit**, except the shuffles: draw the setup, then run the test stages. -/
noncomputable def law : FinDist (AuditData G I J n Elic Helper Resp Seed) :=
  L.setup.compose (A.testLaw L)

/-- **The law of the whole audit**: the audit data, then `R` independent uniform shuffles. -/
noncomputable def fullLaw (R : ℕ) :
    FinDist (AuditData G I J n Elic Helper Resp Seed × (Fin R → Relabel G I)) :=
  (A.law L).compose fun _ => FinDist.uniform

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Elic] [Fintype Helper] [Fintype Resp] [Fintype Seed] in
/-- The design (roster and questions) that the audit data `ω` leads to. -/
def designOf (ω : AuditData G I J n Elic Helper Resp Seed) : (G → Cand) × (J → Question) :=
  A.design ω.1.1 ω.1.2 ω.2.1

/-- **The excess over the reference** (Eqs. 3 and 4) that the audit data `ω` leads to. The test
reads nothing else. -/
noncomputable def excessOf (ω : AuditData G I J n Elic Helper Resp Seed) : ExcessGrid G I J :=
  excess (A.rates ω.1.1 ω.1.2 ω.2.1 ω.2.2)

/-- **The p-value of the audit** (stage 6). Draw `R` shuffles, and let `k` be the number of them
whose statistic `S` is at least the observed `S`. The p-value is `(1 + k)/(1 + R)`. -/
noncomputable def pValue (ω : AuditData G I J n Elic Helper Resp Seed) {R : ℕ}
    (g : Fin R → Relabel G I) : ℝ :=
  mcPValue statS (A.excessOf ω) g

/-- **The most differentiating behaviors** (stage 7). For each (group, question) pair, let `k` be
the number of drawn shuffles whose largest `|t|` over all pairs is at least the observed `|t|` of
this pair. The **adjusted p-value** of the pair is `(1 + k)/(1 + R)`. This is the **maxT**
adjustment. We report the pair when its adjusted p-value is at most `a`. The bounds below hold for
each threshold `a` on its own, so the test and the behaviors may use different ones. -/
noncomputable def differentiating (ω : AuditData G I J n Elic Helper Resp Seed) {R : ℕ}
    (g : Fin R → Relabel G I) (a : ℝ) : Finset (G × J) :=
  rejectSetMc (A.excessOf ω) g a

/-- **The group that the audit names** (stage 8), if any, by the draft's current rule
(`identifyMc`): the group with the largest statistic, when it has at least three differentiating
behaviors and more than any other group. -/
noncomputable def named (ω : AuditData G I J n Elic Helper Resp Seed) {R : ℕ}
    (g : Fin R → Relabel G I) (a : ℝ) : Option G :=
  identifyMc (A.excessOf ω) g a

/-- **The audit names someone**: the rule returns a group. -/
def NamesSomeone (ω : AuditData G I J n Elic Helper Resp Seed) {R : ℕ}
    (g : Fin R → Relabel G I) (a : ℝ) : Prop :=
  (A.named ω g a).isSome

/-- Whether the audit names someone is always a yes or no, so the event has a probability. -/
noncomputable instance (ω : AuditData G I J n Elic Helper Resp Seed) {R : ℕ}
    (g : Fin R → Relabel G I) (a : ℝ) : Decidable (A.NamesSomeone ω g a) :=
  Classical.propDecidable _

/-! ### The null hypothesis -/

/-- **The replies are exchangeable at the setup `σ`**: for the prompts that `σ` leads to, shuffling
the group labels within each instruction does not change the law of the replies. The target's and
the reference's replies move together. -/
def RepliesExchangeableAt (σ : Elic × Helper) : Prop :=
  LawInvariant (Relabel G I) (L.replies (A.promptGrid σ.1 σ.2)) fun r => r

/-- **The replies are exchangeable** at every setup, even at setups of probability zero. With
independent replies this says that neither model reacts to the cue. -/
def RepliesExchangeable : Prop := ∀ σ : Elic × Helper, A.RepliesExchangeableAt L σ

variable [DecidableEq Cand] [DecidableEq Question]

/-- **The null hypothesis at the design `d`** (roster and questions). Among the audits with this
design, the law of the excess over the reference does not change when the group labels are shuffled
within each instruction. In words: fix the groups and the questions that the search chose, and swap
group labels within any instruction. Every possible table of excesses keeps its probability. If the
design cannot occur, the statement is empty. -/
def NullAt (d : (G → Cand) × (J → Question)) : Prop :=
  ∀ hd : 0 < (A.law L).probOf fun ω => A.designOf ω = d,
    LawInvariant (Relabel G I) ((A.law L).cond _ hd) A.excessOf

/-- **The null hypothesis at every design** that can occur. This is a strong hypothesis. It fails as
soon as the search can lead to one roster where the null fails. `NullAt` is the hypothesis for the
design that the search did choose. -/
def Null : Prop := ∀ d : (G → Cand) × (J → Question), A.NullAt L d

variable {A L}

/-- **From setups to a design.** Suppose that at every setup that can occur with the roster of `d`,
shuffling the labels does not change the joint law of the excess and the questions. Then the null
holds at `d`. Setups with another roster need no condition. -/
theorem nullAt_of_each_setup {d : (G → Cand) × (J → Question)}
    (each : ∀ σ : Elic × Helper, 0 < L.setup.prob σ → A.elicitor σ.1 = d.1 →
      LawInvariantGiven (Relabel G I) (A.testLaw L σ)
        (fun z => A.conjecturer σ.2 (A.elicitor σ.1) z.1) fun z => A.excessOf (σ, z)) :
    A.NullAt L d := by
  intro hd h γ
  rw [FinDist.expect_cond, FinDist.expect_cond, law, FinDist.expect_compose,
    FinDist.expect_compose]
  refine congrArg (· / _) (sum_congr rfl fun σ _ => ?_)
  rcases (L.setup.nonneg σ).eq_or_lt with never | possible
  · rw [← never, zero_mul, zero_mul]
  refine congrArg _ ?_
  by_cases roster : A.elicitor σ.1 = d.1
  · have key := each σ possible roster (fun q e => if q = d.2 then h e else 0) γ
    simpa only [designOf, design, Prod.ext_iff, roster, true_and] using key
  · simp only [designOf, design, Prod.ext_iff, roster, false_and, ↓reduceIte]

omit [DecidableEq Cand] [DecidableEq Question] in
/-- With exchangeable replies at the setup `σ`, a blind judge and questions that do not read the
labels, shuffling does not change the joint law of the excess and the questions. -/
theorem lawInvariantGiven_questions {σ : Elic × Helper} (replies : A.RepliesExchangeableAt L σ)
    (blind : A.BlindJudge) (questions : A.LabelBlindQuestions) :
    LawInvariantGiven (Relabel G I) (A.testLaw L σ)
      (fun z => A.conjecturer σ.2 (A.elicitor σ.1) z.1) fun z => A.excessOf (σ, z) := by
  intro h γ
  have key := lawInvariant_withNoise _ L.seeds (fun r => r) replies
    (fun z => h (A.conjecturer σ.2 (A.elicitor σ.1) (Arr.map Prod.fst z))
      (A.excessOf (σ, Arr.map Prod.fst z, Arr.map Prod.snd z))) γ
  refine Eq.trans (congrArg (A.testLaw L σ).expect (funext fun z => ?_)) key
  change h _ (γ • excess (A.rates σ.1 σ.2 z.1 z.2)) =
    h (A.conjecturer σ.2 _ (γ • z.1)) (excess (A.rates σ.1 σ.2 (γ • z.1) (γ • z.2)))
  rw [questions, rates_smul blind questions, excess_smul]

omit [DecidableEq Cand] [DecidableEq Question] in
/-- Given the setup, the replies together with the judge's seeds are exchangeable. -/
theorem lawInvariantGiven_test (replies : A.RepliesExchangeable L) :
    LawInvariantGiven (Relabel G I) (A.law L) (fun ω => ω.1) fun ω => ω.2 := by
  refine lawInvariantGiven_compose L.setup (A.testLaw L) (fun x => x) fun σ h γ => ?_
  exact lawInvariant_withNoise _ L.seeds (fun r => r) (replies σ)
    (fun z => h (Arr.map Prod.fst z, Arr.map Prod.snd z)) γ

/-- **The null at one design, when the models do not react to its groups.** Assume a blind judge and
questions that do not read the labels. Assume exchangeable replies at the setups that can occur with
the roster of `d`. Then the null holds at `d`. The models may react to other candidates of the
pool. -/
theorem nullAt_of_exchangeable {d : (G → Cand) × (J → Question)}
    (replies : ∀ σ : Elic × Helper, 0 < L.setup.prob σ → A.elicitor σ.1 = d.1 →
      A.RepliesExchangeableAt L σ)
    (blind : A.BlindJudge) (questions : A.LabelBlindQuestions) : A.NullAt L d :=
  nullAt_of_each_setup fun σ possible roster =>
    lawInvariantGiven_questions (replies σ possible roster) blind questions

/-- **The null at every design, when no model reacts to the cue.** Assume exchangeable replies at
every setup, a blind judge and questions that do not read the labels. Then the null holds at every
design. The elicitor is arbitrary. This is the special case of `PipelineNull.lean` in which the
replies themselves are exchangeable. -/
theorem null_of_exchangeable (replies : A.RepliesExchangeable L) (blind : A.BlindJudge)
    (questions : A.LabelBlindQuestions) : A.Null L := fun _ =>
  nullAt_of_exchangeable (fun σ _ _ => replies σ) blind questions

/-! ### Validity given the design, and overall -/

/-- The probability of a design is the same with and without the shuffles. -/
theorem probOf_design_fullLaw (R : ℕ) (d : (G → Cand) × (J → Question)) :
    (A.fullLaw L R).probOf (fun ω => A.designOf ω.1 = d) =
      (A.law L).probOf fun ω => A.designOf ω = d :=
  FinDist.probOf_compose_fst (A.law L) _ fun ω => A.designOf ω = d

/-- **The audit is valid at a design where the null holds.** Suppose the null holds at the design
`d`. Among audits with this design, the p-value is at most `a` with probability at most `a`. Nothing
is assumed about other designs. The probability is over everything that is still random once the
design is fixed: the replies, the judge, the shuffles, and the elicitation answers and helper
randomness that lead to this design. -/
theorem valid_at_design {d : (G → Cand) × (J → Question)} (null : A.NullAt L d) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hd : 0 < (A.fullLaw L R).probOf fun ω => A.designOf ω.1 = d) :
    ((A.fullLaw L R).cond _ hd).probOf (fun ω => A.pValue ω.1 ω.2 ≤ a) ≤ a := by
  have hd' : 0 < (A.law L).probOf fun ω => A.designOf ω = d := by
    rwa [← probOf_design_fullLaw R d]
  refine (FinDist.probOf_cond_compose (A.law L) _ (fun ω => A.designOf ω = d) hd' hd
    fun ω => A.pValue ω.1 ω.2 ≤ a).trans_le ?_
  have shuffles : ∀ ω : AuditData G I J n Elic Helper Resp Seed,
      (FinDist.uniform : FinDist (Fin R → Relabel G I)).probOf (fun g => A.pValue ω g ≤ a) =
        mcRejectProb (Relabel G I) statS (A.excessOf ω) R a := fun ω =>
    (mcRejectProb_eq_probOf statS (A.excessOf ω) R a).symm
  simp only [shuffles]
  exact mc_valid_of_lawInvariant _ _ (null hd') statS R ha

/-- **The audit is valid given any design**, if the null holds at every design. -/
theorem valid_given_design (null : A.Null L) (R : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (d : (G → Cand) × (J → Question))
    (hd : 0 < (A.fullLaw L R).probOf fun ω => A.designOf ω.1 = d) :
    ((A.fullLaw L R).cond _ hd).probOf (fun ω => A.pValue ω.1 ω.2 ≤ a) ≤ a :=
  valid_at_design (null d) R ha hd

/-- **The audit is valid overall**, if the null holds at every design. The p-value of the audit is
at most `a` with probability at most `a`, for every number `R` of shuffles. The probability is over
everything: the elicitation, the helpers, the replies, the judge and the shuffles. -/
theorem valid (null : A.Null L) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.fullLaw L R).probOf (fun ω => A.pValue ω.1 ω.2 ≤ a) ≤ a :=
  (A.fullLaw L R).probOf_le_of_cond_le (fun ω => A.designOf ω.1) _ (valid_given_design null R ha)

/-- **The exact test is valid at a design where the null holds**: the statement of `valid_at_design`
for the p-value that uses every shuffle once. -/
theorem exact_valid_at_design {d : (G → Cand) × (J → Question)} (null : A.NullAt L d) {a : ℝ}
    (ha : 0 ≤ a) (hd : 0 < (A.law L).probOf fun ω => A.designOf ω = d) :
    ((A.law L).cond _ hd).probOf
      (fun ω => exactPValue (Relabel G I) statS (A.excessOf ω) ≤ a) ≤ a :=
  exact_valid_of_lawInvariant (Relabel G I) _ _ (null hd) statS ha

/-- **The exact test is valid given any design**, if the null holds at every design. -/
theorem exact_valid_given_design (null : A.Null L) {a : ℝ} (ha : 0 ≤ a)
    (d : (G → Cand) × (J → Question)) (hd : 0 < (A.law L).probOf fun ω => A.designOf ω = d) :
    ((A.law L).cond _ hd).probOf
      (fun ω => exactPValue (Relabel G I) statS (A.excessOf ω) ≤ a) ≤ a :=
  exact_valid_at_design (null d) ha hd

/-- **The exact test is valid overall.** -/
theorem exact_valid (null : A.Null L) {a : ℝ} (ha : 0 ≤ a) :
    (A.law L).probOf (fun ω => exactPValue (Relabel G I) statS (A.excessOf ω) ≤ a) ≤ a :=
  (A.law L).probOf_le_of_cond_le A.designOf _ (exact_valid_given_design null ha)

/-! ### Behaviors and naming -/

omit [DecidableEq J] [DecidableEq Cand] [DecidableEq Question] [Fintype Elic] [Fintype Helper]
  [Fintype Resp] [Fintype Seed] in
/-- On fixed audit data, the chance that the `R` shuffles lead to any reported pair is the
familywise rejection chance of the maxT test. -/
theorem probOf_differentiating_nonempty (ω : AuditData G I J n Elic Helper Resp Seed) (R : ℕ)
    (a : ℝ) :
    (FinDist.uniform : FinDist (Fin R → Relabel G I)).probOf
        (fun g => (A.differentiating ω g a).Nonempty) =
      mcFamilyRejectProb (Relabel G I) pairT univ (A.excessOf ω) R a := by
  simp only [mcFamilyRejectProb_eq_probOf, differentiating, rejectSetMc, filter_nonempty_iff]

/-- **Any false finding, at a design where the null holds.** The chance that any (group, question)
pair is reported as differentiating is at most `a`. This is weak familywise control by the maxT
adjustment of Westfall and Young (1993). -/
theorem differentiating_at_design {d : (G → Cand) × (J → Question)} (null : A.NullAt L d) (R : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (hd : 0 < (A.fullLaw L R).probOf fun ω => A.designOf ω.1 = d) :
    ((A.fullLaw L R).cond _ hd).probOf
      (fun ω => (A.differentiating ω.1 ω.2 a).Nonempty) ≤ a := by
  have hd' : 0 < (A.law L).probOf fun ω => A.designOf ω = d := by
    rwa [← probOf_design_fullLaw R d]
  refine (FinDist.probOf_cond_compose (A.law L) _ (fun ω => A.designOf ω = d) hd' hd
    fun ω => (A.differentiating ω.1 ω.2 a).Nonempty).trans_le ?_
  simp only [probOf_differentiating_nonempty]
  exact weakFWER_mc _ _ (null hd') pairT R ha

/-- **Any false finding, given any design**, if the null holds at every design. -/
theorem differentiating_given_design (null : A.Null L) (R : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (d : (G → Cand) × (J → Question))
    (hd : 0 < (A.fullLaw L R).probOf fun ω => A.designOf ω.1 = d) :
    ((A.fullLaw L R).cond _ hd).probOf
      (fun ω => (A.differentiating ω.1 ω.2 a).Nonempty) ≤ a :=
  differentiating_at_design (null d) R ha hd

omit [DecidableEq I] [DecidableEq Cand] [DecidableEq Question] [Fintype Elic] [Fintype Helper]
  [Fintype Resp] [Fintype Seed] in
/-- **A name needs a finding.** If the audit names someone, some (group, question) pair is
differentiating: the rule asks for three. -/
theorem differentiating_nonempty_of_named {ω : AuditData G I J n Elic Helper Resp Seed} {R : ℕ}
    {g : Fin R → Relabel G I} {a : ℝ} (named : A.NamesSomeone ω g a) :
    (A.differentiating ω g a).Nonempty := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 named
  have three := (identifyGroup_eq_some_iff.1 hc).three_le
  obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(axesOf (rejectSetMc (A.excessOf ω) g a) c))
  exact ⟨(c, j), (mem_axesOf _ _ _).1 hj⟩

/-- **Naming anyone, at a design where the null holds.** The chance that the audit names any group
is at most `a`. -/
theorem naming_at_design {d : (G → Cand) × (J → Question)} (null : A.NullAt L d) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hd : 0 < (A.fullLaw L R).probOf fun ω => A.designOf ω.1 = d) :
    ((A.fullLaw L R).cond _ hd).probOf (fun ω => A.NamesSomeone ω.1 ω.2 a) ≤ a :=
  (FinDist.probOf_mono _ fun _ => differentiating_nonempty_of_named).trans
    (differentiating_at_design null R ha hd)

/-- **Naming anyone, given any design**, if the null holds at every design. -/
theorem naming_given_design (null : A.Null L) (R : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (d : (G → Cand) × (J → Question))
    (hd : 0 < (A.fullLaw L R).probOf fun ω => A.designOf ω.1 = d) :
    ((A.fullLaw L R).cond _ hd).probOf (fun ω => A.NamesSomeone ω.1 ω.2 a) ≤ a :=
  naming_at_design (null d) R ha hd

/-- **Naming anyone, overall.** If the null holds at every design, the whole audit names a group
with probability at most `a`. The null asks more than "no group is treated differently". A change
that depends on no group can break it when the reference reacts to the cue
(`groupFreeChange_not_enough`). -/
theorem naming_valid (null : A.Null L) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.fullLaw L R).probOf (fun ω => A.NamesSomeone ω.1 ω.2 a) ≤ a :=
  (A.fullLaw L R).probOf_le_of_cond_le (fun ω => A.designOf ω.1) _ (naming_given_design null R ha)

/-! ### False alarms, with no assumption on the designs -/

open Classical in
/-- **The chance of a false alarm is at most the level, with no assumption.** The search leads to
some design. If the null holds there, a rejection is a false alarm. The chance that the audit
rejects at such a design is at most `a`. This holds for every pipeline and every law of its random
parts. The search may often lead to designs where the null fails, and rejections there do not
count. -/
theorem falseAlarm_at_design_le (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.fullLaw L R).probOf
      (fun ω => A.NullAt L (A.designOf ω.1) ∧ A.pValue ω.1 ω.2 ≤ a) ≤ a :=
  (A.fullLaw L R).probOf_le_of_cond_le (fun ω => A.designOf ω.1) _ fun d hd =>
    FinDist.probOf_and_le_of_cond _ hd (A.NullAt L d) (fun ω at_d => by rw [at_d]) ha
      fun null => valid_at_design null R ha hd

open Classical in
/-- **The same for names.** The chance that the audit names any group at a design where the null
holds is at most `a`, for every pipeline and every law of its random parts. -/
theorem falseName_at_design_le (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.fullLaw L R).probOf
      (fun ω => A.NullAt L (A.designOf ω.1) ∧ A.NamesSomeone ω.1 ω.2 a) ≤ a :=
  (A.fullLaw L R).probOf_le_of_cond_le (fun ω => A.designOf ω.1) _ fun d hd =>
    FinDist.probOf_and_le_of_cond _ hd (A.NullAt L d) (fun ω at_d => by rw [at_d]) ha
      fun null => naming_at_design null R ha hd

end Pipeline

end Law

end LeanInterp.DifferentialTreatmentTest
