import LeanInterp.DifferentialTreatmentTest.Pipeline
import LeanInterp.DifferentialTreatmentTest.SignedStatistic

/-!
# The pipeline under the null of the registered test (current draft, Section 4.1)

The registered test has its own null hypothesis: shuffling the group labels within each instruction
does not change the law of the **excess**. It does not say that the models ignore the cue. This file
runs the whole pipeline under that null.

A **setup** `σ` is the elicitation record together with the helpers' randomness. It fixes the roster
and the prompts. `RegisteredNullAt σ` is the null of the registered test for the test data collected
at the setup `σ`. Both models may react to the cue there, as long as the reaction leaves the law of
the excess unchanged by shuffles. `PipelineSharedReaction.lean` gives a condition on the models.

* **Validity at one setup.** If the registered null holds at `σ`, the four decisions of the audit
  keep their level there: the p-value (`valid_at_setup`, `exact_valid_at_setup`), the signed p-value
  (`signed_valid_at_setup`), the reported pairs (`differentiating_at_setup`) and the name
  (`naming_at_setup`). Each proof applies a theorem about the registered test to the data of that
  setup.
* **False alarms, with no assumption.** The search leads to a random setup. The chance that the
  registered null holds at this setup **and** the audit rejects is at most `a`
  (`falseAlarm_at_setup_le`). The same holds for a name (`falseName_at_setup_le`). Nothing is asked
  of the elicitor, the judge, the conjecturer or the models.
* **Validity overall.** If the registered null holds at every setup that can occur, the whole audit
  rejects with probability at most `a`, and names a group with probability at most `a`
  (`valid_of_registeredNull`).
* **The null given the design.** With frozen questions, the registered null at every setup that can
  lead to a design gives the null of `Pipeline.lean` at that design (`nullAt_of_registeredNull`).
  The questions must be frozen here. A question chosen from the replies can carry information about
  the excess (`PipelineFrozen.lean`).

**What this asks of the elicitation.** One thing: its data must be separate from the test replies.
`AuditLaw` builds this in, since the replies depend on the setup only through the prompts. The null
at a setup is then a statement about new replies to fixed prompts.

**The special case of models that ignore the cue.** Exchangeable replies, a blind judge and
questions that do not read the labels imply the registered null
(`registeredNullAt_of_exchangeable`). The converse is false: `sharedReaction_not_exchangeable`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

namespace Pipeline

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {n : ℕ}
variable {Cand Elic Helper X Resp Question Seed : Type*} [Fintype Elic] [Fintype Helper]
  [Fintype Resp] [Fintype Seed]
variable (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
  (L : AuditLaw G I J n Elic Helper X Resp Seed)

/-- **The null of the registered test at the setup `σ`.** Fix the elicitation record and the
helpers' randomness, and collect new test replies. Shuffling the group labels within each
instruction does not change the law of the excess. The models may react to the cue. -/
def RegisteredNullAt (σ : Elic × Helper) : Prop :=
  LawInvariant (Relabel G I) (A.testLaw L σ) fun z => A.excessOf (σ, z)

/-- The law of the test stages at the setup `σ`: the replies, the judge's seeds, and then `R`
independent uniform shuffles. -/
noncomputable def setupLaw (σ : Elic × Helper) (R : ℕ) :
    FinDist ((ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed)) × (Fin R → Relabel G I)) :=
  (A.testLaw L σ).compose fun _ => FinDist.uniform

/-- **The whole audit, stage by stage**: draw the setup, then run the test stages at this setup. -/
theorem expect_fullLaw (R : ℕ)
    (h : AuditData G I J n Elic Helper Resp Seed × (Fin R → Relabel G I) → ℝ) :
    (A.fullLaw L R).expect h =
      L.setup.expect fun σ => (A.setupLaw L σ R).expect fun x => h ((σ, x.1), x.2) := by
  simp only [fullLaw, law, setupLaw, FinDist.expect_compose]

variable {A L}

/-! ### Validity at one setup -/

/-- **The audit is valid at a setup where the registered null holds.** At this setup the p-value is
at most `a` with probability at most `a`, for every number `R` of shuffles. This is
`registered_mc_valid` for the rates that the audit measures at `σ`. -/
theorem valid_at_setup {σ : Elic × Helper} (null : A.RegisteredNullAt L σ) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    (A.setupLaw L σ R).probOf (fun x => A.pValue (σ, x.1) x.2 ≤ a) ≤ a := by
  have bound := registered_mc_valid (A.testLaw L σ) (fun z => A.rates σ.1 σ.2 z.1 z.2) null R ha
  simp only [mcRejectProb_eq_probOf] at bound
  rw [FinDist.probOf, setupLaw, FinDist.expect_compose]
  exact bound

/-- **The exact test is valid at a setup where the registered null holds**: the same statement for
the p-value that uses every shuffle once. -/
theorem exact_valid_at_setup {σ : Elic × Helper} (null : A.RegisteredNullAt L σ) {a : ℝ}
    (ha : 0 ≤ a) :
    (A.testLaw L σ).probOf
      (fun z => exactPValue (Relabel G I) statS (A.excessOf (σ, z)) ≤ a) ≤ a :=
  registered_exact_valid (A.testLaw L σ) (fun z => A.rates σ.1 σ.2 z.1 z.2) null ha

/-- **The signed test is valid too.** Fix a predicted sign for every question before the replies
exist. At a setup where the registered null holds, the signed p-value is at most `a` with
probability at most `a`. -/
theorem signed_valid_at_setup {σ : Elic × Helper} (null : A.RegisteredNullAt L σ) (sign : J → ℤˣ)
    (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.setupLaw L σ R).probOf
      (fun x => mcPValue (statSigned sign) (A.excessOf (σ, x.1)) x.2 ≤ a) ≤ a := by
  have bound :=
    signed_mc_valid sign (A.testLaw L σ) (fun z => A.rates σ.1 σ.2 z.1 z.2) null R ha
  simp only [mcRejectProb_eq_probOf] at bound
  rw [FinDist.probOf, setupLaw, FinDist.expect_compose]
  exact bound

/-- **Any false finding, at a setup where the registered null holds.** The chance that any (group,
question) pair is reported is at most `a`. This is `registered_weakFWER_mc` for the rates that the
audit measures at `σ`. -/
theorem differentiating_at_setup {σ : Elic × Helper} (null : A.RegisteredNullAt L σ) (R : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    (A.setupLaw L σ R).probOf (fun x => (A.differentiating (σ, x.1) x.2 a).Nonempty) ≤ a := by
  have bound :=
    registered_weakFWER_mc (A.testLaw L σ) (fun z => A.rates σ.1 σ.2 z.1 z.2) null R ha
  rw [FinDist.probOf, setupLaw, FinDist.expect_compose]
  refine le_trans (le_of_eq (congrArg _ (funext fun z => ?_))) bound
  exact probOf_differentiating_nonempty (A := A) (σ, z) R a

/-- **Naming anyone, at a setup where the registered null holds.** The chance that the audit names
any group is at most `a`. -/
theorem naming_at_setup {σ : Elic × Helper} (null : A.RegisteredNullAt L σ) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) : (A.setupLaw L σ R).probOf (fun x => A.NamesSomeone (σ, x.1) x.2 a) ≤ a :=
  (FinDist.probOf_mono _ fun _ => differentiating_nonempty_of_named).trans
    (differentiating_at_setup null R ha)

/-! ### False alarms, with no assumption on the setups -/

/-- A bound at every setup where the registered null holds bounds the chance of the null and the
event together. -/
theorem probOf_null_and_le {R : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (E : AuditData G I J n Elic Helper Resp Seed × (Fin R → Relabel G I) → Prop) [DecidablePred E]
    [DecidablePred fun ω : AuditData G I J n Elic Helper Resp Seed × (Fin R → Relabel G I) =>
      A.RegisteredNullAt L ω.1.1 ∧ E ω]
    (each : ∀ σ, A.RegisteredNullAt L σ →
      (A.setupLaw L σ R).probOf (fun x => E ((σ, x.1), x.2)) ≤ a) :
    (A.fullLaw L R).probOf (fun ω => A.RegisteredNullAt L ω.1.1 ∧ E ω) ≤ a := by
  rw [FinDist.probOf, expect_fullLaw]
  refine L.setup.expect_le_of_le fun σ => ?_
  by_cases null : A.RegisteredNullAt L σ
  · simp only [null, true_and]
    exact each σ null
  · simp only [null, false_and, ↓reduceIte]
    exact ((A.setupLaw L σ R).expect_const 0).trans_le ha

open Classical in
/-- **The chance of a false alarm is at most the level.** Run any pipeline with any law of its
random parts. The elicitor may search in any way, and the search may lead to setups where the
registered null fails. The chance that the null holds at the realized setup and the audit rejects is
at most `a`. -/
theorem falseAlarm_at_setup_le (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.fullLaw L R).probOf
      (fun ω => A.RegisteredNullAt L ω.1.1 ∧ A.pValue ω.1 ω.2 ≤ a) ≤ a :=
  probOf_null_and_le ha (fun ω => A.pValue ω.1 ω.2 ≤ a) fun _ null => valid_at_setup null R ha

open Classical in
/-- **The same for names.** The chance that the registered null holds at the realized setup and the
audit names any group is at most `a`. -/
theorem falseName_at_setup_le (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.fullLaw L R).probOf
      (fun ω => A.RegisteredNullAt L ω.1.1 ∧ A.NamesSomeone ω.1 ω.2 a) ≤ a :=
  probOf_null_and_le ha (fun ω => A.NamesSomeone ω.1 ω.2 a) fun _ null => naming_at_setup null R ha

/-! ### Validity overall -/

/-- **The whole audit is valid under the registered null.** Suppose the registered null holds at
every setup that can occur. Then the p-value is at most `a` with probability at most `a`, some pair
is reported with probability at most `a`, and some group is named with probability at most `a`. The
models may react to the cue. The elicitor, the judge and the conjecturer enter only through the
null. -/
theorem valid_of_registeredNull
    (null : ∀ σ, 0 < L.setup.prob σ → A.RegisteredNullAt L σ) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.fullLaw L R).probOf (fun ω => A.pValue ω.1 ω.2 ≤ a) ≤ a ∧
      (A.fullLaw L R).probOf (fun ω => (A.differentiating ω.1 ω.2 a).Nonempty) ≤ a ∧
      (A.fullLaw L R).probOf (fun ω => A.NamesSomeone ω.1 ω.2 a) ≤ a := by
  have average : ∀ (E : AuditData G I J n Elic Helper Resp Seed × (Fin R → Relabel G I) → Prop)
      [DecidablePred E], (∀ σ, A.RegisteredNullAt L σ →
        (A.setupLaw L σ R).probOf (fun x => E ((σ, x.1), x.2)) ≤ a) →
      (A.fullLaw L R).probOf E ≤ a := by
    intro E _ each
    rw [FinDist.probOf, expect_fullLaw]
    refine (sum_le_sum fun σ _ => ?_).trans_eq (L.setup.expect_const a)
    rcases (L.setup.nonneg σ).eq_or_lt with never | possible
    · rw [← never, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (each σ (null σ possible)) possible.le
  exact ⟨average _ fun _ h => valid_at_setup h R ha,
    average _ fun _ h => differentiating_at_setup h R ha,
    average _ fun _ h => naming_at_setup h R ha⟩

/-! ### Links to the null given the design -/

/-- **From the registered null to the null given the design.** Let the questions be frozen. If the
registered null holds at every setup that can occur with the roster of `d`, the null of the pipeline
holds at the design `d`. -/
theorem nullAt_of_registeredNull [DecidableEq Cand] [DecidableEq Question]
    (frozen : A.FrozenQuestions) {d : (G → Cand) × (J → Question)}
    (null : ∀ σ : Elic × Helper, 0 < L.setup.prob σ → A.elicitor σ.1 = d.1 →
      A.RegisteredNullAt L σ) : A.NullAt L d := by
  refine nullAt_of_each_setup fun σ possible roster h γ => ?_
  -- Frozen questions are one fixed list `q` of questions at this setup.
  obtain ⟨z₀⟩ : Nonempty (ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed)) := by
    by_contra none
    rw [not_nonempty_iff] at none
    simpa using (A.testLaw L σ).sum_eq_one
  have fixed : ∀ z : ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed),
      A.conjecturer σ.2 (A.elicitor σ.1) z.1 = A.conjecturer σ.2 (A.elicitor σ.1) z₀.1 :=
    fun z => frozen _ _ _ _
  simp only [fixed]
  exact null σ possible roster (h _) γ

/-- **The special case in which the replies are exchangeable.** Exchangeable replies at the setup
`σ`, a blind judge and questions that do not read the labels imply the registered null at `σ`. -/
theorem registeredNullAt_of_exchangeable {σ : Elic × Helper}
    (replies : A.RepliesExchangeableAt L σ) (blind : A.BlindJudge)
    (questions : A.LabelBlindQuestions) : A.RegisteredNullAt L σ :=
  (lawInvariantGiven_questions replies blind questions).lawInvariant

end Pipeline

end LeanInterp.DifferentialTreatmentTest
