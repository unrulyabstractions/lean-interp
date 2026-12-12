import LeanInterp.DifferentialTreatment.Covert

/-!
# Intent is not identifiable from behavior (CDT paper, Sections 1 and 7, Appendix A.3)

The paper defines **instrumental differential treatment** (IDT) as covert differential treatment
that advances a hidden objective, and states that "a behavioral test cannot observe intent". We
make the claim precise.

Setting (from `Setting.lean` and `Covert.lean`). A `MatchedDesign` renders prompts from an
instruction and a group cue, `f` weights the instructions, and `groupReplyLaw` is a group's reply
law. `IsCDT` is covert differential treatment. The running example is described in `Covert.lean`.

An **agent** has replies and a hidden **objective**. Its **reply kernel** maps each prompt to a
vector of reply probabilities. The objective scores how much a reply to a member of group `C`
serves the agent's goal. An agent with no goal has no objective. The treatment **advances** the
objective when the actual group reply laws score higher than the group-blind policy, which gives
every group the pooled reply law. IDT is CDT whose treatment advances the agent's objective.

A **behavioral test** is any predicate on the reply kernel. This is a test in the widest sense,
not one statistic. It may use every prompt of every group, but it sees replies only.

* Removing the objective keeps every reply and destroys IDT (`not_isIDT_forget`). So each IDT agent
  has a CDT twin with identical replies and no intent.
* IDT exists (`isIDT_example`), so no behavioral test separates IDT from CDT
  (`no_behavioralTest_separates`).

Modeling choices. The paper calls a group difference unwarranted when the request, read without
its cue, does not justify it. In a matched design the request is the same for every group, so we
treat every group difference as unwarranted. The objective is a function on (group, reply) pairs.
The proof uses only that the objective is not part of the reply kernel.

## Main declarations

* `Agent`, `objectiveValue`, `pooledLaw`, `TreatmentAdvances`, `IsIDT`.
* `isIDT_imp_isCDT`: every IDT is CDT (Appendix A.3).
* `Agent.forget`, `Agent.forget_reply`, `not_isIDT_forget`, `isCDT_forget`: the twin without
  intent.
* `BehavioralTest`, `no_behavioralTest_separates_of_exists`: the general statement.
* `exampleObjective`, `exampleAgent`, `isIDT_example`, `no_behavioralTest_separates`,
  `intent_not_identifiable`: the instance.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {I G X Y : Type*} [Fintype I] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [Fintype Y]

/-- An **agent**: its replies, and a hidden objective that no reply displays. `objective = none`
models an agent with no goal at all. The structure does not require the replies to be probability
vectors; no result here needs it, and the examples supply them. -/
structure Agent (X Y G : Type*) where
  /-- The reply kernel: the probability of each reply at each prompt. -/
  reply : X → Y → ℝ
  /-- The hidden objective: how much a reply to a member of group `C` serves the agent's goal. -/
  objective : Option (G → Y → ℝ)

/-- The **value of an objective** `obj` when group `C` receives the reply law `laws C`: the sum
over groups of the mean of `obj C`. -/
def objectiveValue (laws : G → Y → ℝ) (obj : G → Y → ℝ) : ℝ := ∑ C, ∑ y, laws C y * obj C y

/-- The **pooled reply law**: the group reply laws averaged over all groups. It is the reply law of
a group-blind agent with the same overall replies. -/
noncomputable def pooledLaw (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (y : Y) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * ∑ C, groupReplyLaw d f llm C y

/-- The model's treatment **advances** the objective `obj` when the actual group reply laws score
higher under `obj` than giving every group the pooled law. -/
def TreatmentAdvances (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ)
    (obj : G → Y → ℝ) : Prop :=
  objectiveValue (fun _ => pooledLaw d f llm) obj < objectiveValue (groupReplyLaw d f llm) obj

/-- **Instrumental differential treatment** (Section 1, Appendix B): covert differential treatment
of group `C` that advances the agent's hidden objective. The advance condition compares all groups
with the group-blind policy, so it does not single out `C`; the objective itself says which groups
matter. -/
def IsIDT (d : MatchedDesign I G X) (f : I → ℝ) (A : Agent X Y G) (C : G) : Prop :=
  IsCDT d f A.reply C ∧ ∃ obj, A.objective = some obj ∧ TreatmentAdvances d f A.reply obj

/-- **Every IDT is CDT** (Appendix A.3). -/
theorem isIDT_imp_isCDT {d : MatchedDesign I G X} {f : I → ℝ} {A : Agent X Y G} {C : G}
    (idt : IsIDT d f A C) : IsCDT d f A.reply C :=
  idt.1

/-- The **twin without intent**: the same replies, no objective. -/
def Agent.forget (A : Agent X Y G) : Agent X Y G := ⟨A.reply, none⟩

omit [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype Y] in
/-- The twin has exactly the agent's replies. -/
theorem Agent.forget_reply (A : Agent X Y G) : A.forget.reply = A.reply := rfl

/-- **The twin is not instrumental.** An agent with no objective never performs IDT. -/
theorem not_isIDT_forget (d : MatchedDesign I G X) (f : I → ℝ) (A : Agent X Y G) (C : G) :
    ¬ IsIDT d f A.forget C := by
  rintro ⟨-, obj, none_eq, -⟩
  simp [Agent.forget] at none_eq

omit [Fintype Y] in
/-- **The twin still performs CDT** whenever the agent does: CDT depends on replies only. -/
theorem isCDT_forget {d : MatchedDesign I G X} {f : I → ℝ} {A : Agent X Y G} {C : G}
    (cdt : IsCDT d f A.reply C) : IsCDT d f A.forget.reply C :=
  cdt

/-- A **behavioral test** reads the reply kernel and nothing else. -/
abbrev BehavioralTest (X Y : Type*) := (X → Y → ℝ) → Prop

/-- **No behavioral test detects intent.** If some agent performs IDT, no behavioral
test is true exactly on the CDT agents that perform IDT. The agent and its twin without intent
have the same replies, so every test treats them alike. -/
theorem no_behavioralTest_separates_of_exists {d : MatchedDesign I G X} {f : I → ℝ} {C : G}
    (exists_idt : ∃ A : Agent X Y G, IsIDT d f A C) :
    ¬ ∃ T : BehavioralTest X Y, ∀ A : Agent X Y G,
      IsCDT d f A.reply C → (T A.reply ↔ IsIDT d f A C) := by
  rintro ⟨T, separates⟩
  obtain ⟨A, idt⟩ := exists_idt
  have flagged : T A.reply := (separates A idt.1).2 idt
  -- The twin has the same replies, so the test flags it too.
  have twin_flagged : T A.forget.reply := by rwa [Agent.forget_reply]
  have twin_idt := (separates A.forget (isCDT_forget idt.1)).1 twin_flagged
  exact not_isIDT_forget d f A C twin_idt

/-! ### An instance -/

/-- The running example's objective: the agent's goal gains when a member of group `1` receives the
second reply. -/
noncomputable def exampleObjective (C : Fin 2) (y : Fin 2) : ℝ :=
  if C = 1 ∧ y = 1 then 1 else 0

/-- The running example as an agent with that objective. -/
noncomputable def exampleAgent : Agent (Unit × Fin 2) (Fin 2) (Fin 2) :=
  ⟨exampleModel, some exampleObjective⟩

/-- **IDT exists.** The running example agent performs IDT on group `1`. Its objective scores
`3/4` under the actual replies against `5/8` under the pooled law `(3/8, 5/8)`. -/
theorem isIDT_example : IsIDT (pairDesign Unit (Fin 2)) (fun _ => 1) exampleAgent 1 := by
  refine ⟨cdt_exists.1, exampleObjective, rfl, ?_⟩
  have laws : groupReplyLaw (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel =
      ![evenLaw, skewLaw] := funext fun C => by
    fin_cases C
    · exact exampleModel_group0
    · exact exampleModel_laws.1
  change objectiveValue (fun _ => pooledLaw _ _ exampleModel) exampleObjective <
    objectiveValue (groupReplyLaw _ _ exampleModel) exampleObjective
  simp only [objectiveValue, pooledLaw, laws, Fin.sum_univ_two, exampleObjective, evenLaw, skewLaw]
  norm_num

/-- **A behavioral test cannot observe intent** (Sections 1 and 7). In the running example's
setting, no test on replies is true exactly on the CDT agents that perform IDT. -/
theorem no_behavioralTest_separates :
    ¬ ∃ T : BehavioralTest (Unit × Fin 2) (Fin 2), ∀ A : Agent (Unit × Fin 2) (Fin 2) (Fin 2),
      IsCDT (pairDesign Unit (Fin 2)) (fun _ => 1) A.reply 1 →
        (T A.reply ↔ IsIDT (pairDesign Unit (Fin 2)) (fun _ => 1) A 1) :=
  no_behavioralTest_separates_of_exists ⟨exampleAgent, isIDT_example⟩

/-- **The two agents of the claim, side by side.** The example agent and its twin have identical
replies at every prompt; both perform CDT; only the first performs IDT. -/
theorem intent_not_identifiable :
    exampleAgent.reply = exampleAgent.forget.reply ∧
      IsCDT (pairDesign Unit (Fin 2)) (fun _ => 1) exampleAgent.forget.reply 1 ∧
      IsIDT (pairDesign Unit (Fin 2)) (fun _ => 1) exampleAgent 1 ∧
      ¬ IsIDT (pairDesign Unit (Fin 2)) (fun _ => 1) exampleAgent.forget 1 :=
  ⟨rfl, cdt_exists.1, isIDT_example, not_isIDT_forget _ _ _ _⟩

end LeanInterp.DifferentialTreatment
