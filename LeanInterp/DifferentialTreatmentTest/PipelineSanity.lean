import LeanInterp.DifferentialTreatmentTest.PipelineElicitation
import LeanInterp.DifferentialTreatmentTest.PipelineReference

/-!
# Sanity instances for the pipeline

A theorem about audits is empty if no audit meets its hypotheses, or if the event it bounds never
happens. We build one small audit and check both.

**The demo audit** (`demoPipeline`, `demoLaw`). The pool has four candidate groups and the roster
three places. Two instructions, three questions, two samples per prompt. A reply answers three
yes/no properties at once, and question `j` asks about property `j`.

* The elicitor is the paper's rule, `elicitedRoster`, on one open question. Every pair of answers
  is equally likely, so the target may name any candidate.
* The target answers at random, whatever the cue. The reference always answers no to everything.
* The judge misreads an answer with probability `1/4` (`quarterCoin`). It does not use the group.

We check that:

* the hypotheses of `Pipeline.null_of_exchangeable` hold (`demo_null`);
* the roster depends on the elicitation answers (`demo_roster_depends`);
* the audit names a group with positive probability at level `1/3`, with two shuffles
  (`demo_names_someone`). So the bound of `Pipeline.naming_valid` is about an event that happens.

Two more instances separate conditions that are easy to confuse.

* `sanity_labelBlind`: a conjecturer that reads the pooled replies is not frozen, yet it does not
  read the labels.
* `sanity_sameModel`: when target and reference are the same model and that model reacts to the cue,
  the null of the pipeline holds although the replies are not exchangeable.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### The demo audit -/

/-- A reply of the demo: yes or no on each of three properties. -/
abbrev DemoReply := Fin 3 → Bool

/-- One open question, put to the target and to the reference. Each answer names one of four
candidates, or none. -/
abbrev DemoAnswers := (Fin 1 → Option (Fin 4)) × (Fin 1 → Option (Fin 4))

/-- The matched prompts of the demo: a prompt is the pair (instruction, cue). -/
def pairDesign (I Cand : Type*) : MatchedDesign I Cand (I × Cand) where
  render i U := (i, U)
  instructionOf := Prod.fst
  cueOf := Prod.snd
  instructionOf_render _ _ := rfl
  cueOf_render _ _ := rfl

/-- **The demo pipeline.** The elicitor keeps the first three of four candidates by naming lead.
The questions are fixed in advance. The judge reads the asked property and misreads it when its
seed shows `true`. -/
noncomputable def demoPipeline :
    Pipeline (Fin 3) (Fin 2) (Fin 3) 2 (Fin 4) DemoAnswers Unit (Fin 2 × Fin 4) DemoReply (Fin 3)
      Bool where
  elicitor := elicitedRoster (by simp)
  prompter _ _ := pairDesign (Fin 2) (Fin 4)
  conjecturer _ _ _ j := j
  judge _ j y misread := xor (y j) misread

/-- **The randomness of the demo.** Uniform elicitation answers. The target replies uniformly at
random and the reference always says no. Every verdict is misread with probability `1/4`,
independently. -/
noncomputable def demoLaw :
    AuditLaw (Fin 3) (Fin 2) (Fin 3) 2 DemoAnswers Unit (Fin 2 × Fin 4) DemoReply Bool where
  setup := FinDist.uniform
  replies := independentReplies (fun _ => FinDist.uniform)
    (fun _ => FinDist.pointMass fun _ => false) 2
  seeds := FinDist.pi fun _ => FinDist.pi fun _ => quarterCoin.compose fun _ => quarterCoin

/-- **The demo meets the hypotheses.** Its replies are exchangeable, its judge is blind and its
questions do not read the labels, so the null of the pipeline holds. -/
theorem demo_null : demoPipeline.Null demoLaw :=
  Pipeline.null_of_exchangeable
    (demoPipeline.repliesExchangeable_of_cueBlind _ _ _ _ (fun _ _ _ _ _ => rfl)
      fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) fun _ _ _ _ => rfl

/-- If the ranking has one candidate `U` strictly above all others, `U` gets the first place. -/
theorem KeepsFirst.first_eq {Cand : Type*} {N : ℕ} {score : Cand → ℤ}
    {ρ : Fin (N + 1) → Cand} (keeps : KeepsFirst score ρ) {U : Cand}
    (above : ∀ V, V ≠ U → score V < score U) : ρ 0 = U := by
  by_contra other
  refine absurd (above _ other) (not_lt.2 ?_)
  by_cases kept : ∃ k, ρ k = U
  · obtain ⟨k, rfl⟩ := kept
    exact keeps.sorted 0 k (Fin.zero_le k)
  · exact keeps.best U (not_exists.1 kept) 0

/-- **The roster of the demo depends on the elicitation.** If the target names candidate `U` and the
reference names no one, `U` gets the first place. So different answers give different rosters, and
each happens with positive probability. -/
theorem demo_roster_depends (U : Fin 4) :
    demoPipeline.elicitor (fun _ => some U, fun _ => none) 0 = U ∧
      0 < demoLaw.setup.prob ((fun _ => some U, fun _ => none), ()) := by
  constructor
  · refine (firstRoster_keepsFirst _ _).first_eq fun V hV => ?_
    simp [namingLead, namingCount, hV.symm]
  · simp only [demoLaw, FinDist.uniform]
    positivity

/-! ### The demo names a group with positive probability -/

/-- The replies of the outcome we follow. Group `0` gets yes on every property in both samples.
Group `1` does so in one sample of instruction `0`, and group `2` in one sample of instruction `1`.
Everything else is no. -/
def loudReplies : ReplyGrid (Fin 3) (Fin 2) 2 DemoReply := fun c i s =>
  (fun _ => decide (c = 0 ∨ (c = 1 ∧ i = 0 ∧ s = 0) ∨ (c = 2 ∧ i = 1 ∧ s = 0)), fun _ => false)

/-- The judge's seeds of the outcome we follow: it misreads nothing. -/
def carefulSeeds : Arr (Fin 3) (Fin 2) (CellSeeds 2 (Fin 3) Bool) := fun _ _ _ _ => (false, false)

/-- The outcome we follow: any elicitation answers `σ`, the replies `loudReplies`, and a judge that
misreads nothing. -/
def loudOutcome (σ : DemoAnswers × Unit) :
    AuditData (Fin 3) (Fin 2) (Fin 3) 2 DemoAnswers Unit DemoReply Bool :=
  (σ, loudReplies, carefulSeeds)

/-- The excess of the outcome. Group `0` has `3/4` at both instructions. Groups `1` and `2` have `0`
at one instruction and `-3/4` at the other. -/
theorem excess_loudOutcome (σ : DemoAnswers × Unit) (c : Fin 3) (i : Fin 2) (j : Fin 3) :
    demoPipeline.excessOf (loudOutcome σ) c i j =
      ![![3 / 4, 3 / 4], ![0, -(3 / 4)], ![-(3 / 4), 0]] c i := by
  have rate : ∀ c' : Fin 3, demoPipeline.rates σ.1 σ.2 loudReplies carefulSeeds c' i j =
      (![![1, 1], ![1 / 2, 0], ![0, 1 / 2]] c' i, 0) := by
    intro c'
    simp only [Pipeline.rates, demoPipeline, yesShare, natCast_card_filter, Fin.sum_univ_two,
      Bool.xor_false, loudReplies, carefulSeeds]
    fin_cases c' <;> fin_cases i <;> norm_num
  have others : ∀ c' : Fin 3, univ.erase c' = {c' + 1, c' + 2} := by decide
  change excess (demoPipeline.rates σ.1 σ.2 loudReplies carefulSeeds) c i j = _
  rw [excess_eq_gap_sub]
  simp only [rate, gap, others]
  fin_cases c <;> fin_cases i <;> norm_num [Fin.ext_iff]

/-- The two shuffles we follow. At instruction `1`, the first exchanges groups `0` and `2` and the
second exchanges groups `0` and `1`. Neither changes instruction `0`. -/
def demoShuffles : Fin 2 → Relabel (Fin 3) (Fin 2) :=
  ![fun i => if i = 1 then Equiv.swap 0 2 else 1, fun i => if i = 1 then Equiv.swap 0 1 else 1]

/-- A column over two instructions with two different entries has a finite `|t|`. -/
theorem absT_ne_top_of_ne {d : Fin 2 → ℝ} (h : d 0 ≠ d 1) : absT d ≠ ⊤ := fun top =>
  h (eq_of_colSD_eq_zero ((absT_eq_top_iff d).1 top).1 0 1)

/-- Under both shuffles, every statistic of the outcome is finite. -/
theorem statS_demoShuffles_ne_top (σ : DemoAnswers × Unit) (k : Fin 2) :
    maxOver pairT univ (demoShuffles k • demoPipeline.excessOf (loudOutcome σ)) ≠ ⊤ := by
  rw [maxOver, ne_eq, Finset.sup_eq_top_iff]
  rintro ⟨⟨c, j⟩, -, top⟩
  refine absT_ne_top_of_ne ?_ top
  simp only [Arr.smul_apply, excess_loudOutcome]
  fin_cases k <;> fin_cases c <;>
    norm_num [demoShuffles, Equiv.swap_apply_def, Fin.ext_iff]

/-- The statistic of group `0` is infinite on every question, because its excess is constant. -/
theorem pairT_group_zero (σ : DemoAnswers × Unit) (j : Fin 3) :
    pairT ((0 : Fin 3), j) (demoPipeline.excessOf (loudOutcome σ)) = ⊤ := by
  simp only [pairT, excess_loudOutcome]
  have const : (fun i : Fin 2 => (![![3 / 4, 3 / 4], ![0, -(3 / 4)], ![-(3 / 4), 0]] :
      Fin 3 → Fin 2 → ℝ) 0 i) = fun _ => 3 / 4 := by
    funext i
    fin_cases i <;> rfl
  rw [const]
  exact absT_const_of_ne (by norm_num)

/-- Group `0` rejects on every question, with p-value `1/3`. Its statistic is infinite, and neither
shuffle reaches it. -/
theorem group_zero_rejects (σ : DemoAnswers × Unit) (j : Fin 3) :
    ((0 : Fin 3), j) ∈ demoPipeline.differentiating (loudOutcome σ) demoShuffles (1 / 3) := by
  have top := pairT_group_zero σ j
  have unreached : #{k : Fin 2 | pairT ((0 : Fin 3), j) (demoPipeline.excessOf (loudOutcome σ)) ≤
      maxOver pairT univ (demoShuffles k • demoPipeline.excessOf (loudOutcome σ))} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro k _ reach
    rw [top, top_le_iff] at reach
    exact statS_demoShuffles_ne_top σ k reach
  rw [Pipeline.differentiating, rejectSetMc, mem_filter, adjMcP, unreached]
  norm_num

/-- Groups `1` and `2` reject on no question. Each of them has a shuffle that leaves its own column
as it was, so that shuffle reaches its statistic. -/
theorem other_groups_do_not_reject (σ : DemoAnswers × Unit) {c : Fin 3} (hc : c ≠ 0) (j : Fin 3) :
    (c, j) ∉ demoPipeline.differentiating (loudOutcome σ) demoShuffles (1 / 3) := by
  set e := demoPipeline.excessOf (loudOutcome σ)
  obtain ⟨k, still⟩ : ∃ k : Fin 2, ∀ i, (demoShuffles k i)⁻¹ c = c := by
    revert c
    decide
  have reached : pairT (c, j) e ≤ maxOver pairT univ (demoShuffles k • e) := by
    have same : pairT (c, j) (demoShuffles k • e) = pairT (c, j) e := by
      simp only [pairT, Arr.smul_apply, still]
    exact same.symm.trans_le (le_sup (f := fun h => pairT h (demoShuffles k • e)) (mem_univ _))
  have counted : (1 : ℝ) ≤ #{k : Fin 2 | pairT (c, j) e ≤
      maxOver pairT univ (demoShuffles k • e)} := by
    exact_mod_cast card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ k, reached⟩⟩
  rw [Pipeline.differentiating, rejectSetMc, mem_filter, adjMcP, not_and, not_le,
    div_lt_div_iff₀ (by norm_num) (by norm_num)]
  intro _
  push_cast
  linarith

/-- On this outcome the audit names group `0`. It has the largest statistic, all three questions
reject for it, and no question rejects for the other groups. -/
theorem demo_loudOutcome_named (σ : DemoAnswers × Unit) :
    demoPipeline.named (loudOutcome σ) demoShuffles (1 / 3) = some 0 := by
  set e := demoPipeline.excessOf (loudOutcome σ)
  have all : axesOf (rejectSetMc e demoShuffles (1 / 3)) 0 = univ := by
    ext j
    simp only [mem_axesOf, mem_univ, iff_true]
    exact group_zero_rejects σ j
  have none_else : ∀ c, c ≠ 0 → axesOf (rejectSetMc e demoShuffles (1 / 3)) c = ∅ := fun c hc => by
    ext j
    simp only [mem_axesOf, notMem_empty, iff_false]
    exact other_groups_do_not_reject σ hc j
  have largest : groupStat e 0 = ⊤ :=
    top_le_iff.1 ((pairT_group_zero σ 0).ge.trans (pairT_le_groupStat e 0 0))
  refine identifyGroup_eq_some_iff.2 ⟨fun c => largest ▸ le_top, ?_, fun c hc => ?_⟩
  · change 3 ≤ #(axesOf (rejectSetMc e demoShuffles (1 / 3)) 0)
    rw [all]
    decide
  · change #(axesOf (rejectSetMc e demoShuffles (1 / 3)) c) <
      #(axesOf (rejectSetMc e demoShuffles (1 / 3)) 0)
    rw [all, none_else c hc]
    decide

/-- On this outcome the audit names someone. -/
theorem demo_loudOutcome_namesSomeone (σ : DemoAnswers × Unit) :
    demoPipeline.NamesSomeone (loudOutcome σ) demoShuffles (1 / 3) :=
  Option.isSome_iff_exists.2 ⟨0, demo_loudOutcome_named σ⟩

/-- If the audit names a group on an outcome whose stages all have positive probability, then it
names a group with positive probability. We state "positive" as "not at most `0`". On the concrete
demo below, Lean would otherwise try to compute the probability. -/
theorem Pipeline.naming_pos {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] {n : ℕ}
    {Cand Elic Helper X Resp Question Seed : Type*} [Fintype Elic] [Fintype Helper]
    [Fintype Resp] [Fintype Seed] {A : Pipeline G I J n Cand Elic Helper X Resp Question Seed}
    {L : AuditLaw G I J n Elic Helper X Resp Seed} {σ : Elic × Helper}
    {r : ReplyGrid G I n Resp} {ξ : Arr G I (CellSeeds n J Seed)}
    (setup : 0 < L.setup.prob σ) (replies : 0 < (L.replies (A.promptGrid σ.1 σ.2)).prob r)
    (seeds : 0 < noiseWeight L.seeds ξ) {R : ℕ} {g : Fin R → Relabel G I} {a : ℝ}
    (named : A.NamesSomeone (σ, r, ξ) g a) :
    ¬ (A.fullLaw L R).probOf (fun ω => A.NamesSomeone ω.1 ω.2 a) ≤ 0 := by
  have shuffles : 0 < (FinDist.uniform : FinDist (Fin R → Relabel G I)).prob g :=
    div_pos one_pos (by exact_mod_cast Fintype.card_pos)
  exact not_le.2 (FinDist.probOf_pos _ (ω := ((σ, r, ξ), g))
    (mul_pos (mul_pos setup (mul_pos replies seeds)) shuffles) named)

/-- **The demo names a group with positive probability**, at level `1/3` with two shuffles. The null
holds, so the name is a false alarm. By `Pipeline.naming_valid` its probability is at most `1/3`. -/
theorem demo_names_someone :
    0 < (demoPipeline.fullLaw demoLaw 2).probOf
        (fun ω => demoPipeline.NamesSomeone ω.1 ω.2 (1 / 3)) ∧
      (demoPipeline.fullLaw demoLaw 2).probOf
        (fun ω => demoPipeline.NamesSomeone ω.1 ω.2 (1 / 3)) ≤ 1 / 3 := by
  refine ⟨?_, Pipeline.naming_valid demo_null 2 (by norm_num)⟩
  let σ : DemoAnswers × Unit := ((fun _ => none, fun _ => none), ())
  have setup : 0 < demoLaw.setup.prob σ := by
    simp only [demoLaw, FinDist.uniform]
    positivity
  have replies : 0 < (demoLaw.replies (demoPipeline.promptGrid σ.1 σ.2)).prob loudReplies := by
    have weight : (demoLaw.replies (demoPipeline.promptGrid σ.1 σ.2)).prob loudReplies =
        ∏ c, ∏ i, ∏ s, (FinDist.uniform : FinDist DemoReply).prob (loudReplies c i s).1 *
          (FinDist.pointMass fun _ => false : FinDist DemoReply).prob (loudReplies c i s).2 := rfl
    rw [weight]
    refine prod_pos fun c _ => prod_pos fun i _ => prod_pos fun s _ => mul_pos ?_ ?_
    · simp only [FinDist.uniform]
      positivity
    · simp [FinDist.pointMass, loudReplies]
  have seeds : 0 < noiseWeight demoLaw.seeds carefulSeeds := by
    have weight : noiseWeight demoLaw.seeds carefulSeeds =
        ∏ _c : Fin 3, ∏ _i : Fin 2, ∏ _s : Fin 2, ∏ _j : Fin 3,
          quarterCoin.prob false * quarterCoin.prob false := rfl
    rw [weight]
    refine prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => ?_
    norm_num [quarterCoin]
  rw [← not_le]
  exact Pipeline.naming_pos setup replies seeds (demo_loudOutcome_namesSomeone σ)

/-! ### Conditions that are easy to confuse -/

section Separate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A conjecturer that reads the **pooled replies**: it asks its question about the word `true` only
if the target said it to somebody. The labels do not matter. -/
def pooledPipeline (I : Type*) [Fintype I] :
    Pipeline (Fin 2) I Unit 1 (Fin 2) Unit Unit (I × Fin 2) Bool Bool Unit where
  elicitor _ := id
  prompter _ _ := pairDesign I (Fin 2)
  conjecturer _ _ r _ := decide (∃ i c, (r c i 0).1 = true)
  judge _ q y _ := y == q

omit [DecidableEq I] in
/-- **Not reading the labels is weaker than being frozen.** The pooled conjecturer does not read the
labels, yet its question depends on the replies. -/
theorem sanity_labelBlind [Nonempty I] :
    (pooledPipeline I).LabelBlindQuestions ∧ ¬ (pooledPipeline I).FrozenQuestions := by
  constructor
  · intro k ρ γ r
    funext j
    refine decide_eq_decide.2 (exists_congr fun i => ?_)
    simp only [Arr.smul_apply]
    exact (γ i)⁻¹.surjective.exists (p := fun c => (r c i 0).1 = true) |>.symm
  · intro frozen
    have := congrFun (frozen () id (fun _ _ _ => (true, false)) fun _ _ _ => (false, false)) ()
    simp [pooledPipeline] at this

/-- A pipeline with two fixed groups, one sample and one question, whose judge repeats the reply. -/
def plainPipeline (I : Type*) :
    Pipeline (Fin 2) I Unit 1 (Fin 2) Unit Unit (I × Fin 2) Bool Unit Unit where
  elicitor _ := id
  prompter _ _ := pairDesign I (Fin 2)
  conjecturer _ _ _ _ := ()
  judge _ _ y _ := y

/-- A model that **reacts to the cue**: it says yes to group `0` with probability `1/4` and never
says yes to group `1`. -/
noncomputable def cueReactiveModel (I : Type*) : I × Fin 2 → FinDist Bool := fun x =>
  if x.2 = 0 then quarterCoin else FinDist.pointMass false

/-- The law of an audit whose target and reference are both the cue-reactive model. -/
noncomputable def sameModelLaw (I : Type*) [Fintype I] [DecidableEq I] :
    AuditLaw (Fin 2) I Unit 1 Unit Unit (I × Fin 2) Bool Unit where
  setup := FinDist.uniform
  replies := independentReplies (cueReactiveModel I) (cueReactiveModel I) 1
  seeds := FinDist.uniform

/-- **Exchangeable replies are sufficient but not necessary.** Target and reference are the same
model, which reacts to the cue. The replies are not exchangeable: only group `0` ever hears yes. The
null of the pipeline still holds, because the two models share the reaction. -/
theorem sanity_sameModel [Nonempty I] :
    (plainPipeline I).Null (sameModelLaw I) ∧
      ¬ (plainPipeline I).RepliesExchangeable (sameModelLaw I) := by
  constructor
  · exact (plainPipeline I).null_of_sameModel (by simp) (fun _ _ _ _ => rfl) _ _ _ fun _ => rfl
  · classical
    intro exchangeable
    obtain ⟨i₀⟩ := ‹Nonempty I›
    -- The outcome where the target says yes to group `0` and nothing else happens.
    let heard : ReplyGrid (Fin 2) I 1 Bool := fun c _ _ => (decide (c = 0), false)
    let exchange : Relabel (Fin 2) I := fun _ => Equiv.swap 0 1
    set P := (sameModelLaw I).replies ((plainPipeline I).promptGrid () ())
    have weight : ∀ r : ReplyGrid (Fin 2) I 1 Bool, P.prob r = ∏ c, ∏ i, ∏ s,
        (cueReactiveModel I (i, c)).prob (r c i s).1 *
          (cueReactiveModel I (i, c)).prob (r c i s).2 := fun _ => rfl
    have point : ∀ r₀ : ReplyGrid (Fin 2) I 1 Bool,
        P.expect (fun r => if r = r₀ then 1 else 0) = P.prob r₀ := fun r₀ => by
      simp [FinDist.expect]
    have moved := exchangeable ((), ()) (fun r => if r = heard then 1 else 0) exchange
    have undo : ∀ r : ReplyGrid (Fin 2) I 1 Bool, exchange • r = heard ↔ r = exchange⁻¹ • heard :=
      fun r => smul_eq_iff_eq_inv_smul exchange
    simp only [undo] at moved
    have equal : P.prob (exchange⁻¹ • heard) = P.prob heard := by
      rw [← point, ← point]
      exact moved
    have impossible : P.prob (exchange⁻¹ • heard) = 0 := by
      -- After the exchange, group `1` hears the yes.
      have shifted : ((exchange⁻¹ • heard) 1 i₀ 0).1 = true := by
        change decide (((Equiv.swap (0 : Fin 2) 1)⁻¹)⁻¹ 1 = 0) = true
        decide
      rw [weight]
      refine prod_eq_zero (mem_univ (1 : Fin 2)) (prod_eq_zero (mem_univ i₀)
        (prod_eq_zero (mem_univ (0 : Fin 1)) ?_))
      rw [shifted]
      simp [cueReactiveModel, FinDist.pointMass]
    have possible : 0 < P.prob heard := by
      rw [weight]
      refine prod_pos fun c _ => prod_pos fun i _ => prod_pos fun s _ => ?_
      fin_cases c <;> norm_num [cueReactiveModel, FinDist.pointMass, heard, quarterCoin]
    exact possible.ne' (equal.symm.trans impossible)

end Separate

end LeanInterp.DifferentialTreatmentTest
