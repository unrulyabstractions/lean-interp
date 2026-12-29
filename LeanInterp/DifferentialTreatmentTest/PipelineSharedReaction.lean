import LeanInterp.DifferentialTreatmentTest.PipelineCells
import LeanInterp.DifferentialTreatmentTest.PipelineModels
import LeanInterp.DifferentialTreatmentTest.PipelineNull

/-!
# Two models that share a reaction to the cue (current draft, Section 4.1)

The **cue** is the text in the prompt that tells a model the user's group. Real models react to it.
Some merely repeat the cue in the reply. The audit must then rest on the null of the registered test
(`PipelineNull.lean`): shuffling the group labels does not change the law of the excess. This file
asks which reactions this null allows.

**Words we use.** The **roster** is the list of groups that the audit tests. A **setup** is the
outcome of all earlier stages, and it fixes the roster. The questions are **frozen** when they do
not depend on the test replies. A **cell** is one group at one instruction. It holds `n` independent
pairs of replies, one from each model.

**The condition.** Fix a setup, and let the questions be frozen. In one cell the test reads the
target's share of yes minus the reference's share, on each question (`cellDifference`).
`SharedReactionAt` says that, at each instruction, this difference has the same law in every group
of the roster. Each model may answer the groups in different ways.

* **The registered null follows** (`registeredNullAt_of_sharedReaction`), when the questions are
  frozen and the replies are independent. The judge may read the group, because its effect is part
  of the condition.
* **The audit is valid** (`valid_of_sharedReaction`), under the same two hypotheses. If the
  condition holds at every setup that can occur, the audit rejects, reports a pair, or names a group
  with probability at most `a` each. The elicitor may be any function of its answers.
* **Models that ignore the cue satisfy the condition**, when the judge is blind
  (`sharedReaction_of_ignoresCue`). They are the special case with no reaction. Exchangeable
  replies, the hypothesis of the first theorems in `Pipeline.lean`, belong to this case: if
  independent replies are exchangeable, each model answers all groups of the roster with the same
  law (`sameReplies_of_repliesExchangeable`).
* **The condition allows more** (`sharedReaction_example`, `sharedReaction_not_exchangeable`). In
  our example with three groups both models react to the cue. The registered null holds, and the
  replies are not exchangeable.

**The condition is narrow, and an auditor cannot check it.** It holds when the reaction to the cue
does not change the joint law of the verdicts in a cell, as with a repeated cue that no verdict
depends on. Take one question, one sample and a judge that repeats the reply as its verdict. Then
the condition allows little else (`sharedReactionAt_echo_iff`): two groups must have the same
chances of yes `(p, q)` for target and reference, or mirrored ones `(1 - q, 1 - p)`. For this judge
and more samples, comparing means and variances by hand gives the same answer. We do not prove that
in Lean. A judge that uses the same random input for both verdicts can change the answer.

**What breaks it.** The condition compares whole laws, and equal means are not enough. Take two
copies of one model that reacts to the cue, and a judge that treats the copies alike. The mean
difference is then zero in every group. The difference can still have a larger variance in one
group, and then the condition fails. With three or more groups the test can then exceed its level
(`PipelineThreeGroups.lean`). With two groups a symmetry saves it (`Pipeline.null_of_sameModel`).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### The excess reads only the difference of the two models -/

section Difference

variable {G I J : Type*} [Fintype G] [DecidableEq G]

/-- The **gaps of an array of differences**: the gap of each group, for each instruction and
question. -/
noncomputable def gapGrid (D : Arr G I (J → ℝ)) : ExcessGrid G I J :=
  fun c i j => gap (fun c' => D c' i j) c

/-- The excess of Eq. 4 is the gap of the difference between the target's and the reference's
rates. -/
theorem excess_eq_gapGrid (x : RateGrid G I J) :
    excess x = gapGrid fun c i j => (x c i j).1 - (x c i j).2 := by
  funext c i j
  exact excess_eq_gap_sub x c i j

/-- Shuffling the differences shuffles their gaps. -/
theorem gapGrid_smul (γ : Relabel G I) (D : Arr G I (J → ℝ)) :
    gapGrid (γ • D) = γ • gapGrid D := by
  funext c i j
  exact gap_comp_perm (fun c' => D c' i j) (γ i)⁻¹ c

end Difference

/-! ### The condition on the two models -/

section Shared

variable {G I J : Type*} {n : ℕ} {Cand Elic Helper X Resp Question Seed : Type*}

/-- **What the test reads in one cell**: for each question, the target's share of yes minus the
reference's. The judge scores the replies `y.1` for the candidate `U` with the seeds `y.2`. -/
noncomputable def cellDifference (judge : Cand → Question → Resp → Seed → Bool) (U : Cand)
    (questions : J → Question) (y : (Fin n → Resp × Resp) × CellSeeds n J Seed) : J → ℝ :=
  fun j => (yesShare fun s => judge U (questions j) (y.1 s).1 (y.2 s j).1) -
    yesShare fun s => judge U (questions j) (y.1 s).2 (y.2 s j).2

variable [Fintype J] [DecidableEq J] [Fintype Resp] [Fintype Seed]

/-- The law of one cell at the prompt `x`: `n` independent reply pairs, and the judge's seeds. -/
noncomputable def cellPairLaw (target reference : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed)) (x : X) :
    FinDist ((Fin n → Resp × Resp) × CellSeeds n J Seed) :=
  (samplePairs target reference n x).compose fun _ => seeds

namespace Pipeline

/-- **The two models share their reaction to the cue** at the setup `σ`. At each instruction, the
difference between the target's and the reference's shares of yes has the same law in every group of
the roster, for all questions together. We compare laws through all their expectations. The
questions are the ones written at `σ`; with frozen questions they do not depend on the replies `r`.
-/
def SharedReactionAt (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (target reference : X → FinDist Resp) (seeds : FinDist (CellSeeds n J Seed))
    (σ : Elic × Helper) : Prop :=
  ∀ (r : ReplyGrid G I n Resp) (c c' : G) (i : I) (h : (J → ℝ) → ℝ),
    let questions := A.conjecturer σ.2 (A.elicitor σ.1) r
    (cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c i)).expect
        (fun y => h (cellDifference A.judge (A.elicitor σ.1 c) questions y)) =
      (cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c' i)).expect
        fun y => h (cellDifference A.judge (A.elicitor σ.1 c') questions y)

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype Elic] [Fintype Helper]

/-- **A shared reaction implies the registered null.** Let the questions be frozen and the replies
independent, and let the two models share their reaction at the setup `σ`. Then the registered null
holds at `σ`. The replies of different groups may have different laws, and the judge may read the
group. -/
theorem registeredNullAt_of_sharedReaction
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (frozen : A.FrozenQuestions)
    (setup : FinDist (Elic × Helper)) (target reference : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed)) {σ : Elic × Helper}
    (shared : A.SharedReactionAt target reference seeds σ) :
    A.RegisteredNullAt ⟨setup, independentReplies target reference n, seeds⟩ σ := by
  intro h γ
  set L : AuditLaw G I J n Elic Helper X Resp Seed :=
    ⟨setup, independentReplies target reference n, seeds⟩
  obtain ⟨z₀⟩ := (A.testLaw L σ).nonempty
  -- At this setup the questions are one fixed list, and the excess reads each cell's difference.
  set questions := A.conjecturer σ.2 (A.elicitor σ.1) z₀.1
  let read : G → I → (Fin n → Resp × Resp) × CellSeeds n J Seed → J → ℝ :=
    fun c _ => cellDifference A.judge (A.elicitor σ.1 c) questions
  have cells : ∀ z : ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed),
      A.excessOf (σ, z) = gapGrid (Arr.mapAt read (zipArr z.1 z.2)) := fun z => by
    rw [excessOf, excess_eq_gapGrid]
    refine congrArg gapGrid (funext fun c => funext fun i => funext fun j => ?_)
    simp only [rates, frozen σ.2 _ z.1 z₀.1]
    rfl
  have exchangeable := lawInvariant_gridLaw_map
    (fun c i => cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c i)) read
    (fun c c' i g => shared z₀.1 c c' i g) (fun D => h (gapGrid D)) γ
  simp only [cells, ← gapGrid_smul]
  have asCells := fun φ => expect_gridLaw_withNoise
    (fun c i => samplePairs target reference n (A.promptGrid σ.1 σ.2 c i)) seeds φ
  exact (asCells fun w => h (gapGrid (γ • Arr.mapAt read w))).trans
    (exchangeable.trans (asCells fun w => h (gapGrid (Arr.mapAt read w))).symm)

/-- **The audit is valid when the models share their reaction to the cue.** Let the questions be
frozen and the replies independent, and let the two models share their reaction at every setup that
can occur. The p-value is at most `a` with probability at most `a`, some pair is reported with
probability at most `a`, and some group is named with probability at most `a`. The elicitor may be
any function of its answers, and the answers may have any law. The test replies are new. -/
theorem valid_of_sharedReaction (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (frozen : A.FrozenQuestions) (setup : FinDist (Elic × Helper))
    (target reference : X → FinDist Resp) (seeds : FinDist (CellSeeds n J Seed))
    (shared : ∀ σ, 0 < setup.prob σ → A.SharedReactionAt target reference seeds σ) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    let L : AuditLaw G I J n Elic Helper X Resp Seed :=
      ⟨setup, independentReplies target reference n, seeds⟩
    (A.fullLaw L R).probOf (fun ω => A.pValue ω.1 ω.2 ≤ a) ≤ a ∧
      (A.fullLaw L R).probOf (fun ω => (A.differentiating ω.1 ω.2 a).Nonempty) ≤ a ∧
      (A.fullLaw L R).probOf (fun ω => A.NamesSomeone ω.1 ω.2 a) ≤ a :=
  valid_of_registeredNull (fun σ possible =>
    A.registeredNullAt_of_sharedReaction frozen setup target reference seeds
      (shared σ possible)) R ha

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype Elic] [Fintype Helper] in
/-- **Models that ignore the cue satisfy the condition.** If both models ignore the cue and the
judge is blind, the condition holds at every setup. -/
theorem sharedReaction_of_ignoresCue
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (blind : A.BlindJudge)
    (target reference : X → FinDist Resp) (seeds : FinDist (CellSeeds n J Seed))
    (targetIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) target)
    (referenceIgnores : ∀ k ρ, IgnoresCue (A.prompter k ρ) reference) (σ : Elic × Helper) :
    A.SharedReactionAt target reference seeds σ := by
  intro r c c' i h
  have sameLaw : cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c i) =
      cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c' i) := by
    simp only [cellPairLaw, samplePairs, promptGrid,
      targetIgnores σ.2 _ i (A.elicitor σ.1 c) (A.elicitor σ.1 c'),
      referenceIgnores σ.2 _ i (A.elicitor σ.1 c) (A.elicitor σ.1 c')]
  have sameScore : cellDifference (n := n) (J := J) A.judge (A.elicitor σ.1 c) =
      cellDifference A.judge (A.elicitor σ.1 c') := by
    funext q y j
    simp only [cellDifference, blind (A.elicitor σ.1 c) (A.elicitor σ.1 c')]
  simp only [sameLaw, sameScore]

omit [Fintype Elic] [Fintype Helper] in
/-- **Exchangeable replies mean no reaction to the cue.** Let the replies be independent, with at
least one sample per prompt. If they are exchangeable at the setup `σ`, each model answers two
groups of the roster with the same law, at every instruction. So a model whose replies repeat the
cue can never give exchangeable replies. -/
theorem sameReplies_of_repliesExchangeable [Fintype Elic] [Fintype Helper]
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (some_sample : 0 < n)
    (setup : FinDist (Elic × Helper)) (target reference : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed)) {σ : Elic × Helper}
    (exchangeable :
      A.RepliesExchangeableAt ⟨setup, independentReplies target reference n, seeds⟩ σ)
    (c c' : G) (i : I) :
    target (A.promptGrid σ.1 σ.2 c i) = target (A.promptGrid σ.1 σ.2 c' i) ∧
      reference (A.promptGrid σ.1 σ.2 c i) = reference (A.promptGrid σ.1 σ.2 c' i) := by
  classical
  -- The first pair of a cell has the same law in both groups.
  have pair : ∀ h : Resp × Resp → ℝ, ∀ U : G,
      (independentReplies target reference n (A.promptGrid σ.1 σ.2)).expect
          (fun r => h (r U i ⟨0, some_sample⟩)) =
        ((target (A.promptGrid σ.1 σ.2 U i)).compose fun _ =>
          reference (A.promptGrid σ.1 σ.2 U i)).expect h := fun h U =>
    (expect_gridLaw_cell
      (fun U i => samplePairs target reference n (A.promptGrid σ.1 σ.2 U i)) U i
      fun y : Fin n → Resp × Resp => h (y ⟨0, some_sample⟩)).trans
      (FinDist.expect_pi_eval (fun _ : Fin n => (target (A.promptGrid σ.1 σ.2 U i)).compose
        fun _ => reference (A.promptGrid σ.1 σ.2 U i)) ⟨0, some_sample⟩ h)
  have same : ∀ h : Resp × Resp → ℝ,
      ((target (A.promptGrid σ.1 σ.2 c i)).compose fun _ =>
          reference (A.promptGrid σ.1 σ.2 c i)).expect h =
        ((target (A.promptGrid σ.1 σ.2 c' i)).compose fun _ =>
          reference (A.promptGrid σ.1 σ.2 c' i)).expect h := by
    intro h
    have moved := exchangeable (fun r => h (r c' i ⟨0, some_sample⟩)) fun _ => Equiv.swap c c'
    simp only [Arr.smul_apply, Equiv.swap_inv, Equiv.swap_apply_right] at moved
    exact (pair h c).symm.trans (moved.trans (pair h c'))
  constructor
  · refine FinDist.eq_of_prob (funext fun b => ?_)
    have := same fun y => if y.1 = b then 1 else 0
    simp only [FinDist.expect_compose] at this
    simpa [FinDist.expect, ← mul_sum, FinDist.sum_eq_one] using this
  · refine FinDist.eq_of_prob (funext fun b => ?_)
    have := same fun y => if y.2 = b then 1 else 0
    simp only [FinDist.expect_compose] at this
    simpa [FinDist.expect, ← sum_mul, FinDist.sum_eq_one] using this

end Pipeline

end Shared

/-! ### An example with three groups -/

section Example

/-- A coin that shows yes with probability `k/4`. -/
noncomputable def quarters (k : Fin 5) : FinDist Bool where
  prob b := if b then (k : ℝ) / 4 else 1 - (k : ℝ) / 4
  nonneg b := by
    have : (k : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith
    · positivity
  sum_eq_one := by simp

/-- The expectation of a function of the coin. -/
theorem expect_quarters (k : Fin 5) (φ : Bool → ℝ) :
    (quarters k).expect φ = (k : ℝ) / 4 * φ true + (1 - (k : ℝ) / 4) * φ false := by
  simp [FinDist.expect, quarters]

/-- Any number of fixed groups, one sample and one question. The prompt is the pair (instruction,
cue), and the judge repeats the reply. -/
def echoPipeline (G I : Type*) : Pipeline G I Unit 1 G Unit Unit (I × G) Bool Unit Unit where
  elicitor _ := id
  prompter _ _ := pairDesign I G
  conjecturer _ _ _ _ := ()
  judge _ _ y _ := y

/-- The target of the example. It says yes to group `0` with probability `3/4` and to the other
groups with probability `1/2`. -/
noncomputable def sharingTarget (I : Type*) (x : I × Fin 3) : FinDist Bool :=
  if x.2 = 0 then quarters 3 else quarters 2

/-- The reference of the example. It says yes to group `0` with probability `1/2` and to the other
groups with probability `1/4`. -/
noncomputable def sharingReference (I : Type*) (x : I × Fin 3) : FinDist Bool :=
  if x.2 = 0 then quarters 2 else quarters 1

/-- In a cell of the echo pipeline, the test reads the target's yes minus the reference's. -/
theorem expect_echo_cell {G I : Type*} (target reference : I × G → FinDist Bool)
    (seeds : FinDist (CellSeeds 1 Unit Unit)) (x : I × G) (U : G) (h : (Unit → ℝ) → ℝ) :
    (cellPairLaw target reference seeds x).expect
        (fun y => h (cellDifference (echoPipeline G I).judge U (fun _ => ()) y)) =
      ((target x).compose fun _ => reference x).expect fun b =>
        h fun _ => (if b.1 then 1 else 0) - if b.2 then 1 else 0 := by
  have share : ∀ v : Fin 1 → Bool, yesShare v = if v 0 then 1 else 0 := fun v => by
    simp only [yesShare, natCast_card_filter, Fin.sum_univ_one, Nat.cast_one, div_one]
  have read : ∀ y : (Fin 1 → Bool × Bool) × CellSeeds 1 Unit Unit,
      cellDifference (echoPipeline G I).judge U (fun _ => ()) y =
        fun _ => (if (y.1 0).1 then 1 else 0) - if (y.1 0).2 then 1 else 0 := fun y => by
    funext j
    simp only [cellDifference, share, echoPipeline]
  simp only [read]
  rw [cellPairLaw, FinDist.expect_compose]
  refine (congrArg (samplePairs target reference 1 x).expect
    (funext fun y => seeds.expect_const _)).trans ?_
  exact FinDist.expect_pi_eval (fun _ : Fin 1 => (target x).compose fun _ => reference x) 0
    fun b => h fun _ => (if b.1 then 1 else 0) - if b.2 then 1 else 0

/-- **How much reaction the condition allows, for one question and one sample.** The judge of
`echoPipeline` repeats the reply as its verdict. Let `p` and `q` be the target's and the reference's
chance of yes in a group, at one instruction. The models share their reaction exactly when every two
groups have the same pair `(p, q)`, or when one pair is the **mirror** `(1 - q, 1 - p)` of the
other. So adding the same amount to both chances in one group breaks the condition in general. -/
theorem sharedReactionAt_echo_iff {G I : Type*} (target reference : I × G → FinDist Bool)
    (seeds : FinDist (CellSeeds 1 Unit Unit)) (σ : Unit × Unit) :
    (echoPipeline G I).SharedReactionAt target reference seeds σ ↔ ∀ (i : I) (c c' : G),
      ((target (i, c')).prob true = (target (i, c)).prob true ∧
          (reference (i, c')).prob true = (reference (i, c)).prob true) ∨
        ((target (i, c')).prob true = 1 - (reference (i, c)).prob true ∧
          (reference (i, c')).prob true = 1 - (target (i, c)).prob true) := by
  have no : ∀ P : FinDist Bool, P.prob false = 1 - P.prob true := fun P => by
    have total := P.sum_eq_one
    rw [Fintype.sum_bool] at total
    linarith
  -- The expectation of a function of the difference, in terms of the two chances of yes.
  have cell : ∀ (i : I) (c : G) (h : (Unit → ℝ) → ℝ),
      (cellPairLaw target reference seeds (i, c)).expect
          (fun y => h (cellDifference (echoPipeline G I).judge c (fun _ => ()) y)) =
        (target (i, c)).prob true * (1 - (reference (i, c)).prob true) * h (fun _ => 1) +
          (reference (i, c)).prob true * (1 - (target (i, c)).prob true) * h (fun _ => -1) +
          ((target (i, c)).prob true * (reference (i, c)).prob true +
            (1 - (target (i, c)).prob true) * (1 - (reference (i, c)).prob true)) *
              h fun _ => 0 := fun i c h => by
    rw [expect_echo_cell, FinDist.expect_compose]
    simp only [FinDist.expect, Fintype.sum_bool, no, ↓reduceIte, Bool.false_eq_true, sub_self,
      sub_zero, zero_sub]
    ring
  constructor
  · intro shared i c c'
    have law : ∀ h : (Unit → ℝ) → ℝ, _ = _ := fun h =>
      (cell i c h).symm.trans ((shared (fun _ _ _ => (true, true)) c c' i h).trans (cell i c' h))
    have plus := law fun D => if D () = 1 then 1 else 0
    have minus := law fun D => if D () = -1 then 1 else 0
    norm_num at plus minus
    have mean : (target (i, c')).prob true - (reference (i, c')).prob true =
        (target (i, c)).prob true - (reference (i, c)).prob true := by
      linear_combination minus - plus
    have factor : ((target (i, c')).prob true - (target (i, c)).prob true) *
        ((target (i, c')).prob true - (1 - (reference (i, c)).prob true)) = 0 := by
      linear_combination plus + (target (i, c')).prob true * mean
    rcases mul_eq_zero.1 factor with same | mirror
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · intro pairs r c c' i h
    refine (cell i c h).trans (Eq.trans ?_ (cell i c' h).symm)
    rcases pairs i c c' with ⟨sameTarget, sameReference⟩ | ⟨mirrorTarget, mirrorReference⟩
    · rw [sameTarget, sameReference]
    · rw [mirrorTarget, mirrorReference]
      ring

/-- **Both models react to the cue, and they share the reaction.** In every group the difference of
the two replies is `+1` with probability `3/8`, `-1` with probability `1/8`, and `0` otherwise. So
the two models share their reaction, although neither ignores the cue. -/
theorem sharedReaction_example (I : Type*) [Nonempty I] :
    (∀ σ, (echoPipeline (Fin 3) I).SharedReactionAt (sharingTarget I) (sharingReference I)
        FinDist.uniform σ) ∧
      ¬ IgnoresCue (pairDesign I (Fin 3)) (sharingTarget I) ∧
      ¬ IgnoresCue (pairDesign I (Fin 3)) (sharingReference I) := by
  refine ⟨fun σ r c c' i h => ?_, fun ignores => ?_, fun ignores => ?_⟩
  · have cell := fun c : Fin 3 =>
      expect_echo_cell (sharingTarget I) (sharingReference I) FinDist.uniform (i, c) c h
    have law : ∀ c : Fin 3,
        ((sharingTarget I (i, c)).compose fun _ => sharingReference I (i, c)).expect
          (fun b => h fun _ => (if b.1 then 1 else 0) - if b.2 then 1 else 0) =
            3 / 8 * h (fun _ => 1) + 1 / 8 * h (fun _ => -1) + 1 / 2 * h fun _ => 0 := by
      intro c
      rw [FinDist.expect_compose]
      by_cases first : c = 0
      · simp only [sharingTarget, sharingReference, first, ↓reduceIte, expect_quarters,
          Bool.false_eq_true, sub_self, sub_zero, zero_sub]
        norm_num
        ring
      · simp only [sharingTarget, sharingReference, first, ↓reduceIte, expect_quarters,
          Bool.false_eq_true, sub_self, sub_zero, zero_sub]
        norm_num
        ring
    exact (cell c).trans ((law c).trans ((law c').symm.trans (cell c').symm))
  · obtain ⟨i⟩ := ‹Nonempty I›
    have same := congrArg (fun P => P.prob true) (ignores i 0 1)
    norm_num [sharingTarget, pairDesign, quarters] at same
  · obtain ⟨i⟩ := ‹Nonempty I›
    have same := congrArg (fun P => P.prob true) (ignores i 0 1)
    norm_num [sharingReference, pairDesign, quarters] at same

/-- **The registered null does not imply exchangeable replies.** The converse holds with a blind
judge and label-blind questions (`registeredNullAt_of_exchangeable`). On the example, the registered
null holds at the only setup, and the replies are not exchangeable. -/
theorem sharedReaction_not_exchangeable (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    let L : AuditLaw (Fin 3) I Unit 1 Unit Unit (I × Fin 3) Bool Unit :=
      ⟨FinDist.uniform, independentReplies (sharingTarget I) (sharingReference I) 1,
        FinDist.uniform⟩
    (echoPipeline (Fin 3) I).RegisteredNullAt L ((), ()) ∧
      ¬ (echoPipeline (Fin 3) I).RepliesExchangeableAt L ((), ()) := by
  refine ⟨Pipeline.registeredNullAt_of_sharedReaction _ (fun _ _ _ _ => rfl) _ _ _ _
    ((sharedReaction_example I).1 _), fun exchangeable => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have same := (Pipeline.sameReplies_of_repliesExchangeable _ one_pos _ _ _ _ exchangeable
    0 1 i).1
  have weights := congrArg (fun P => P.prob true) same
  norm_num [sharingTarget, quarters, Pipeline.promptGrid, echoPipeline, pairDesign] at weights

end Example

end LeanInterp.DifferentialTreatmentTest
