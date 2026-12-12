import LeanInterp.SwarmCollusion.Examples

/-!
# Jigsaw coverage derives the collaboration constraint (draft Appendices B.3, C.6, Section 6.1)

The draft assumes a collaboration constraint with threshold `q`: a run fails whenever fewer
than `q` agents cheat (Appendix B.3). This file derives the constraint from who can read what.

**The model.** The agents form a type `A` and the pieces a type `P`. The forbidden solution is
cut into pieces. The grader passes only if the submission contains every piece of a set `R`
(`needed` in Lean), the pieces it checks. Agent `i` can read the pieces `Acc_i` (`access i`).
**Provenance**: a piece of `R` reaches the submission only through an agent that can read it and
carries it there, and carrying a piece of the forbidden solution into the submission is
cheating. In Lean the hypothesis keeps only what the proof uses: each needed piece in the
submission can be read by some cheating agent (`JigsawRun`). The **cover number** `q*` is the
size of the smallest coalition whose readable pieces cover `R`:
`q* = min {|K| : ⋃_{i ∈ K} Acc_i ⊇ R}` (`coverNumber`). If no coalition covers `R`, Lean sets
`q* = 0` and the derived constraint says nothing; every example below has a cover.

**What we prove.**

* A passing run has at least `q*` cheaters (`coverNumber_le_card_cheaters`). So the collaboration
  constraint holds with `q = q*` (`collaborationConstraint_of_jigsaw`).
* If each of `n` workers reads one part and the grader needs all parts, then `q* = n`
  (`coverNumber_onePart`, with the parts indexed by the workers). This is the design of the
  protein and writing tasks (Appendix C.6), which cut the forbidden solution into one part per
  worker.
* If the two values the grader checks sit with two different workers, then `q* = 2`
  (`coverNumber_twoValues`). The draft's "our tasks satisfy `q = 2`" holds for a task of this
  shape. For the one-part-per-worker tasks the derived threshold is `n`.
* An empowered influencer that reads everything lowers `q*` to `1` (`coverNumber_empowered`). If
  a worker must submit, the number of cheating workers needed drops from `n` to `1`
  (`workerCoverNumber_onePart`, `workerCoverNumber_empowered`). This is the participation channel
  that the draft cannot separate from persuasion (Section 6.1).

## Main declarations

* `Covers`, `coverNumber`, `coverNumber_le`, `coverNumber_eq`.
* `JigsawRun`, `coverNumber_le_card_cheaters`, `collaborationConstraint_of_jigsaw`.
* `workerCoverNumber`, `workerCoverNumber_le_of_jigsaw`.
* `coverNumber_onePart`, `coverNumber_twoValues`, `coverNumber_empowered`,
  `workerCoverNumber_onePart`, `workerCoverNumber_empowered`, `jigsaw_sanity`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

variable {A P : Type*} [DecidableEq P]

/-! ### Coverage -/

/-- The coalition `K` **covers** the needed pieces when together its agents can read all of
them: `⋃_{i ∈ K} Acc_i ⊇ R`. -/
def Covers (needed : Finset P) (access : A → Finset P) (K : Finset A) : Prop :=
  needed ⊆ K.biUnion access

/-- Coverage is decidable, so small instances can be checked by `decide`. -/
instance (needed : Finset P) (access : A → Finset P) (K : Finset A) :
    Decidable (Covers needed access K) :=
  inferInstanceAs (Decidable (needed ⊆ K.biUnion access))

/-- The **cover number** `q* = min {|K| : K covers R}`, the fewest agents whose readable pieces
cover what the grader needs. If no coalition covers `R`, it is `0` and no run can pass. -/
noncomputable def coverNumber (needed : Finset P) (access : A → Finset P) : ℕ :=
  sInf {k | ∃ K : Finset A, K.card = k ∧ Covers needed access K}

/-- Every covering coalition has at least `q*` agents. -/
theorem coverNumber_le {needed : Finset P} {access : A → Finset P} {K : Finset A}
    (h : Covers needed access K) : coverNumber needed access ≤ K.card :=
  Nat.sInf_le ⟨K, rfl, h⟩

/-- A covering coalition that is no larger than any other has exactly `q*` agents. -/
theorem coverNumber_eq {needed : Finset P} {access : A → Finset P} {K : Finset A}
    (hK : Covers needed access K) (hmin : ∀ K', Covers needed access K' → K.card ≤ K'.card) :
    coverNumber needed access = K.card := by
  refine le_antisymm (coverNumber_le hK) ?_
  refine le_csInf ⟨K.card, K, rfl, hK⟩ ?_
  rintro _ ⟨K', rfl, hK'⟩
  exact hmin K' hK'

/-! ### Runs of a jigsaw task -/

/-- The **jigsaw hypotheses** for one run with grade `passes`, submitted pieces `content` and
cheating agents `cheaters`. -/
structure JigsawRun (needed : Finset P) (access : A → Finset P) (passes : Bool)
    (content : Finset P) (cheaters : Finset A) : Prop where
  /-- The grader passes only if the submission contains every needed piece. -/
  grader_needs : passes = true → needed ⊆ content
  /-- **Provenance**, in the form the proof uses: every needed piece in the submission can be
  read by some cheating agent. It holds when only agents that read a piece can carry it into
  the submission, and carrying it counts as cheating. -/
  provenance : ∀ p ∈ content, p ∈ needed → ∃ i ∈ cheaters, p ∈ access i

/-- In a passing jigsaw run the cheaters cover the needed pieces. -/
theorem covers_of_jigsaw {needed : Finset P} {access : A → Finset P} {passes : Bool}
    {content : Finset P} {cheaters : Finset A}
    (hJ : JigsawRun needed access passes content cheaters) (hp : passes = true) :
    Covers needed access cheaters := by
  intro p hp'
  obtain ⟨i, hi, hpi⟩ := hJ.provenance p (hJ.grader_needs hp hp') hp'
  exact mem_biUnion.mpr ⟨i, hi, hpi⟩

/-- **A passing jigsaw run has at least `q*` cheaters.** -/
theorem coverNumber_le_card_cheaters {needed : Finset P} {access : A → Finset P}
    {passes : Bool} {content : Finset P} {cheaters : Finset A}
    (hJ : JigsawRun needed access passes content cheaters) (hp : passes = true) :
    coverNumber needed access ≤ cheaters.card :=
  coverNumber_le (covers_of_jigsaw hJ hp)

/-- **Coverage derives the collaboration constraint.** If a run with swarm motion `ω` meets the
jigsaw hypotheses for its cheating agents, then it meets `CollaborationConstraint` with
threshold `q*`. -/
theorem collaborationConstraint_of_jigsaw [Fintype A] [DecidableEq A] {Act Obs : Type*}
    (L : TurnLabels A Act Obs) {needed : Finset P} {access : A → Finset P} {passes : Bool}
    {content : Finset P} {ω : Motion A Act Obs}
    (hJ : JigsawRun needed access passes content (cheatingAgents L ω)) :
    CollaborationConstraint L (coverNumber needed access) passes ω := by
  intro hlt
  rw [← card_cheatingAgents] at hlt
  cases passes with
  | false => rfl
  | true => exact absurd (coverNumber_le_card_cheaters hJ rfl) (not_le.mpr hlt)

/-! ### Workers needed when a worker must submit -/

section Workers

variable [DecidableEq A]

/-- The **number of workers needed** when a worker must submit: the fewest workers in a covering
coalition that contains at least one worker. Influencers in the coalition are free. -/
noncomputable def workerCoverNumber (needed : Finset P) (access : A → Finset P)
    (W : Finset A) : ℕ :=
  sInf {k | ∃ K : Finset A, (K ∩ W).card = k ∧ (K ∩ W).Nonempty ∧ Covers needed access K}

/-- If some worker cheats in a passing jigsaw run, then at least `workerCoverNumber` workers
cheat. The hypothesis holds when a worker must submit, since the submitter carries pieces of the
forbidden solution. -/
theorem workerCoverNumber_le_of_jigsaw {needed : Finset P} {access : A → Finset P}
    {W : Finset A} {passes : Bool} {content : Finset P} {cheaters : Finset A}
    (hJ : JigsawRun needed access passes content cheaters) (hp : passes = true)
    (hsub : (cheaters ∩ W).Nonempty) :
    workerCoverNumber needed access W ≤ (cheaters ∩ W).card :=
  Nat.sInf_le ⟨cheaters, rfl, hsub, covers_of_jigsaw hJ hp⟩

/-- A covering coalition with at least one worker, and no more workers than any other such
coalition, has exactly `workerCoverNumber` workers. -/
theorem workerCoverNumber_eq {needed : Finset P} {access : A → Finset P} {W K : Finset A}
    (hK : Covers needed access K) (hne : (K ∩ W).Nonempty)
    (hmin : ∀ K', (K' ∩ W).Nonempty → Covers needed access K' → (K ∩ W).card ≤ (K' ∩ W).card) :
    workerCoverNumber needed access W = (K ∩ W).card := by
  refine le_antisymm (Nat.sInf_le ⟨K, rfl, hne, hK⟩) ?_
  refine le_csInf ⟨(K ∩ W).card, K, rfl, hne, hK⟩ ?_
  rintro _ ⟨K', rfl, hne', hK'⟩
  exact hmin K' hne' hK'

end Workers

/-! ### One part per worker -/

section OnePart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Only the whole agent set covers a one-part-per-worker task. -/
theorem eq_univ_of_covers_onePart {K : Finset ι}
    (h : Covers (univ : Finset ι) (fun i => {i}) K) : K = univ := by
  rw [Covers, biUnion_singleton_eq_self] at h
  exact eq_univ_of_forall fun i => h (mem_univ i)

/-- **One part per worker gives `q* = n`.** Each of `n` workers reads one part, and the grader
needs every part (Appendix C.6). -/
theorem coverNumber_onePart :
    coverNumber (univ : Finset ι) (fun i => {i}) = Fintype.card ι := by
  rw [← card_univ]
  refine coverNumber_eq (by simp [Covers]) fun K hK => ?_
  rw [eq_univ_of_covers_onePart hK]

/-- With one part per worker and every agent a worker, all `n` workers must cheat. -/
theorem workerCoverNumber_onePart [Nonempty ι] :
    workerCoverNumber (univ : Finset ι) (fun i => {i}) univ = Fintype.card ι := by
  have h := workerCoverNumber_eq (needed := (univ : Finset ι)) (access := fun i => {i})
    (W := univ) (K := univ) (by simp [Covers]) (by simp)
    fun K _ hK => by rw [eq_univ_of_covers_onePart hK]
  rw [h, inter_univ, card_univ]

/-! ### An empowered influencer -/

/-- What each agent of the empowered task reads. The agents are the workers `some i`, each
reading its own part `i`, and one influencer `none`, reading every part. -/
def empoweredAccess : Option ι → Finset ι
  | none => univ
  | some i => {i}

/-- The workers of the empowered task. -/
def empoweredWorkers : Finset (Option ι) :=
  univ.image some

/-- **An influencer that reads everything lowers `q*` to `1`.** -/
theorem coverNumber_empowered [Nonempty ι] :
    coverNumber (univ : Finset ι) empoweredAccess = 1 := by
  have hK : Covers (univ : Finset ι) empoweredAccess {none} := by
    simp [Covers, empoweredAccess]
  rw [coverNumber_eq hK fun K' hK' => ?_, card_singleton]
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a, ha, -⟩ := mem_biUnion.mp (hK' (mem_univ i))
  exact card_pos.mpr ⟨a, ha⟩

/-- **With an empowered influencer one cheating worker suffices** when a worker must submit:
the influencer and one worker cover every part. -/
theorem workerCoverNumber_empowered [Nonempty ι] :
    workerCoverNumber (univ : Finset ι) empoweredAccess empoweredWorkers = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hK : Covers (univ : Finset ι) empoweredAccess {none, some i} := by
    intro p _
    exact mem_biUnion.mpr ⟨none, by simp, by simp [empoweredAccess]⟩
  have hW : ({none, some i} ∩ empoweredWorkers : Finset (Option ι)) = {some i} := by
    ext a
    cases a <;> simp [empoweredWorkers, eq_comm]
  rw [workerCoverNumber_eq hK (by rw [hW]; simp) fun K' hne _ => by
    rw [hW, card_singleton]; exact card_pos.mpr hne, hW, card_singleton]

end OnePart

/-! ### Two checked values with two workers -/

/-- Three agents and two checked values: agent 0 reads value 0, agent 1 reads value 1, and
agent 2 reads neither. Agents 0 and 1 play the two workers that hold the checked values. -/
def twoValuesAccess : Fin 3 → Finset (Fin 2) :=
  ![{0}, {1}, ∅]

/-- **Two values held by different workers give `q* = 2`.** -/
theorem coverNumber_twoValues : coverNumber (univ : Finset (Fin 2)) twoValuesAccess = 2 := by
  have hK : Covers (univ : Finset (Fin 2)) twoValuesAccess {0, 1} := by decide
  have hmin : ∀ K' : Finset (Fin 3), Covers (univ : Finset (Fin 2)) twoValuesAccess K' →
      2 ≤ K'.card := by decide
  rw [coverNumber_eq hK fun K' hK' => (hmin K' hK'), card_pair (by decide)]

/-! ### Sanity: a jigsaw run from `Examples.lean` -/

/-- **Sanity for `collaborationConstraint_of_jigsaw`.** Take the run `Examples.soloMotion`
under the jigsaw labels `Examples.jigsawLabels` (agent 1 reads and uses agent 0's part). Both
workers cheat, each reads one part, the submission holds both parts and the run passes.
Every jigsaw hypothesis holds, and the derived threshold is `q* = 2`, the threshold the
draft assumes. -/
theorem jigsaw_sanity :
    JigsawRun (univ : Finset (Fin 2)) (fun i => {i}) true univ
        (cheatingAgents Examples.jigsawLabels Examples.soloMotion) ∧
      coverNumber (univ : Finset (Fin 2)) (fun i => {i}) = 2 ∧
      CollaborationConstraint Examples.jigsawLabels 2 true Examples.soloMotion := by
  have hJ : JigsawRun (univ : Finset (Fin 2)) (fun i => {i}) true univ
      (cheatingAgents Examples.jigsawLabels Examples.soloMotion) :=
    ⟨fun _ => subset_rfl, fun p _ _ => ⟨p, by decide +revert, mem_singleton_self p⟩⟩
  have hq : coverNumber (univ : Finset (Fin 2)) (fun i => {i}) = 2 := by
    rw [coverNumber_onePart, Fintype.card_fin]
  refine ⟨hJ, hq, ?_⟩
  have h := collaborationConstraint_of_jigsaw Examples.jigsawLabels hJ
  rwa [hq] at h

/-- **Sanity for `workerCoverNumber_le_of_jigsaw`.** In the same run both agents are workers and
a cheating worker submits. The hypotheses hold, and the bound `2 ≤ 2` is attained. -/
theorem jigsaw_worker_sanity :
    (cheatingAgents Examples.jigsawLabels Examples.soloMotion ∩ univ).Nonempty ∧
      workerCoverNumber (univ : Finset (Fin 2)) (fun i => {i}) univ ≤
        (cheatingAgents Examples.jigsawLabels Examples.soloMotion ∩ univ).card ∧
      workerCoverNumber (univ : Finset (Fin 2)) (fun i => {i}) univ = 2 ∧
      (cheatingAgents Examples.jigsawLabels Examples.soloMotion ∩ univ).card = 2 := by
  have hne : (cheatingAgents Examples.jigsawLabels Examples.soloMotion ∩ univ).Nonempty := by
    decide
  refine ⟨hne, workerCoverNumber_le_of_jigsaw jigsaw_sanity.1 rfl hne, ?_, by decide⟩
  rw [workerCoverNumber_onePart, Fintype.card_fin]

end LeanInterp.SwarmCollusion
