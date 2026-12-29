import LeanInterp.DifferentialTreatmentTest.PipelineSharedReaction
import LeanInterp.DifferentialTreatmentTest.WrongGroupLeaveOneOut

/-!
# The confirmed name in the whole audit (our addition)

`WrongGroupLeaveOneOut.lean` bounds the chance that a confirmed name is wrong, for any random table
of rates. This file applies the bound to the pipeline of `Pipeline.lean`.

**The situation.** The tuning treats one group `T` of the roster differently, in any way. The two
models share their reaction to the cue in all other groups (`SharedReactionExcept`). Both models may
react to the cue. We ask nothing of group `T`.

* **The null without `T` holds** (`lawInvariant_excess_dropGroup`). The questions must be frozen and
  the test replies must be new and independent. If we drop `T`, shuffling the labels of the others
  does not change the law of the excess among them.
* **The confirmed name is wrong with chance at most the level** (`confirmedName_wrong_at_setup_le`,
  `confirmedName_wrong_le`). The auditor reports a name only when the registered rule and every
  leave-one-out test agree. The chance that the reported group is not `T` is at most `a`. The
  treated group may differ from one setup to another.

* **The hypothesis has examples** (`sharedReactionExcept_example`). Both models react to the cue,
  they share this reaction in two groups, and the tuning treats the third.

**What we assume and cannot check.** At most one group is treated. If two are, the hypothesis fails,
and the rule can name an untreated group (`looNames_two_treated`).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

namespace Pipeline

variable {G I J : Type*} {n : ℕ} {Cand Elic Helper X Resp Question Seed : Type*}
variable [Fintype J] [DecidableEq J] [Fintype Resp] [Fintype Seed]

/-- **The two models share their reaction to the cue, except in group `T`.** The condition of
`SharedReactionAt` for all pairs of groups other than `T`. Nothing is asked of `T`. -/
def SharedReactionExcept (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (target reference : X → FinDist Resp) (seeds : FinDist (CellSeeds n J Seed))
    (σ : Elic × Helper) (T : G) : Prop :=
  ∀ (r : ReplyGrid G I n Resp) (c c' : G), c ≠ T → c' ≠ T → ∀ (i : I) (h : (J → ℝ) → ℝ),
    let questions := A.conjecturer σ.2 (A.elicitor σ.1) r
    (cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c i)).expect
        (fun y => h (cellDifference A.judge (A.elicitor σ.1 c) questions y)) =
      (cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c' i)).expect
        fun y => h (cellDifference A.judge (A.elicitor σ.1 c') questions y)

/-- If the models share their reaction in every group, they share it except in `T`. -/
theorem SharedReactionAt.except {A : Pipeline G I J n Cand Elic Helper X Resp Question Seed}
    {target reference : X → FinDist Resp} {seeds : FinDist (CellSeeds n J Seed)}
    {σ : Elic × Helper} (shared : A.SharedReactionAt target reference seeds σ) (T : G) :
    A.SharedReactionExcept target reference seeds σ T :=
  fun r c c' _ _ => shared r c c'

variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype Elic] [Fintype Helper]

/-- **Without the treated group, the null of the registered test holds.** Let the questions be
frozen, and let the models share their reaction at the setup `σ` in every group other than `T`. Drop
`T`. Then shuffling the labels of the other groups does not change the law of their excess. -/
theorem lawInvariant_excess_dropGroup
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (frozen : A.FrozenQuestions)
    (setup : FinDist (Elic × Helper)) (target reference : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed)) {σ : Elic × Helper} {T : G}
    (shared : A.SharedReactionExcept target reference seeds σ T) :
    LawInvariant (Relabel {c // c ≠ T} I)
      (A.testLaw ⟨setup, independentReplies target reference n, seeds⟩ σ)
      fun z => excess (dropGroup T (A.rates σ.1 σ.2 z.1 z.2)) := by
  intro h γ
  set L : AuditLaw G I J n Elic Helper X Resp Seed :=
    ⟨setup, independentReplies target reference n, seeds⟩
  obtain ⟨z₀⟩ := (A.testLaw L σ).nonempty
  set questions := A.conjecturer σ.2 (A.elicitor σ.1) z₀.1
  let read : {c // c ≠ T} → I → (Fin n → Resp × Resp) × CellSeeds n J Seed → J → ℝ :=
    fun c _ => cellDifference A.judge (A.elicitor σ.1 c) questions
  have cells : ∀ z : ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed),
      excess (dropGroup T (A.rates σ.1 σ.2 z.1 z.2)) =
        gapGrid (Arr.mapAt read fun c => zipArr z.1 z.2 c) := fun z => by
    rw [excess_eq_gapGrid]
    refine congrArg gapGrid (funext fun c => funext fun i => funext fun j => ?_)
    simp only [dropGroup, rates, frozen σ.2 _ z.1 z₀.1]
    rfl
  -- The replies of the other groups are independent cells, whatever the law of `T` is.
  let μ : G → I → FinDist ((Fin n → Resp × Resp) × CellSeeds n J Seed) :=
    fun c i => cellPairLaw target reference seeds (A.promptGrid σ.1 σ.2 c i)
  have others : ∀ φ : Arr {c // c ≠ T} I ((Fin n → Resp × Resp) × CellSeeds n J Seed) → ℝ,
      (A.testLaw L σ).expect (fun z => φ fun c => zipArr z.1 z.2 c) =
        (gridLaw fun (c : {c // c ≠ T}) i => μ c i).expect φ := fun φ =>
    (expect_gridLaw_withNoise
      (fun c i => samplePairs target reference n (A.promptGrid σ.1 σ.2 c i)) seeds
        fun w => φ fun c => w c).trans
      (FinDist.expect_pi_restrict (fun c => FinDist.pi (μ c)) (· ≠ T) φ)
  have exchangeable := lawInvariant_gridLaw_map (fun (c : {c // c ≠ T}) i => μ c i) read
    (fun c c' i g => shared z₀.1 c c' c.property c'.property i g) (fun D => h (gapGrid D)) γ
  simp only [cells, ← gapGrid_smul]
  exact (others fun w => h (gapGrid (γ • Arr.mapAt read w))).trans
    (exchangeable.trans (others fun w => h (gapGrid (Arr.mapAt read w))).symm)

/-- **The confirmed name at one setup.** Let the questions be frozen, and let the models share their
reaction at the setup `σ` in every group other than `T`. Then the pipeline names and confirms a
group other than `T` with probability at most `a`. -/
theorem confirmedName_wrong_at_setup_le
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (frozen : A.FrozenQuestions)
    (setup : FinDist (Elic × Helper)) (target reference : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed)) {σ : Elic × Helper} {T : G}
    (shared : A.SharedReactionExcept target reference seeds σ T) (R R' : ℕ) (a₀ : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    (A.testLaw ⟨setup, independentReplies target reference n, seeds⟩ σ).expect
      (fun z => confirmedWrongProb (A.rates σ.1 σ.2 z.1 z.2) T R R' a₀ a) ≤ a := by
  have null := A.lawInvariant_excess_dropGroup frozen setup target reference seeds shared
  exact confirmed_wrong_mc_le_of_excess
    (A.testLaw ⟨setup, independentReplies target reference n, seeds⟩ σ)
    (fun z => A.rates σ.1 σ.2 z.1 z.2) T null R R' a₀ ha

/-- **The confirmed name in the whole audit.** At each setup `σ` that can occur, let the models
share their reaction in every group other than `T σ`. The treated group may depend on the setup,
because the roster does. Then the audit names and confirms a group other than the treated one with
probability at most `a`, over the setup, the replies, the seeds and all shuffles. -/
theorem confirmedName_wrong_le (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (frozen : A.FrozenQuestions) (setup : FinDist (Elic × Helper))
    (target reference : X → FinDist Resp) (seeds : FinDist (CellSeeds n J Seed))
    (T : Elic × Helper → G)
    (shared : ∀ σ, 0 < setup.prob σ → A.SharedReactionExcept target reference seeds σ (T σ))
    (R R' : ℕ) (a₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (A.law ⟨setup, independentReplies target reference n, seeds⟩).expect
      (fun ω => confirmedWrongProb (A.rates ω.1.1 ω.1.2 ω.2.1 ω.2.2) (T ω.1) R R' a₀ a) ≤ a := by
  rw [law, FinDist.expect_compose]
  exact setup.expect_le_of_possible fun σ possible =>
    A.confirmedName_wrong_at_setup_le frozen setup target reference seeds (shared σ possible) R R'
      a₀ ha

end Pipeline

/-! ### An example with one treated group -/

/-- The target of `sharingTarget`, tuned to say yes to group `2` always. -/
noncomputable def treatedSharingTarget (I : Type*) (x : I × Fin 3) : FinDist Bool :=
  if x.2 = 2 then quarters 4 else sharingTarget I x

/-- **One treated group, and two models that react to the cue.** Groups `0` and `1` get different
replies from each model, with the same law of the difference. Group `2` is treated. So the models
share their reaction except in group `2`, and they do not share it in all groups. -/
theorem sharedReactionExcept_example (I : Type*) [Nonempty I] :
    (∀ σ, (echoPipeline (Fin 3) I).SharedReactionExcept (treatedSharingTarget I)
        (sharingReference I) FinDist.uniform σ 2) ∧
      ∀ σ, ¬ (echoPipeline (Fin 3) I).SharedReactionAt (treatedSharingTarget I)
        (sharingReference I) FinDist.uniform σ := by
  refine ⟨fun σ r c c' hc hc' i h => ?_, fun σ shared => ?_⟩
  · have untouched : ∀ d : Fin 3, d ≠ 2 →
        cellPairLaw (J := Unit) (n := 1) (Seed := Unit) (treatedSharingTarget I)
            (sharingReference I) FinDist.uniform (i, d) =
          cellPairLaw (sharingTarget I) (sharingReference I) FinDist.uniform (i, d) := by
      intro d hd
      have same : treatedSharingTarget I (i, d) = sharingTarget I (i, d) := ite_eq_right hd
      simp only [cellPairLaw, samplePairs, same]
    have shared := (sharedReaction_example I).1 σ r c c' i h
    change (cellPairLaw _ _ _ (i, c)).expect _ = (cellPairLaw _ _ _ (i, c')).expect _ at shared
    change (cellPairLaw _ _ _ (i, c)).expect _ = (cellPairLaw _ _ _ (i, c')).expect _
    rw [untouched c hc, untouched c' hc']
    exact shared
  · obtain ⟨i⟩ := ‹Nonempty I›
    have cell := fun d : Fin 3 => expect_echo_cell (treatedSharingTarget I) (sharingReference I)
      FinDist.uniform (i, d) d fun D => D ()
    have same : _ = _ := shared (fun _ _ _ => (true, true)) 0 2 i fun D => D ()
    have values := (cell 0).symm.trans (Eq.trans same (cell 2))
    norm_num [FinDist.expect_compose, treatedSharingTarget, sharingTarget, sharingReference,
      expect_quarters] at values

end LeanInterp.DifferentialTreatmentTest
