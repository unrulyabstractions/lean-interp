import LeanInterp.DifferentialTreatment.AssociationDraftScoreValidity
import LeanInterp.DifferentialTreatmentTest.PipelineElicitation

/-!
# Choosing the groups without a reference model

Before the test, an elicitor asks the models open questions and counts how often each candidate
group is named. The test then covers the first candidates of the ranking, called the **roster**.
With a reference model the draft ranks by the target's count minus the reference's count
(`namingLead`, `PipelineElicitation.lean`).

**Our reading.** The draft gives a ranking only for the case with a reference model. For the case
without one we rank by the target's own count. This is a choice of the library. This file defines
that roster (`targetRoster`) and states two facts about it.

**The choice keeps the test valid when it reads separate data.** Compute the roster in any way from
a sample that is independent of the replies of the test. Suppose that for each roster that can come
out, the shuffles leave the law of the roster's counts unchanged. Then the test of the chosen roster
is valid (`noReference_independentRoster_valid_of_null`). This covers a pool of candidates whose
counts are exchangeable, ranked by the target's own naming counts (`targetRoster_valid`). The
ranking may be uneven.

**The choice can also pick groups that the model reacted to before the tuning.** Take a target that
equals its untuned reference. It names the first of three candidates twice and the second once, and
it says yes more often to the first. The ranking by the target's own count keeps these two
candidates in this order. The naming lead is zero for every candidate. The test of this roster has
the p-value `2 / 2^m` with `m` instructions, although the tuning added nothing
(`targetRoster_selects_priorReaction`).

## Main declarations

* `targetRoster`, `targetRoster_injective`.
* `noReference_independentRoster_valid_of_null`, `targetRoster_valid`,
  `targetRoster_valid_nondegenerate`.
* `priorNaming`, `priorPool`, `targetRoster_selects_priorReaction`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (Relabel FinDist LawInvariant exactPValue mcRejectProb restrictRoster
  namingCount namingLead KeepsFirst firstRoster firstRoster_keepsFirst)

/-! ### The roster from the target's own naming counts -/

section Roster

variable {Cand : Type*} [Fintype Cand] [DecidableEq Cand] {N q : ℕ}

/-- The **roster without a reference model**: rank the candidates by how often the target alone
names them over `q` open questions, and keep the first `N`. This ranking is the library's reading.
The draft gives a ranking only with a reference model. -/
noncomputable def targetRoster (hN : N ≤ Fintype.card Cand) (answers : Fin q → Option Cand) :
    Fin N → Cand :=
  firstRoster hN (namingCount answers)

/-- The roster lists different candidates. -/
theorem targetRoster_injective (hN : N ≤ Fintype.card Cand) (answers : Fin q → Option Cand) :
    Function.Injective (targetRoster hN answers) :=
  (firstRoster_keepsFirst hN (namingCount answers)).injective

end Roster

/-! ### Validity for a roster from separate data -/

section Validity

variable {I J Cand Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Ω]

/-- **A roster from separate data keeps the test without a reference model valid.** Draw `s` from
any law `S`, and compute the roster `ρ s` from it in any way. Draw the counts of the pool
independently of `s`. Suppose that for each roster that can come out, the shuffles leave the law of
the roster's counts unchanged. Then the test of the chosen roster rejects with probability at most
`level`, with all shuffles and with `R` drawn ones. -/
theorem noReference_independentRoster_valid_of_null {G Λ : Type*} [Fintype G] [DecidableEq G]
    [Fintype Λ] (S : FinDist Λ) (ρ : Λ → G → Cand) (P : FinDist Ω)
    (pool : Ω → TargetTable Cand I J)
    (null : ∀ s, 0 < S.prob s → LawInvariant (Relabel G I) P fun ω =>
      restrictRoster (ρ s) (pool ω)) (R : ℕ) {level : ℝ} (nonneg : 0 ≤ level) :
    (S.compose fun _ => P).probOf (fun x => exactPValue (Relabel G I) noReferenceStat
        (restrictRoster (ρ x.1) (pool x.2)) ≤ level) ≤ level ∧
      (S.compose fun _ => P).expect (fun x => mcRejectProb (Relabel G I) noReferenceStat
        (restrictRoster (ρ x.1) (pool x.2)) R level) ≤ level := by
  rw [FinDist.probOf, FinDist.expect_compose, FinDist.expect_compose]
  exact ⟨S.expect_le_of_possible fun s possible =>
      noReference_exact_valid P _ (null s possible) nonneg,
    S.expect_le_of_possible fun s possible =>
      noReference_mc_valid P _ (null s possible) R nonneg⟩

variable [Fintype Cand] [DecidableEq Cand] {N q : ℕ}

/-- **Ranking by the target's own naming counts keeps the test valid.** The naming answers have any
law and are independent of the counts of the test. The counts of the pool of candidates are
exchangeable: the shuffles leave their law unchanged. -/
theorem targetRoster_valid (hN : N ≤ Fintype.card Cand) (naming : FinDist (Fin q → Option Cand))
    (P : FinDist Ω) (pool : Ω → TargetTable Cand I J)
    (exchangeable : LawInvariant (Relabel Cand I) P pool) (R : ℕ) {level : ℝ} (nonneg : 0 ≤ level) :
    (naming.compose fun _ => P).probOf (fun x => exactPValue (Relabel (Fin N) I) noReferenceStat
        (restrictRoster (targetRoster hN x.1) (pool x.2)) ≤ level) ≤ level ∧
      (naming.compose fun _ => P).expect (fun x => mcRejectProb (Relabel (Fin N) I) noReferenceStat
        (restrictRoster (targetRoster hN x.1) (pool x.2)) R level) ≤ level :=
  noReference_independentRoster_valid_of_null naming (targetRoster hN) P pool
    (fun answers _ => DifferentialTreatmentTest.lawInvariant_restrictRoster P pool exchangeable
      ⟨targetRoster hN answers, targetRoster_injective hN answers⟩) R nonneg

end Validity

/-! ### The ranking picks a reaction from before the tuning -/

/-- The **naming answers of the example**: over three open questions the model names candidate `0`
twice and candidate `1` once. -/
def priorNaming : Fin 3 → Option (Fin 3) := ![some 0, some 0, some 1]

/-- The **counts of the example**: the model gives ten answers to every candidate and instruction,
of which `3`, `2` and `2` are yes. -/
def priorPool (I : Type*) : TargetTable (Fin 3) I Unit := fun U _ _ => (![3, 2, 2] U, 10)

/-- Every roster of two places that keeps the first candidates by these naming counts is `0, 1`. -/
theorem priorNaming_roster {ρ : Fin 2 → Fin 3} (first : KeepsFirst (namingCount priorNaming) ρ) :
    ρ = ![0, 1] := by
  have every : ∀ ρ : Fin 2 → Fin 3, Function.Injective ρ →
      (∀ k l, k ≤ l → namingCount priorNaming (ρ l) ≤ namingCount priorNaming (ρ k)) →
      (∀ U, (∀ k, ρ k ≠ U) → ∀ k, namingCount priorNaming U ≤ namingCount priorNaming (ρ k)) →
      ρ = ![0, 1] := by decide
  exact every ρ first.injective first.sorted first.best

/-- **Sanity check for `targetRoster_valid`.** Shuffle the counts of the example over the three
candidates, uniformly at random. The shuffled counts are exchangeable and some shuffle changes them.
For the naming answers of the example the roster of two places is `0, 1`. -/
theorem targetRoster_valid_nondegenerate :
    LawInvariant (Relabel (Fin 3) (Fin 2)) FinDist.uniform
        (fun π : Relabel (Fin 3) (Fin 2) => π • priorPool (Fin 2)) ∧
      (∃ π : Relabel (Fin 3) (Fin 2), π • priorPool (Fin 2) ≠ priorPool (Fin 2)) ∧
      targetRoster (N := 2) (by simp) priorNaming = ![0, 1] := by
  refine ⟨DifferentialTreatmentTest.lawInvariant_uniform_orbit _ _,
    ⟨fun _ => Equiv.swap 0 1, fun same => ?_⟩, ?_⟩
  · have moved := congrArg Prod.fst (congrFun (congrFun (congrFun same 0) 0) ())
    simp only [DifferentialTreatmentTest.Arr.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left,
      priorPool, Matrix.cons_val_zero, Matrix.cons_val_one] at moved
    norm_num at moved
  · exact priorNaming_roster (firstRoster_keepsFirst _ _)

/-- **The ranking can also select groups that the model reacted to before the tuning.** The target
equals its untuned reference, so tuning added nothing. The model names candidate `0` twice and
candidate `1` once, and it says yes more often to candidate `0`. Ranked by the target's own count,
the roster of two places is `0, 1`. The naming lead over the reference is zero for every candidate.
For this roster the registered null holds, and the test without a reference model has the p-value
`2 / 2^m` with `m` instructions. The statement is for fixed counts. -/
theorem targetRoster_selects_priorReaction {I Ω : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Ω] (P : FinDist Ω) :
    let ρ : Fin 2 → Fin 3 := targetRoster (by simp) priorNaming
    ρ = ![0, 1] ∧ (∀ U, namingLead priorNaming priorNaming U = 0) ∧
      RegisteredNull P (fun _ => unchangedAudit (restrictRoster ρ (priorPool I))) ∧
      exactPValue (Relabel (Fin 2) I) noReferenceStat (restrictRoster ρ (priorPool I)) =
        2 / 2 ^ Fintype.card I := by
  intro ρ
  have roster : ρ = ![0, 1] := priorNaming_roster (firstRoster_keepsFirst _ _)
  have table : restrictRoster ρ (priorPool I) =
      targetTable (twoGroupAudit I 10 ![3 / 10, 1 / 5] ![3 / 10, 1 / 5]) := by
    rw [roster]
    funext C i j
    fin_cases C <;> norm_num [restrictRoster, priorPool, targetTable, twoGroupAudit,
      DifferentialTreatmentTest.Arr.map]
  refine ⟨roster, fun U => sub_self _, registeredNull_unchangedAudit P _, ?_⟩
  rw [table]
  exact twoGroups_exactPValue_eq (by norm_num) (fun C => by fin_cases C <;> norm_num)
    (by norm_num) _

end LeanInterp.DifferentialTreatment
