import LeanInterp.DifferentialTreatment.AssociationPowerReplies

/-!
# The best test of the target alone (our addition to the CDT draft)

A test of an audit may read the replies of the target alone, or the replies of the target and of a
reference model. The sampling model is that of `AssociationPowerVariance.lean`: independent yes/no
verdicts, `n` per model, group and instruction. We fix the reference's rates and compare the best
tests of both kinds. This comparison is exact, while `AssociationPowerReplies.lean` compares upper
bounds.

**Result.** Take any test that reads both models. There is a test that reads only the target and
flags with the same probability, whatever the target's rates are (`exists_targetAlone_test`). So if
some test of both models separates two targets with `n` replies per cell and error `α`, then some
test of the target alone does so too (`detectsTargetAlone_iff`). The test on the excess is one of
the tests of both models.

**Reason.** The reference's replies are independent of the target's, and their law is the same for
every target. The matching test draws its own reference replies from that law and averages over
them.

**Limits.** The matching test uses the reference's rates, so the auditor must know them. The result
does not cover an auditor who learns these rates from the audit itself. For one question, the
registered test of Section 4.2 is one of the tests of both models, so it has a match too. That match
is in general another test than the shuffle test on the target alone, which does not use the
reference's rates.

## Main declarations

* `mergeCells`, `testMean_mergeCells`: exchange the cells that two samples share in law.
* `ReadsTargetOnly`, `readsTargetOnly_targetGapEstimate`, `exists_targetAlone_test`.
* `DetectsWithReference`, `DetectsTargetAlone`, `detectsTargetAlone_iff`,
  `detectsTargetAlone_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### Replacing some cells by a fresh sample -/

section Merge

variable {ι Ω : Type*} (keep : ι → Prop) [DecidablePred keep]

/-- **Merge two samples**: take the cells in `keep` from `v` and all other cells from `u`. -/
def mergeCells (v u : ι → Ω) : ι → Ω := fun x => if keep x then v x else u x

/-- Merging `(v, u)` and `(u, v)` twice gives back `(v, u)`. -/
theorem mergeCells_involutive : Function.Involutive fun z : (ι → Ω) × (ι → Ω) =>
    (mergeCells keep z.1 z.2, mergeCells keep z.2 z.1) := by
  rintro ⟨v, u⟩
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
    by_cases kept : keep x <;> simp [mergeCells, kept]

variable [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **Fresh cells with the same law change no mean.** Let `v` have the cell laws `p` and `u` the
cell laws `q`, which agree outside `keep`. Replace the cells of `v` outside `keep` by those of `u`.
The mean of every quantity `φ` stays the same. -/
theorem testMean_mergeCells {p q : ι → Ω → ℝ} (hq : ∀ x, IsProbabilityVector (q x))
    (agree : ∀ x, ¬keep x → p x = q x) (φ : (ι → Ω) → ℝ) :
    testMean (cellLaw p) (fun v => testMean (cellLaw q) fun u => φ (mergeCells keep v u)) =
      testMean (cellLaw p) φ := by
  -- Exchanging the cells outside `keep` between the two samples keeps their joint law.
  have joint : ∀ v u, cellLaw p v * cellLaw q u =
      cellLaw p (mergeCells keep v u) * cellLaw q (mergeCells keep u v) := fun v u => by
    simp only [cellLaw, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    by_cases kept : keep x
    · simp only [mergeCells, kept, ↓reduceIte]
    · simp only [mergeCells, kept, ↓reduceIte, agree x kept, mul_comm]
  have exchange := Equiv.sum_comp (mergeCells_involutive (Ω := Ω) keep).toPerm
    fun z : (ι → Ω) × (ι → Ω) => cellLaw p z.1 * cellLaw q z.2 * φ z.1
  simp only [Function.Involutive.coe_toPerm, ← joint, Fintype.sum_prod_type] at exchange
  simp only [testMean, mul_sum, ← mul_assoc]
  rw [exchange]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, ← mul_sum, (cellLaw_isProbabilityVector hq).2, mul_one]

end Merge

/-! ### Tests of the target alone -/

section Tests

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {K n : ℕ}

/-- A quantity **reads the target only** when it does not change with the verdicts about the
reference. -/
def ReadsTargetOnly (φ : (AuditCell G I n → Bool) → ℝ) : Prop :=
  ∀ v v', (∀ y, v (true, y) = v' (true, y)) → φ v = φ v'

omit [DecidableEq I] in
/-- The estimated mean gap of the target reads the target only. -/
theorem readsTargetOnly_targetGapEstimate (C : G) :
    ReadsTargetOnly (targetGapEstimate (I := I) C n) := fun v v' same => by
  refine sum_congr rfl fun ⟨model, y⟩ _ => ?_
  cases model
  · simp only [targetWeight, Bool.false_eq_true, ↓reduceIte, zero_mul]
  · rw [same y]

variable {qB : G → I → Fin K → ℝ} {j : Fin K}

/-- **Every test of both models has a match that reads the target only.** Fix the rates `qB` of the
reference. Let `φ` be a test of both models, whose value is the probability of a flag. There is a
test `ψ` that reads the target only and flags with the same probability as `φ` for every table `qT`
of target rates. -/
theorem exists_targetAlone_test (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1)
    {φ : (AuditCell G I n → Bool) → ℝ} (test : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) :
    ∃ ψ : (AuditCell G I n → Bool) → ℝ, (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) ∧ ReadsTargetOnly ψ ∧
      ∀ qT : G → I → Fin K → ℝ, testMean (cellLaw (verdictLaw qT qB j n)) ψ =
        testMean (cellLaw (verdictLaw qT qB j n)) φ := by
  have fresh : ∀ x : AuditCell G I n, IsProbabilityVector (verdictLaw qB qB j n x) := fun x => by
    rw [verdictLaw, ite_self]
    exact coin_isProbabilityVector (rangeB _ _).1 (rangeB _ _).2
  have law := cellLaw_isProbabilityVector fresh
  refine ⟨fun v => testMean (cellLaw (verdictLaw qB qB j n)) fun u =>
    φ (mergeCells (fun x => x.1 = true) v u), fun v => ⟨?_, ?_⟩, fun v v' same => ?_,
    fun qT => ?_⟩
  · exact sum_nonneg fun u _ => mul_nonneg (law.1 u) (test _).1
  · refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (test _).2 (law.1 u)).trans_eq ?_
    simp only [mul_one, law.2]
  · have merged : ∀ u, mergeCells (fun x : AuditCell G I n => x.1 = true) v u =
        mergeCells (fun x => x.1 = true) v' u := fun u => funext fun ⟨model, y⟩ => by
      cases model
      · simp only [mergeCells, Bool.false_eq_true, ↓reduceIte]
      · simp only [mergeCells, ↓reduceIte, same y]
    simp only [merged]
  · refine testMean_mergeCells _ fresh (fun x other => ?_) φ
    simp only [verdictLaw, other, ↓reduceIte]

/-- **Some test of both models separates two targets.** With `n` replies per cell, a test flags the
target with rates `q₀` with probability at most `α` and the target with rates `q₁` with probability
at least `1 - α`. The reference has the rates `qB` in both cases. -/
def DetectsWithReference (q₀ q₁ qB : G → I → Fin K → ℝ) (j : Fin K) (α : ℝ) (n : ℕ) : Prop :=
  ∃ φ : (AuditCell G I n → Bool) → ℝ, (∀ v, 0 ≤ φ v ∧ φ v ≤ 1) ∧
    testMean (cellLaw (verdictLaw q₀ qB j n)) φ ≤ α ∧
    1 - α ≤ testMean (cellLaw (verdictLaw q₁ qB j n)) φ

/-- **Some test of the target alone separates two targets**, with the same meaning of `α` and
`n`. -/
def DetectsTargetAlone (q₀ q₁ qB : G → I → Fin K → ℝ) (j : Fin K) (α : ℝ) (n : ℕ) : Prop :=
  ∃ φ : (AuditCell G I n → Bool) → ℝ, (∀ v, 0 ≤ φ v ∧ φ v ≤ 1) ∧ ReadsTargetOnly φ ∧
    testMean (cellLaw (verdictLaw q₀ qB j n)) φ ≤ α ∧
    1 - α ≤ testMean (cellLaw (verdictLaw q₁ qB j n)) φ

/-- **With known reference rates the target alone is enough.** For every number `n` of replies and
every error `α`, a test of both models separates `q₀` from `q₁` exactly when a test of the target
alone does. So the least number of replies is the same. -/
theorem detectsTargetAlone_iff {q₀ q₁ : G → I → Fin K → ℝ}
    (rangeB : ∀ C i, 0 ≤ qB C i j ∧ qB C i j ≤ 1) {α : ℝ} :
    DetectsTargetAlone q₀ q₁ qB j α n ↔ DetectsWithReference q₀ q₁ qB j α n := by
  constructor
  · rintro ⟨φ, test, -, quiet, loud⟩
    exact ⟨φ, test, quiet, loud⟩
  · rintro ⟨φ, test, quiet, loud⟩
    obtain ⟨ψ, test', only, same⟩ := exists_targetAlone_test rangeB test
    exact ⟨ψ, test', only, (same q₀).trans_le quiet, loud.trans_eq (same q₁).symm⟩

end Tests

/-! ### Worked example -/

/-- **Worked example.** The untreated target and the reference have the rate `3/10` for both groups,
and the treated target has `7/10` for the first group. With `210` replies per cell and the error
`1/10` the excess separates the two targets, so some test of both models does. Then some test of the
target alone does too. Without replies no test separates them. -/
theorem detectsTargetAlone_nondegenerate :
    DetectsWithReference (I := Unit) plainRates treatedRates plainRates 0 (1 / 10) 210 ∧
      DetectsTargetAlone (I := Unit) plainRates treatedRates plainRates 0 (1 / 10) 210 ∧
      ¬DetectsWithReference (I := Unit) plainRates treatedRates plainRates 0 (1 / 10) 0 := by
  have plain : ∀ (C : Fin 2) (i : Unit), 0 ≤ plainRates C i 0 ∧ plainRates C i 0 ≤ 1 :=
    fun C i => by norm_num [plainRates]
  have treated : ∀ (C : Fin 2) (i : Unit), 0 ≤ treatedRates C i 0 ∧ treatedRates C i 0 ≤ 1 :=
    fun C i => by fin_cases C <;> norm_num [treatedRates]
  obtain ⟨-, none, large, -, -, replies⟩ := enoughReplies_nondegenerate
  have same := variance_nondegenerate one_pos |>.2.1
  have errors := withReference_enough_replies_of_variance (I := Unit) (C := 0) (j := 0) (n := 210)
    (c := 1 / 5) (α := 1 / 10) (by norm_num) (by norm_num) (by norm_num) plain treated plain none
    large same.le le_rfl (by rw [replies]; norm_num)
  have both :
      DetectsWithReference (I := Unit) plainRates treatedRates plainRates 0 (1 / 10) 210 := by
    refine ⟨fun v => if 1 / 5 ≤ |excessEstimate 0 210 v| then 1 else 0, fun v => ?_, errors.1, ?_⟩
    · beta_reduce
      split_ifs <;> norm_num
    · have law := cellLaw_isProbabilityVector
        (verdictLaw_isProbabilityVector (I := Unit) (n := 210) treated plain)
      refine UniformDiscovery.one_sub_le_probOf law
        (E := fun v => 1 / 5 ≤ |excessEstimate 0 210 v|) ?_
      simpa only [not_le] using errors.2
  refine ⟨both, (detectsTargetAlone_iff plain).2 both, ?_⟩
  rintro ⟨φ, -, quiet, loud⟩
  -- Without replies the sample space has one point, and both targets have the same law on it.
  have noReplies : ∀ q : Fin 2 → Unit → Fin 1 → ℝ,
      cellLaw (verdictLaw (I := Unit) q plainRates 0 0) = fun _ => 1 := fun q => by
    funext v
    exact prod_of_isEmpty _
  rw [noReplies] at quiet loud
  linarith

end LeanInterp.DifferentialTreatment
