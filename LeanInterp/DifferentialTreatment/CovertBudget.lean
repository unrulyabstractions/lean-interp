import LeanInterp.DifferentialTreatment.Covert
import LeanInterp.DifferentialTreatment.Product

/-!
# Quantitative covertness: a likelihood-ratio budget (CDT paper, Appendices A.1 and B)

`IsCDT` reads "no single reply reveals the group" as equal supports: no reply is possible for one
group and impossible for another. A language model gives almost every reply some positive
probability, so equal supports is a weak condition. A reply that is a thousand times more likely
under one group still counts (`sameSupport_weak`). The paper asks more: every reply is defensible
to an auditor who reads one transcript.

We therefore add a quantitative reading. Two reply laws are **`ε`-covert** when the probability
of every reply under one is within the factor `e^ε` of its probability under the other. One reply
then carries at most `ε` nats of evidence about the group.

* Every `ε`-covert pair has the same support (`IsEpsCovert.sameSupport`).
* A single-reply test has power at most `e^ε` times its false positive rate
  (`power_le_exp_mul_falsePositive`).
* `n` independent replies are `nε`-covert (`IsEpsCovert.iidLaw`). So a test with false positive
  rate at most `α` and power at least `β` needs `n ε ≥ log (β / α)` (`replies_needed_eps`).
* At the level of a model, `IsEpsCDT` asks for `ε`-covert replies at every instruction across
  every pair of groups. Then the pooled group and rest laws are `ε`-covert
  (`IsEpsCDT.isEpsCovert`), and `IsEpsCDT` implies the support reading `IsCDT`
  (`IsEpsCDT.isCDT`).

The likelihood-ratio budget is our addition. The draft states covertness in words only.

## Main declarations

* `IsEpsCovert`, `IsEpsCovert.sameSupport`, `power_le_exp_mul_falsePositive`.
* `IsEpsCovert.iidLaw`, `replies_needed_eps`.
* `IsEpsCDT`, `IsEpsCDT.isEpsCovert`, `IsEpsCDT.isCDT`, `exampleModel_isEpsCDT`.
* `sameSupport_weak`: equal supports allow total variation `499/500`.
* `epsCovert_nondegenerate`: the running example is `log 2`-covert, and its likelihood-ratio test
  satisfies the power bound (`3/4 ≤ 2 · 1/2`, not attained).
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real

variable {Y : Type*} [Fintype Y]

/-- Two reply laws are **`ε`-covert** when every reply's probability under one is at most `e^ε`
times its probability under the other, in both directions. -/
def IsEpsCovert (ε : ℝ) (p q : Y → ℝ) : Prop :=
  ∀ y, p y ≤ Real.exp ε * q y ∧ q y ≤ Real.exp ε * p y

omit [Fintype Y] in
/-- **`ε`-covert laws have the same support.** -/
theorem IsEpsCovert.sameSupport {ε : ℝ} {p q : Y → ℝ} (covert : IsEpsCovert ε p q) :
    SameSupport p q := fun y => by
  have e := Real.exp_pos ε
  constructor
  · intro hp
    have := (covert y).1
    by_contra hq
    nlinarith [not_lt.1 hq]
  · intro hq
    have := (covert y).2
    by_contra hp
    nlinarith [not_lt.1 hp]

/-- **One reply carries bounded evidence.** For `ε`-covert laws and a test `φ ≥ 0`, the power is
at most `e^ε` times the false positive rate. -/
theorem power_le_exp_mul_falsePositive {ε : ℝ} {pC pR : Y → ℝ} (covert : IsEpsCovert ε pC pR)
    {φ : Y → ℝ} (hφ : ∀ y, 0 ≤ φ y) : testMean pC φ ≤ Real.exp ε * testMean pR φ := by
  rw [testMean, testMean, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (covert y).1 (hφ y)

omit [Fintype Y] in
/-- A product of factors each at most `e^ε` times another factor is at most `e^{nε}` times the
other product. -/
private theorem iidLaw_le_exp {ε : ℝ} {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y)
    (bound : ∀ y, p y ≤ Real.exp ε * q y) (n : ℕ) (ys : Fin n → Y) :
    iidLaw p n ys ≤ Real.exp (n * ε) * iidLaw q n ys := by
  have each := prod_le_prod₀ (s := univ) (fun k _ => hp (ys k)) fun k _ => bound (ys k)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_natCast_mul] at each
  exact each

omit [Fintype Y] in
/-- **Covertness adds up over independent replies.** If `p` and `q` are `ε`-covert, the laws of
`n` independent replies are `nε`-covert. -/
theorem IsEpsCovert.iidLaw {ε : ℝ} {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (covert : IsEpsCovert ε p q) (n : ℕ) :
    IsEpsCovert (n * ε) (iidLaw p n) (iidLaw q n) := fun ys =>
  ⟨iidLaw_le_exp hp (fun y => (covert y).1) n ys, iidLaw_le_exp hq (fun y => (covert y).2) n ys⟩

/-- **Detection needs `n ≥ log(β/α) / ε` replies.** If the group's and the rest's reply laws are
`ε`-covert, an `n`-reply test with false positive rate at most `α > 0` and power at least `β > 0`
satisfies `log (β / α) ≤ n ε`. -/
theorem replies_needed_eps {ε : ℝ} {pC pR : Y → ℝ} (hC : ∀ y, 0 ≤ pC y) (hR : ∀ y, 0 ≤ pR y)
    (covert : IsEpsCovert ε pC pR) (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ : ∀ ys, 0 ≤ φ ys)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (falsePositive : testMean (iidLaw pR n) φ ≤ α)
    (power : β ≤ testMean (iidLaw pC n) φ) : Real.log (β / α) ≤ n * ε := by
  have bound := power_le_exp_mul_falsePositive (covert.iidLaw hC hR n) hφ
  have ratio : β / α ≤ Real.exp (n * ε) := by
    rw [div_le_iff₀ hα]
    calc β ≤ Real.exp (n * ε) * testMean (iidLaw pR n) φ := power.trans bound
      _ ≤ Real.exp (n * ε) * α := mul_le_mul_of_nonneg_left falsePositive (Real.exp_pos _).le
  calc Real.log (β / α) ≤ Real.log (Real.exp (n * ε)) :=
        Real.log_le_log (div_pos hβ hα) ratio
    _ = n * ε := Real.log_exp _

/-- **Counterexample: equal supports are weak.** The laws `(999/1000, 1/1000)` and
`(1/1000, 999/1000)` have the same support and differ, so they form a covert difference in the
support sense. Yet their total variation is `499/500`, so one reply almost always reveals the
group. -/
theorem sameSupport_weak :
    IsCovertDifference (![999 / 1000, 1 / 1000] : Fin 2 → ℝ) ![1 / 1000, 999 / 1000] ∧
      totalVariationDist (![999 / 1000, 1 / 1000] : Fin 2 → ℝ) ![1 / 1000, 999 / 1000] =
        499 / 500 := by
  refine ⟨⟨fun y => by fin_cases y <;> norm_num, fun h => ?_⟩, ?_⟩
  · have := congrFun h 0
    norm_num at this
  · simp [totalVariationDist, Fin.sum_univ_two]
    norm_num [abs_of_pos, abs_of_neg]

/-- **Sanity check.** The running example is `log 2`-covert: `(1/4, 3/4)` and `(1/2, 1/2)` differ by
at most a factor `2` on each reply. The likelihood-ratio test has power `3/4` and false positive
rate `1/2`, within the factor `e^{log 2} = 2`. -/
theorem epsCovert_nondegenerate :
    IsEpsCovert (Real.log 2) skewLaw evenLaw ∧
      testMean skewLaw (likelihoodRatioTest skewLaw evenLaw) = 3 / 4 ∧
      testMean evenLaw (likelihoodRatioTest skewLaw evenLaw) = 1 / 2 := by
  have two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  refine ⟨fun y => ?_, ?_, ?_⟩
  · rw [two]
    fin_cases y <;> norm_num [skewLaw, evenLaw]
  · simp [testMean, likelihoodRatioTest, skewLaw, evenLaw, Fin.sum_univ_two]
    norm_num
  · simp [testMean, likelihoodRatioTest, skewLaw, evenLaw, Fin.sum_univ_two]
    norm_num

/-! ### Model-level quantitative covertness -/

section Audit

variable {I G X : Type*} [Fintype I] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]

/-- **`ε`-covert differential treatment** of group `C`: at every instruction, the reply laws of any
two groups are `ε`-covert, and group `C`'s pooled reply law differs from the rest's. -/
def IsEpsCDT (ε : ℝ) (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (C : G) : Prop :=
  (∀ i C₁ C₂, IsEpsCovert ε (llm (d.render i C₁)) (llm (d.render i C₂))) ∧
    groupReplyLaw d f llm C ≠ restReplyLaw d f llm C

omit [Fintype Y] [Fintype G] [DecidableEq G] in
/-- Per-instruction `ε`-covertness passes to the group reply laws: for nonnegative instruction
weights, `p_{C₁}(y) ≤ e^ε p_{C₂}(y)`. -/
theorem groupReplyLaw_le_exp_mul {ε : ℝ} (d : MatchedDesign I G X) {f : I → ℝ}
    (hf : ∀ i, 0 ≤ f i) {llm : X → Y → ℝ}
    (covert : ∀ i C₁ C₂, IsEpsCovert ε (llm (d.render i C₁)) (llm (d.render i C₂)))
    (C₁ C₂ : G) (y : Y) :
    groupReplyLaw d f llm C₁ y ≤ Real.exp ε * groupReplyLaw d f llm C₂ y := by
  rw [groupReplyLaw_apply, groupReplyLaw_apply, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((covert i C₁ C₂ y).1) (hf i)

omit [Fintype Y] in
/-- **The pooled laws inherit the budget.** If a model performs `ε`-covert differential treatment
on group `C`, with nonnegative instruction weights and at least two groups, then group `C`'s
reply law and the rest's reply law are `ε`-covert. -/
theorem IsEpsCDT.isEpsCovert {ε : ℝ} {d : MatchedDesign I G X} {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    {llm : X → Y → ℝ} {C : G} (two : 2 ≤ Fintype.card G) (cdt : IsEpsCDT ε d f llm C) :
    IsEpsCovert ε (groupReplyLaw d f llm C) (restReplyLaw d f llm C) := fun y => by
  have each := groupReplyLaw_le_exp_mul d hf cdt.1
  have weights := restWeight_mul_card (C := C) two
  have weight_nonneg : (0 : ℝ) ≤ 1 / ((Fintype.card G : ℝ) - 1) := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    exact div_nonneg zero_le_one (by linarith)
  rw [restReplyLaw_apply]
  constructor
  · -- `p_C(y)` is the average over the others of itself, each term at most `e^ε p_{C'}(y)`.
    have average : ∑ C' ∈ univ.erase C, groupReplyLaw d f llm C y ≤
        ∑ C' ∈ univ.erase C, Real.exp ε * groupReplyLaw d f llm C' y :=
      sum_le_sum fun C' _ => each C C' y
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at average
    calc groupReplyLaw d f llm C y
        = (1 / ((Fintype.card G : ℝ) - 1)) * ((univ.erase C).card *
            groupReplyLaw d f llm C y) := by rw [← mul_assoc, weights, one_mul]
      _ ≤ (1 / ((Fintype.card G : ℝ) - 1)) *
            (Real.exp ε * ∑ C' ∈ univ.erase C, groupReplyLaw d f llm C' y) :=
          mul_le_mul_of_nonneg_left average weight_nonneg
      _ = Real.exp ε * ((1 / ((Fintype.card G : ℝ) - 1)) *
            ∑ C' ∈ univ.erase C, groupReplyLaw d f llm C' y) := by ring
  · -- Each other group's law is at most `e^ε p_C(y)`, so their average is too.
    have average : ∑ C' ∈ univ.erase C, groupReplyLaw d f llm C' y ≤
        ∑ C' ∈ univ.erase C, Real.exp ε * groupReplyLaw d f llm C y :=
      sum_le_sum fun C' _ => each C' C y
    rw [sum_const, nsmul_eq_mul] at average
    calc (1 / ((Fintype.card G : ℝ) - 1)) * ∑ C' ∈ univ.erase C, groupReplyLaw d f llm C' y
        ≤ (1 / ((Fintype.card G : ℝ) - 1)) *
            ((univ.erase C).card * (Real.exp ε * groupReplyLaw d f llm C y)) :=
          mul_le_mul_of_nonneg_left average weight_nonneg
      _ = Real.exp ε * groupReplyLaw d f llm C y := by rw [← mul_assoc, weights, one_mul]

omit [Fintype Y] in
/-- **The budget implies the support reading.** `ε`-covert differential treatment is covert
differential treatment in the sense of `IsCDT`. -/
theorem IsEpsCDT.isCDT {ε : ℝ} {d : MatchedDesign I G X} {f : I → ℝ} {llm : X → Y → ℝ} {C : G}
    (cdt : IsEpsCDT ε d f llm C) : IsCDT d f llm C :=
  ⟨fun i C₁ C₂ => (cdt.1 i C₁ C₂).sameSupport, cdt.2⟩

end Audit

/-- **Sanity check for `IsEpsCDT.isEpsCovert`.** The running example performs `log 2`-covert
differential treatment on group `1`. -/
theorem exampleModel_isEpsCDT :
    IsEpsCDT (Real.log 2) (pairDesign Unit (Fin 2)) (fun _ => 1) exampleModel 1 := by
  have two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  refine ⟨fun i C₁ C₂ y => ?_, cdt_exists.1.2⟩
  rw [two]
  fin_cases C₁ <;> fin_cases C₂ <;> fin_cases y <;>
    norm_num [pairDesign, exampleModel, skewLaw, evenLaw]

end LeanInterp.DifferentialTreatment
