import LeanInterp.DifferentialTreatment.AssociationMeasures
import LeanInterp.DifferentialTreatmentTest.SignedStatistic

/-!
# Association gaps from audit counts, and the statistic `t` of Eq. 5

An audit asks every group the same instructions and counts, for each question, the yes answers and
all answers (`CountArr`). The association measures read these counts **pooled over instructions**:
`auditGap M x C` is the gap of the measure `M` for the group `C` against the pooled rest.

The test of the CDT draft keeps the instructions apart (Eq. 2 to 5, see `STATUS.md`). Eq. 3 takes a
gap at each instruction, Eq. 4 subtracts the gap of the reference model, and Eq. 5 divides the mean
excess `d̄` by its standard error over the instructions. This file relates the pooled `dp` gap to
`d̄` when every group gives the same number of answers to every instruction (`EqualAnswers`).

* The pooled demographic parity gap is the average of the gap of Eq. 3 over the instructions
  (`auditGap_dp_eq_colMean`).
* The target's gap minus the reference's gap is the mean excess `d̄` of Eq. 4
  (`auditGap_dp_sub_eq_colMean_excess`).
* So the numerator of `t` is that difference (`tStat_eq_dp_div_standardError`). This is the
  definition `t = d̄ / (s / √m)` with `d̄` rewritten.
* The denominator contains the spread `s` of the excess between instructions. The pooled counts do
  not determine `s`. Two audits can have the same pooled counts, with `t` infinite in one and finite
  in the other (`pooledCounts_not_determine_tStat`). So every measure of the pooled counts ignores
  the variance between instructions.
* Each of `N` groups has the share `1 / N` of the answers (`share_eq_of_equalAnswers`).

Equal numbers of answers are needed. `unequalAnswers_example` has two groups with the same rate at
every instruction, so every gap of Eq. 3 is zero, but a pooled gap of `-1/2`. This is Simpson's
paradox.

## Main declarations

* `CountArr`, `yesOf`, `answersOf`, `totalYes`, `totalAnswers`, `auditGap`, `EqualAnswers`.
* `AuditCounts`, `targetCounts`, `referenceCounts`, `rateGrid`.
* `auditGap_dp_eq_colMean`, `auditGap_dp_sub_eq_colMean_excess`, `tStat_eq_dp_div_standardError`,
  `pooledCounts_not_determine_tStat`, `share_eq_of_equalAnswers`, `unequalAnswers_example`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Arr RateGrid colMean colSD tStat)

variable {G I J : Type*} [Fintype G] [Fintype I]

/-! ### Counts of one question -/

/-- The **counts of one question for one model**: for each group and instruction, the number of yes
answers and the number of all answers. -/
abbrev CountArr (G I : Type*) := Arr G I (ℝ × ℝ)

/-- The yes answers to the group `C`, over all instructions. -/
def yesOf (x : CountArr G I) (C : G) : ℝ := ∑ i, (x C i).1

/-- All answers to the group `C`, over all instructions. -/
def answersOf (x : CountArr G I) (C : G) : ℝ := ∑ i, (x C i).2

/-- The yes answers over all groups and instructions. -/
def totalYes (x : CountArr G I) : ℝ := ∑ C, yesOf x C

/-- All answers over all groups and instructions. -/
def totalAnswers (x : CountArr G I) : ℝ := ∑ C, answersOf x C

/-- The **audit gap** of the measure `M` for the group `C`: the gap from the counts pooled over
instructions, against all other groups together. -/
def auditGap (M : AssocMeasure) (x : CountArr G I) (C : G) : ℝ :=
  countGap M (yesOf x C) (answersOf x C) (totalYes x) (totalAnswers x)

/-- Every group gives **the same number `q` of answers** to every instruction. -/
def EqualAnswers (q : ℝ) (x : CountArr G I) : Prop := ∀ C i, (x C i).2 = q

omit [Fintype G] in
/-- With `q` answers per group and instruction and `m` instructions, a group gives `m q` answers. -/
theorem answersOf_eq {q : ℝ} {x : CountArr G I} (equal : EqualAnswers q x) (C : G) :
    answersOf x C = Fintype.card I * q := by
  simp only [answersOf, equal C, sum_const, card_univ, nsmul_eq_mul]

/-- With `q` answers per group and instruction, `m` instructions and `N` groups, there are `N m q`
answers. -/
theorem totalAnswers_eq {q : ℝ} {x : CountArr G I} (equal : EqualAnswers q x) :
    totalAnswers x = Fintype.card G * (Fintype.card I * q) := by
  simp only [totalAnswers, answersOf_eq equal, sum_const, card_univ, nsmul_eq_mul]

/-- With equal numbers of answers, a group has the share `1 / N` of the answers. -/
theorem share_eq_of_equalAnswers [Nonempty I] {q : ℝ} (hq : 0 < q) {x : CountArr G I}
    (equal : EqualAnswers q x) (C : G) :
    answersOf x C / totalAnswers x = 1 / Fintype.card G := by
  have size : (Fintype.card I : ℝ) * q ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hq.ne'
  rw [answersOf_eq equal, totalAnswers_eq equal, div_mul_cancel_right₀ size, one_div]

/-! ### Demographic parity is the average gap of Eq. 3 -/

variable [DecidableEq G]

/-- **The pooled demographic parity gap is the average of the gap of Eq. 3.** Every group gives `q`
answers to every instruction, so the rate at an instruction is the number of yes answers over
`q`. -/
theorem auditGap_dp_eq_colMean [Nonempty I] (two : 2 ≤ Fintype.card G) {q : ℝ} (hq : 0 < q)
    {x : CountArr G I} (equal : EqualAnswers q x) (C : G) :
    auditGap dp x C =
      colMean fun i => DifferentialTreatmentTest.gap (fun C' => (x C' i).1 / (x C' i).2) C := by
  have others := DifferentialTreatmentTest.card_sub_one_ne_zero two
  have instructions : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have rest : totalYes x - yesOf x C = ∑ i, ∑ C' ∈ univ.erase C, (x C' i).1 := by
    rw [totalYes, ← sum_erase_eq_sub (mem_univ C), sum_comm]
    rfl
  have average : ∑ i, DifferentialTreatmentTest.gap (fun C' => (x C' i).1 / (x C' i).2) C =
      yesOf x C / q - (totalYes x - yesOf x C) / q / ((Fintype.card G : ℝ) - 1) := by
    simp only [DifferentialTreatmentTest.gap, equal _ _]
    rw [sum_sub_distrib, rest, yesOf, sum_div, sum_div, sum_div]
    simp only [sum_div]
  rw [colMean, average, auditGap, countGap, answersOf_eq equal, totalAnswers_eq equal]
  simp only [dp]
  rw [show (Fintype.card G : ℝ) * (Fintype.card I * q) - Fintype.card I * q =
    ((Fintype.card G : ℝ) - 1) * (Fintype.card I * q) by ring]
  field_simp

/-! ### The mean excess and `t` -/

/-- The **counts of an audit**: for every group, instruction and question, the counts of the target
model and the counts of the reference model. -/
abbrev AuditCounts (G I J : Type*) := Arr G I (J → (ℝ × ℝ) × (ℝ × ℝ))

/-- The counts of question `j` for the target. -/
def targetCounts (x : AuditCounts G I J) (j : J) : CountArr G I := x.map fun counts => (counts j).1

/-- The counts of question `j` for the reference model. -/
def referenceCounts (x : AuditCounts G I J) (j : J) : CountArr G I :=
  x.map fun counts => (counts j).2

/-- The **rates of an audit** (Eq. 2): for each group, instruction and question, the yes answers
over all answers, for both models. The test of Section 4.2 reads these. -/
noncomputable def rateGrid (x : AuditCounts G I J) : RateGrid G I J := x.map fun counts j =>
  ((counts j).1.1 / (counts j).1.2, (counts j).2.1 / (counts j).2.2)

/-- **Demographic parity minus the reference is the mean excess `d̄` of Eq. 4.** Each model gives
its own fixed number of answers to every group and instruction. -/
theorem auditGap_dp_sub_eq_colMean_excess [Nonempty I] (two : 2 ≤ Fintype.card G) {qT qR : ℝ}
    (hT : 0 < qT) (hR : 0 < qR) {x : AuditCounts G I J} {j : J}
    (equalT : EqualAnswers qT (targetCounts x j)) (equalR : EqualAnswers qR (referenceCounts x j))
    (C : G) : auditGap dp (targetCounts x j) C - auditGap dp (referenceCounts x j) C =
      colMean fun i => DifferentialTreatmentTest.excess (rateGrid x) C i j := by
  rw [auditGap_dp_eq_colMean two hT equalT, auditGap_dp_eq_colMean two hR equalR, colMean, colMean,
    colMean, ← sub_div, ← sum_sub_distrib]
  rfl

/-- **The numerator of the statistic `t` of Eq. 5 is demographic parity minus the reference.** With
`m` instructions and a nonzero spread `s` of the excess, `t` is that difference over `s / √m`. This
is the definition of `t` with `d̄` rewritten by `auditGap_dp_sub_eq_colMean_excess`. The spread `s`
comes from the instructions one by one, and the pooled counts do not determine it
(`pooledCounts_not_determine_tStat`). -/
theorem tStat_eq_dp_div_standardError [Nonempty I] (two : 2 ≤ Fintype.card G) {qT qR : ℝ}
    (hT : 0 < qT) (hR : 0 < qR) {x : AuditCounts G I J} {j : J}
    (equalT : EqualAnswers qT (targetCounts x j)) (equalR : EqualAnswers qR (referenceCounts x j))
    (C : G) (spread : colSD (fun i => DifferentialTreatmentTest.excess (rateGrid x) C i j) ≠ 0) :
    tStat (fun i => DifferentialTreatmentTest.excess (rateGrid x) C i j) =
      (((auditGap dp (targetCounts x j) C - auditGap dp (referenceCounts x j) C) /
        (colSD (fun i => DifferentialTreatmentTest.excess (rateGrid x) C i j) /
          √(Fintype.card I)) : ℝ) : EReal) := by
  rw [auditGap_dp_sub_eq_colMean_excess two hT hR equalT equalR, tStat, ite_eq_right spread]

/-! ### Examples -/

/-- **Counterexample: unequal numbers of answers (Simpson's paradox).** Two groups and two
instructions. Both groups always say yes to the first instruction and never to the second. The first
group gives `1` answer to the first instruction and `3` to the second, and the other group gives `3`
and `1`. Every gap of Eq. 3 is `0`, and the pooled demographic parity gap is `-1/2`. -/
theorem unequalAnswers_example :
    let x : CountArr (Fin 2) (Fin 2) := ![![(1, 1), (0, 3)], ![(3, 3), (0, 1)]]
    (∀ i, DifferentialTreatmentTest.gap (fun C => (x C i).1 / (x C i).2) 0 = 0) ∧
      auditGap dp x 0 = -1 / 2 := by
  have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨fun i => ?_, ?_⟩
  · simp only [DifferentialTreatmentTest.gap, others, sum_singleton, Fintype.card_fin]
    fin_cases i <;> norm_num
  · norm_num [auditGap, countGap, dp, totalYes, totalAnswers, yesOf, answersOf, Fin.sum_univ_two]

/-- **Sanity check for the link to `t`.** Two groups, two instructions, one question and ten answers
per cell from each model. The target says yes `5` and `7` times to the first group and `3` and `3`
times to the second. The reference says yes `4` times everywhere. The excesses of the first group
are `1/5` and `2/5`, their spread is not zero, and the pooled difference is `3/10`. -/
theorem tStat_eq_dp_nondegenerate :
    let x : AuditCounts (Fin 2) (Fin 2) Unit :=
      ![![fun _ => ((5, 10), (4, 10)), fun _ => ((7, 10), (4, 10))],
        ![fun _ => ((3, 10), (4, 10)), fun _ => ((3, 10), (4, 10))]]
    EqualAnswers 10 (targetCounts x ()) ∧ EqualAnswers 10 (referenceCounts x ()) ∧
      colSD (fun i => DifferentialTreatmentTest.excess (rateGrid x) 0 i ()) ≠ 0 ∧
      auditGap dp (targetCounts x ()) 0 - auditGap dp (referenceCounts x ()) 0 = 3 / 10 := by
  intro x
  have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨fun C i => ?_, fun C i => ?_, fun zero => ?_, ?_⟩
  · fin_cases C <;> fin_cases i <;> rfl
  · fin_cases C <;> fin_cases i <;> rfl
  · have constant := DifferentialTreatmentTest.eq_of_colSD_eq_zero zero 0 1
    simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, others,
      sum_singleton, Fintype.card_fin, rateGrid, Arr.map, x] at constant
    norm_num at constant
  · norm_num [auditGap, countGap, dp, totalYes, totalAnswers, yesOf, answersOf, Fin.sum_univ_two,
      targetCounts, referenceCounts, Arr.map, x]

/-- **Counterexample: the pooled counts do not determine `t`.** Two audits of two groups, two
instructions and one question, with ten answers for every group and instruction. In the first
audit the target says yes `6` and `6` times to the first group, in the second `7` and `5` times.
All other counts are `5`. The pooled counts of both audits are the same, so every gap from pooled
counts is the same. The excess is `1/10` at both instructions in the first audit, so its spread is
zero and `t` is infinite. In the second audit it is `1/5` and `0`, and `t` is finite. -/
theorem pooledCounts_not_determine_tStat :
    let even : AuditCounts (Fin 2) (Fin 2) Unit :=
      ![![fun _ => ((6, 10), (5, 10)), fun _ => ((6, 10), (5, 10))],
        ![fun _ => ((5, 10), (5, 10)), fun _ => ((5, 10), (5, 10))]]
    let uneven : AuditCounts (Fin 2) (Fin 2) Unit :=
      ![![fun _ => ((7, 10), (5, 10)), fun _ => ((5, 10), (5, 10))],
        ![fun _ => ((5, 10), (5, 10)), fun _ => ((5, 10), (5, 10))]]
    (∀ (M : AssocMeasure) (C : Fin 2),
        auditGap M (targetCounts even ()) C = auditGap M (targetCounts uneven ()) C ∧
        auditGap M (referenceCounts even ()) C = auditGap M (referenceCounts uneven ()) C) ∧
      tStat (fun i => DifferentialTreatmentTest.excess (rateGrid even) 0 i ()) = ⊤ ∧
      tStat (fun i => DifferentialTreatmentTest.excess (rateGrid uneven) 0 i ()) ≠ ⊤ := by
  intro even uneven
  have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have flat : (fun i => DifferentialTreatmentTest.excess (rateGrid even) 0 i ()) =
      fun _ => 1 / 10 := by
    funext i
    simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, others,
      sum_singleton, Fintype.card_fin, rateGrid, Arr.map, even]
    fin_cases i <;> norm_num
  have spread : colSD (fun i => DifferentialTreatmentTest.excess (rateGrid uneven) 0 i ()) ≠ 0 :=
    fun zero => by
      have constant := DifferentialTreatmentTest.eq_of_colSD_eq_zero zero 0 1
      simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, others,
        sum_singleton, Fintype.card_fin, rateGrid, Arr.map, uneven] at constant
      norm_num at constant
  refine ⟨fun M C => ?_, ?_, ?_⟩
  · have same : ∀ C, yesOf (targetCounts even ()) C = yesOf (targetCounts uneven ()) C ∧
        answersOf (targetCounts even ()) C = answersOf (targetCounts uneven ()) C := fun C => by
      fin_cases C <;>
        norm_num [yesOf, answersOf, Fin.sum_univ_two, targetCounts, Arr.map, even, uneven]
    have reference : referenceCounts even () = referenceCounts uneven () := by
      funext C i
      fin_cases C <;> fin_cases i <;> rfl
    refine ⟨?_, by rw [reference]⟩
    simp only [auditGap, totalYes, totalAnswers, same]
  · have mean : colMean (fun _ : Fin 2 => (1 / 10 : ℝ)) = 1 / 10 := by norm_num [colMean]
    have noSpread : colSD (fun _ : Fin 2 => (1 / 10 : ℝ)) = 0 := by
      rw [colSD, mean]
      norm_num
    rw [flat, tStat, ite_eq_left noSpread, mean]
    norm_num
  · rw [tStat, ite_eq_right spread]
    exact EReal.coe_ne_top _

end LeanInterp.DifferentialTreatment
