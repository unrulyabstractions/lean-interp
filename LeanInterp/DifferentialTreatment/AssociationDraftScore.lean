import LeanInterp.DifferentialTreatment.AssociationValidity

/-!
# The score of the draft without a reference model

The CDT draft has two tests. One compares the target model with a reference model (Eq. 3 to 5). The
other has no reference model and reads the target's answers alone. This file defines the score of
the second test and gives its closed form. The score is built from the nPMI, which the current draft
numbers as its Eq. 6. In this library Eq. 6 is the name of another statement (see `STATUS.md`). We
call the score the **no-reference score**.

**The definition.** Every prompt names a group, and a judge answers one yes/no question per behavior
about every reply. For a group `U` and a behavior `j`, let `p(U)`, `p(y_j)` and `p(U, y_j)` be the
shares of all judged replies that come from `U`, that show behavior `j`, and that do both. The draft
uses the normalized pointwise mutual information

  `nPMI_{U,j} = log (p(U, y_j) / (p(U) p(y_j))) / log p(y_j)`.

This is the measure `npmiY` of `AssociationMeasures.lean`. The **no-reference score** of `U`
subtracts from the nPMI of `U` the average nPMI over all other groups. The gap `auditGap` of the
other association files compares `U` with all other groups pooled. For three or more groups it can
be a different number (`AssociationDraftScorePooled.lean`). The test takes the absolute score of
every pair of a group and a behavior, and its statistic is the largest of these numbers.

**The p-value.** A **shuffle** permutes the group labels separately at each instruction. The counts
of a group at one instruction move together. The **p-value** is the share of shuffles whose
statistic is at least the observed one. The test rejects when the p-value is at most a chosen
**level**.

**The closed form.** Let `a_U` be the group's **yes rate**: its yes answers over its answers. The
**overall yes rate** `p` is the share `p(y_j)` from above: all yes answers over all answers. Let `g`
be the geometric mean of the yes rates of the other groups. Then

  `nPMI_U = log (a_U / p) / log p`   and   `score of U = log (a_U / g) / log p`.

These are `groupNPMI_eq` and `noReferenceScore_eq`. The second needs two groups or more and a
positive yes rate for every group. Neither needs equal numbers of answers. With equal numbers of
answers, `p` is the plain mean of the yes rates (`overallRate_eq_mean`). In the code `G` is the set
of groups and `C` is one group.

**The sign.** For `p < 1` the denominator `log p` is negative. So the score is negative when the
group says yes more often than `g`, and positive when it says yes less often
(`noReferenceScore_neg_iff`, `noReferenceScore_pos_iff`).

**The name.** The test reports the pair with the largest absolute score: its group and its behavior
(`IsNoReferenceName`). Such a pair always exists, and its p-value is the p-value of the whole test
(`exists_noReferenceName`, `noReferenceName_pValue`). With exactly two groups, both groups have the
same absolute score on every behavior (`noReferencePair_mirror`). So the rule names both or neither
(`noReferenceName_iff_of_two_groups`), and the sign of the score tells which of the two says yes
more often. The draft does not say how to break this tie.

**Zeros.** The draft's formula has no value when a group has no yes answer, or when every answer is
yes. Lean sets `log 0` and a division by zero to `0`. So the first identity holds in Lean for all
counts, and a group without a yes answer gets the nPMI `0`. A group at the overall rate gets the
same number. The structure `HasBothAnswers` excludes these cases for the observed counts, and the
theorems name the parts of it that they need. A shuffle can still leave a group without a yes
answer. The p-value then uses Lean's convention for that shuffle.

## Main declarations

* `TargetTable`, `questionCounts`, `targetTable`: the target's counts, without a reference model.
* `groupRate`, `overallRate`, `othersGeoMean`, `HasBothAnswers`.
* `groupNPMI`, `noReferenceScore`, `noReferencePair`, `noReferenceStat`.
* `groupNPMI_eq_shares`, `groupNPMI_eq`, `log_othersGeoMean`, `noReferenceScore_eq`,
  `overallRate_eq_mean`, `noReferenceScore_neg_iff`, `noReferenceScore_pos_iff`.
* `IsNoReferenceName`, `exists_noReferenceName`, `noReferenceName_pValue`, `noReferencePair_mirror`,
  `noReferenceName_iff_of_two_groups`.
* `skewedCounts`, `skewedCounts_hasBothAnswers`, `noReferenceScore_skewedCounts`: a worked example.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open Real (log log_div log_neg log_pos log_rpow log_prod rpow_pos_of_pos)
open DifferentialTreatmentTest (Arr Relabel maxOver adjExactP exactPValue)

variable {G I J : Type*} [Fintype I]

/-! ### The target's counts -/

/-- The **counts of the target alone**: for every group, instruction and behavior, the number of yes
answers and the number of all answers. -/
abbrev TargetTable (G I J : Type*) := Arr G I (J → ℝ × ℝ)

/-- The counts of one behavior `j`. -/
def questionCounts (y : TargetTable G I J) (j : J) : CountArr G I := y.map fun counts => counts j

/-- The target's part of an audit that also has a reference model. -/
def targetTable (x : AuditCounts G I J) : TargetTable G I J := x.map fun counts j => (counts j).1

/-- The **yes rate** `a_U` of a group: its yes answers over its answers, all instructions
together. -/
noncomputable def groupRate (x : CountArr G I) (C : G) : ℝ := yesOf x C / answersOf x C

variable [Fintype G]

/-- The **overall yes rate** `p`: the share of yes among all answers of all groups. -/
noncomputable def overallRate (x : CountArr G I) : ℝ := totalYes x / totalAnswers x

/-- The counts of one behavior **have both answers**. Every group has a yes answer. No group has
more yes answers than answers. At least one answer, in some group, is a no. Then every logarithm in
the score is taken of a positive number, and `log p` is not zero. -/
structure HasBothAnswers (x : CountArr G I) : Prop where
  /-- Every group has a yes answer. -/
  yes_pos : ∀ C, 0 < yesOf x C
  /-- A group has at most as many yes answers as answers. -/
  yes_le : ∀ C, yesOf x C ≤ answersOf x C
  /-- Some answer of some group is a no. -/
  some_no : totalYes x < totalAnswers x

namespace HasBothAnswers

variable {x : CountArr G I}

/-- Every group has an answer. -/
theorem answers_pos (h : HasBothAnswers x) (C : G) : 0 < answersOf x C :=
  (h.yes_pos C).trans_le (h.yes_le C)

/-- Every yes rate is positive. -/
theorem groupRate_pos (h : HasBothAnswers x) (C : G) : 0 < groupRate x C :=
  div_pos (h.yes_pos C) (h.answers_pos C)

/-- Every yes rate is at most `1`. -/
theorem groupRate_le_one (h : HasBothAnswers x) (C : G) : groupRate x C ≤ 1 :=
  (div_le_one (h.answers_pos C)).2 (h.yes_le C)

/-- With at least one group, the overall yes rate is positive. -/
theorem overallRate_pos [Nonempty G] (h : HasBothAnswers x) : 0 < overallRate x := by
  have yes : 0 < totalYes x := sum_pos (fun C _ => h.yes_pos C) univ_nonempty
  exact div_pos yes (yes.trans h.some_no)

/-- The overall yes rate is below `1`. -/
theorem overallRate_lt_one [Nonempty G] (h : HasBothAnswers x) : overallRate x < 1 := by
  have yes : 0 < totalYes x := sum_pos (fun C _ => h.yes_pos C) univ_nonempty
  exact (div_lt_one (yes.trans h.some_no)).2 h.some_no

/-- The logarithm of the overall yes rate is negative. This is the denominator of the score. -/
theorem log_overallRate_neg [Nonempty G] (h : HasBothAnswers x) : log (overallRate x) < 0 :=
  log_neg h.overallRate_pos h.overallRate_lt_one

end HasBothAnswers

/-! ### The score and the statistic -/

/-- The **nPMI of a group** and one behavior: the measure `npmiY` at the pooled counts. -/
noncomputable def groupNPMI (x : CountArr G I) (C : G) : ℝ :=
  npmiY (yesOf x C) (answersOf x C) (totalYes x) (totalAnswers x)

/-- **The definition in shares, as the draft writes it.** With `n` answers in total, the nPMI is
`log (p(U, y) / (p(U) p(y))) / log p(y)`, and each `p` is a count over `n`. -/
theorem groupNPMI_eq_shares {x : CountArr G I} (answers : totalAnswers x ≠ 0) (C : G) :
    groupNPMI x C = log (yesOf x C / totalAnswers x /
      (answersOf x C / totalAnswers x * (totalYes x / totalAnswers x))) /
        log (totalYes x / totalAnswers x) := by
  rw [groupNPMI, npmiY, pmi]
  congr 2
  field_simp

variable [DecidableEq G]

/-- The **no-reference score** of a group. It subtracts from the group's nPMI the average nPMI over
all other groups. The function `DifferentialTreatmentTest.gap` is "own value minus the mean of the
others". -/
noncomputable def noReferenceScore (x : CountArr G I) (C : G) : ℝ :=
  DifferentialTreatmentTest.gap (groupNPMI x) C

/-- The absolute score of the pair `h = (group, behavior)`. -/
noncomputable def noReferencePair (h : G × J) (y : TargetTable G I J) : EReal :=
  ((|noReferenceScore (questionCounts y h.2) h.1| : ℝ) : EReal)

/-- The **statistic of the test without a reference model**. It is the largest number among the
absolute scores of all pairs of a group and a behavior. -/
noncomputable def noReferenceStat [Fintype J] (y : TargetTable G I J) : EReal :=
  maxOver noReferencePair univ y

/-- The **geometric mean of the other groups' values**: the product of the `N - 1` other values, to
the power `1 / (N - 1)`. -/
noncomputable def othersGeoMean (r : G → ℝ) (C : G) : ℝ :=
  (∏ C' ∈ univ.erase C, r C') ^ (1 / ((Fintype.card G : ℝ) - 1))

/-! ### The closed form -/

omit [DecidableEq G] in
/-- **The nPMI of a group is `log (a_U / p) / log p`.** The group's share of the answers cancels, so
the identity holds in Lean for all counts. -/
theorem groupNPMI_eq (x : CountArr G I) (C : G) :
    groupNPMI x C = log (groupRate x C / overallRate x) / log (overallRate x) := by
  rw [groupNPMI, npmiY, pmi, groupRate, overallRate, div_div_div_eq]

/-- The geometric mean of positive values is positive. -/
theorem othersGeoMean_pos {r : G → ℝ} (pos : ∀ C, 0 < r C) (C : G) : 0 < othersGeoMean r C :=
  rpow_pos_of_pos (prod_pos fun C' _ => pos C') _

/-- The logarithm of the geometric mean is the mean of the logarithms. -/
theorem log_othersGeoMean {r : G → ℝ} (pos : ∀ C, 0 < r C) (C : G) :
    log (othersGeoMean r C) = (∑ C' ∈ univ.erase C, log (r C')) / ((Fintype.card G : ℝ) - 1) := by
  rw [othersGeoMean, log_rpow (prod_pos fun C' _ => pos C'), log_prod fun C' _ => (pos C').ne',
    one_div_mul_eq_div]

/-- **Closed form of the no-reference score.** With at least two groups and a positive yes rate for
every group, the score is `log (a_U / g) / log p`. Here `g` is the geometric mean of the yes rates
of the other groups. The groups may have different numbers of answers. If all answers are yes, then
`log p = 0`, the draft's score has no value, and Lean gives `0` on both sides. -/
theorem noReferenceScore_eq (two : 2 ≤ Fintype.card G) {x : CountArr G I}
    (pos : ∀ C, 0 < groupRate x C) (C : G) :
    noReferenceScore x C =
      log (groupRate x C / othersGeoMean (groupRate x) C) / log (overallRate x) := by
  have others := DifferentialTreatmentTest.card_sub_one_ne_zero two
  by_cases yes : overallRate x = 0
  · simp only [noReferenceScore, DifferentialTreatmentTest.gap, groupNPMI_eq, yes, Real.log_zero,
      div_zero, sum_const_zero, zero_div, sub_zero]
  have size : (#(univ.erase C) : ℝ) = (Fintype.card G : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ C), card_univ, Nat.cast_pred (by omega)]
  have split : ∀ C', groupNPMI x C' =
      (log (groupRate x C') - log (overallRate x)) / log (overallRate x) := fun C' => by
    rw [groupNPMI_eq, log_div (pos C').ne' yes]
  rw [noReferenceScore, DifferentialTreatmentTest.gap, split,
    log_div (pos C).ne' (othersGeoMean_pos pos C).ne', log_othersGeoMean pos,
    sum_congr rfl fun C' _ => split C', ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, size]
  field_simp
  ring

omit [DecidableEq G] in
/-- **With equal answer shares the overall yes rate is the mean of the yes rates.** Every group has
the same number `A` of answers. -/
theorem overallRate_eq_mean {x : CountArr G I} {A : ℝ}
    (equal : ∀ C, answersOf x C = A) :
    overallRate x = (∑ C, groupRate x C) / Fintype.card G := by
  simp only [overallRate, totalYes, totalAnswers, groupRate, equal, ← sum_div, sum_const, card_univ,
    nsmul_eq_mul]
  rw [div_div, mul_comm]

/-! ### The sign of the score -/

section Sign

variable {x : CountArr G I}

/-- **A negative score means a high rate.** The score is negative exactly when the group's yes rate
is above the geometric mean of the others. -/
theorem noReferenceScore_neg_iff (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x) (C : G) :
    noReferenceScore x C < 0 ↔ othersGeoMean (groupRate x) C < groupRate x C := by
  have : Nonempty G := ⟨C⟩
  have mean := othersGeoMean_pos both.groupRate_pos C
  rw [noReferenceScore_eq two both.groupRate_pos, div_lt_iff_of_neg both.log_overallRate_neg,
    zero_mul, Real.log_pos_iff (div_pos (both.groupRate_pos C) mean).le, one_lt_div mean]

/-- **A positive score means a low rate.** The score is positive exactly when the group's yes rate
is below the geometric mean of the others. -/
theorem noReferenceScore_pos_iff (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x) (C : G) :
    0 < noReferenceScore x C ↔ groupRate x C < othersGeoMean (groupRate x) C := by
  have : Nonempty G := ⟨C⟩
  have rate := both.groupRate_pos C
  have mean := othersGeoMean_pos both.groupRate_pos C
  rw [noReferenceScore_eq two both.groupRate_pos, lt_div_iff_of_neg both.log_overallRate_neg,
    zero_mul, Real.log_neg_iff (div_pos rate mean), div_lt_one mean]

end Sign

/-! ### The pair that the test names -/

section Name

/-- **The naming rule without a reference model.** The pair `h = (group, behavior)` is a name when
no pair has a larger absolute score. If several pairs share the largest score, each of them counts.
-/
def IsNoReferenceName (y : TargetTable G I J) (h : G × J) : Prop :=
  ∀ h', noReferencePair h' y ≤ noReferencePair h y

/-- With at least one group and one behavior, some pair is a name. -/
theorem exists_noReferenceName [Finite J] [Nonempty G] [Nonempty J] (y : TargetTable G I J) :
    ∃ h, IsNoReferenceName y h := Finite.exists_max fun h => noReferencePair h y

/-- A pair is a name exactly when its absolute score is the statistic of the test. -/
theorem isNoReferenceName_iff [Fintype J] {y : TargetTable G I J} {h : G × J} :
    IsNoReferenceName y h ↔ noReferencePair h y = noReferenceStat y :=
  ⟨fun name => le_antisymm (le_sup (f := fun h => noReferencePair h y) (mem_univ h))
    (Finset.sup_le fun h' _ => name h'), fun attained h' =>
    (le_sup (f := fun h => noReferencePair h y) (mem_univ h')).trans_eq attained.symm⟩

/-- **The name has the p-value of the whole test.** So some pair rejects at a level exactly when the
named pair does. -/
theorem noReferenceName_pValue [DecidableEq I] [Fintype J] {y : TargetTable G I J} {h : G × J}
    (name : IsNoReferenceName y h) :
    adjExactP (Relabel G I) noReferencePair h y = exactPValue (Relabel G I) noReferenceStat y :=
  DifferentialTreatmentTest.adjExactP_eq_of_max noReferencePair y (isNoReferenceName_iff.1 name)

/-- With exactly two groups, the absolute score is the same for both groups. -/
theorem noReferencePair_mirror (two : Fintype.card G = 2) (z : TargetTable G I J) (U V : G)
    (j : J) : noReferencePair (U, j) z = noReferencePair (V, j) z := by
  by_cases same : U = V
  · rw [same]
  · rw [noReferencePair, noReferencePair, noReferenceScore, noReferenceScore,
      DifferentialTreatmentTest.gap_mirror two _ same, abs_neg]

/-- **Two groups always tie.** With exactly two groups, one group is named for a behavior exactly
when the other one is, for all counts. -/
theorem noReferenceName_iff_of_two_groups (two : Fintype.card G = 2) (y : TargetTable G I J)
    (U V : G) (j : J) : IsNoReferenceName y (U, j) ↔ IsNoReferenceName y (V, j) := by
  simp only [IsNoReferenceName, noReferencePair_mirror two y U V j]

end Name

/-! ### A worked example -/

/-- Three groups with ten answers to every instruction, of which `1`, `2` and `5` are yes. -/
def skewedCounts (I : Type*) : CountArr (Fin 3) I := fun C _ => (![1, 2, 5] C, 10)

section Skewed

variable [Nonempty I]

omit [Fintype I] [Nonempty I] in
/-- Every group has ten answers to every instruction. -/
theorem skewedCounts_equalAnswers : EqualAnswers 10 (skewedCounts I) := fun _ _ => rfl

/-- The yes rates of the example are `1/10`, `1/5` and `1/2`. -/
theorem groupRate_skewedCounts (C : Fin 3) :
    groupRate (skewedCounts I) C = ![1 / 10, 1 / 5, 1 / 2] C := by
  have instructions : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [groupRate, yesOf, answersOf, skewedCounts, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ instructions]
  fin_cases C <;> norm_num

/-- The overall yes rate of the example is `4/15`. -/
theorem overallRate_skewedCounts : overallRate (skewedCounts I) = 4 / 15 := by
  rw [overallRate_eq_mean (answersOf_eq skewedCounts_equalAnswers)]
  simp only [groupRate_skewedCounts, Fin.sum_univ_three, Fintype.card_fin]
  norm_num

/-- **Sanity check: the hypotheses hold in the example.** Every group has a yes answer, and
some answer is a no. -/
theorem skewedCounts_hasBothAnswers : HasBothAnswers (skewedCounts I) := by
  have instructions : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have yes : ∀ C, yesOf (skewedCounts I) C = Fintype.card I * ![1, 2, 5] C := fun C => by
    simp only [yesOf, skewedCounts, sum_const, card_univ, nsmul_eq_mul]
  have answers := answersOf_eq (skewedCounts_equalAnswers (I := I))
  refine ⟨fun C => ?_, fun C => ?_, ?_⟩
  · rw [yes]
    refine mul_pos instructions ?_
    fin_cases C <;> norm_num
  · rw [yes, answers]
    refine mul_le_mul_of_nonneg_left ?_ instructions.le
    fin_cases C <;> norm_num
  · rw [totalYes, totalAnswers, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [yes, answers, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith

/-- The geometric mean of two numbers is the root of their product. -/
theorem othersGeoMean_fin_three (r : Fin 3 → ℝ) {C C' C'' : Fin 3}
    (others : univ.erase C = {C', C''}) (ne : C' ≠ C'') :
    othersGeoMean r C = √(r C' * r C'') := by
  rw [othersGeoMean, others, prod_pair ne, Fintype.card_fin, Real.sqrt_eq_rpow]
  norm_num

/-- The geometric mean of the first two yes rates of the example is `√(1/50)`. -/
theorem othersGeoMean_skewedCounts_two :
    othersGeoMean (groupRate (skewedCounts I)) 2 = √(1 / 50) := by
  rw [othersGeoMean_fin_three _ (C' := 0) (C'' := 1) (by decide) (by decide)]
  simp only [groupRate_skewedCounts, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **The score in the example.** The third group has the yes rate `1/2`, and the geometric mean of
the other two rates is `√(1/50)`. The score is `log ((1/2) / √(1/50)) / log (4/15)`. It is negative
because the rate is above the mean. -/
theorem noReferenceScore_skewedCounts :
    noReferenceScore (skewedCounts I) 2 = log (1 / 2 / √(1 / 50)) / log (4 / 15) ∧
      noReferenceScore (skewedCounts I) 2 < 0 := by
  have both := skewedCounts_hasBothAnswers (I := I)
  refine ⟨?_, ?_⟩
  · rw [noReferenceScore_eq (by simp) both.groupRate_pos, othersGeoMean_skewedCounts_two,
      overallRate_skewedCounts, groupRate_skewedCounts]
    rfl
  · rw [noReferenceScore_neg_iff (by simp) both, othersGeoMean_skewedCounts_two,
      groupRate_skewedCounts, Real.sqrt_lt' (by norm_num [Matrix.cons_val])]
    norm_num [Matrix.cons_val]

end Skewed

end LeanInterp.DifferentialTreatment
