import LeanInterp.DifferentialTreatment.AssociationDraftScore

/-!
# The no-reference score against the gap to the pooled rest

There are two ways to compare the nPMI of a group with the other groups. The **no-reference score**
of the CDT draft subtracts the mean nPMI of the other groups (`noReferenceScore`). The **pooled
gap** first pools the answers of the other groups and then subtracts the nPMI of the pool
(`auditGap npmiY`, the version of Aka et al. 2021 for two sides). Write `a` for the group's yes
rate and `p` for the overall yes rate. Outside the part on two groups we assume at least two groups,
a yes answer in every group and a no in some group.

| | center | value |
|---|---|---|
| no-reference score | `g`, geometric mean of the other groups' yes rates | `log (a / g) / log p` |
| pooled gap | `b`, the yes rate of the pooled rest (`restRate`) | `log (a / b) / log p` |

**The difference.** The score minus the pooled gap is `log (b / g) / log p`
(`noReferenceScore_sub_auditGap`). With equal numbers of answers, `b` is the plain mean of the other
groups' yes rates (`restRate_eq_mean`). A geometric mean is at most the plain mean, so the score is
at most the pooled gap (`noReferenceScore_le_auditGap`). They are equal exactly when all other
groups have the same yes rate (`noReferenceScore_eq_auditGap_iff`).

**Two groups.** The pooled rest is then the one other group, and both numbers agree for all counts
(`noReferenceScore_eq_auditGap_of_two`). So do the statistics and the p-values
(`noReferenceStat_eq_targetStat_of_two`, `noReference_exactPValue_eq_of_two`).

**Three groups.** They can name different groups. Take the yes rates `1/10`, `1/5` and `1/2`. The
largest absolute score is that of the third group, and the largest absolute pooled gap is that of
the first group (`score_and_pooledGap_name_different_groups`).

## Main declarations

* `restRate`, `restRate_eq_mean`, `auditGap_npmiY_eq`.
* `noReferenceScore_sub_auditGap`, `noReferenceScore_le_auditGap`,
  `noReferenceScore_eq_auditGap_iff`.
* `noReferenceScore_eq_auditGap_of_two`, `noReferenceStat_eq_targetStat_of_two`,
  `noReference_exactPValue_eq_of_two`.
* `score_and_pooledGap_name_different_groups`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open Real (log log_div)
open DifferentialTreatmentTest (Relabel exactPValue)

variable {G I J : Type*} [Fintype G] [Fintype I] {x : CountArr G I}

/-- The **yes rate of the pooled rest**: the yes answers of all other groups over their answers. -/
noncomputable def restRate (x : CountArr G I) (C : G) : ℝ :=
  (totalYes x - yesOf x C) / (totalAnswers x - answersOf x C)

/-- **The pooled gap is `log (a / b) / log p`**, for a positive yes rate `a` of the group and a
positive yes rate `b` of the pooled rest. -/
theorem auditGap_npmiY_eq {C : G} (group : 0 < groupRate x C) (rest : 0 < restRate x C) :
    auditGap npmiY x C = log (groupRate x C / restRate x C) / log (overallRate x) := by
  by_cases yes : overallRate x = 0
  · have zero : totalYes x / totalAnswers x = 0 := yes
    simp only [auditGap, countGap, npmiY, zero, yes, Real.log_zero, div_zero, sub_zero]
  have own : npmiY (yesOf x C) (answersOf x C) (totalYes x) (totalAnswers x) =
      log (groupRate x C / overallRate x) / log (overallRate x) := groupNPMI_eq x C
  have others : npmiY (totalYes x - yesOf x C) (totalAnswers x - answersOf x C) (totalYes x)
      (totalAnswers x) = log (restRate x C / overallRate x) / log (overallRate x) := by
    rw [npmiY, pmi, restRate, overallRate, div_div_div_eq]
  rw [auditGap, countGap, own, others, log_div group.ne' yes, log_div rest.ne' yes,
    log_div group.ne' rest.ne']
  ring

variable [DecidableEq G]

/-- **With equal answer shares the rate of the pooled rest is the mean of the other yes rates.** -/
theorem restRate_eq_mean {A : ℝ} (equal : ∀ C, answersOf x C = A) (C : G) :
    restRate x C = (∑ C' ∈ univ.erase C, groupRate x C') / ((Fintype.card G : ℝ) - 1) := by
  simp only [restRate, totalYes, totalAnswers, groupRate, equal, ← sum_div,
    sum_erase_eq_sub (mem_univ C), sum_const, card_univ, nsmul_eq_mul]
  rw [← sub_div, div_div, show (Fintype.card G : ℝ) * A - A = A * (Fintype.card G - 1) by ring]

omit [DecidableEq G] in
/-- With at least two groups and a yes in every group, the pooled rest has a positive yes rate. -/
theorem restRate_pos (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x) (C : G) :
    0 < restRate x C := by
  classical
  have others : (univ.erase C : Finset G).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem (mem_univ C), card_univ]; omega)
  rw [restRate, totalYes, totalAnswers, ← sum_erase_eq_sub (mem_univ C),
    ← sum_erase_eq_sub (mem_univ C)]
  exact div_pos (sum_pos (fun C' _ => both.yes_pos C') others)
    (sum_pos (fun C' _ => both.answers_pos C') others)

/-- **The difference of the two numbers** is `log (b / g) / log p`: the rate `b` of the pooled rest
over the geometric mean `g` of the other rates. The group's own rate cancels in the numerator. -/
theorem noReferenceScore_sub_auditGap (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x) (C : G) :
    noReferenceScore x C - auditGap npmiY x C =
      log (restRate x C / othersGeoMean (groupRate x) C) / log (overallRate x) := by
  have group := (both.groupRate_pos C).ne'
  have rest := restRate_pos two both C
  have mean := (othersGeoMean_pos both.groupRate_pos C).ne'
  rw [noReferenceScore_eq two both.groupRate_pos, auditGap_npmiY_eq (both.groupRate_pos C) rest,
    log_div group mean, log_div group rest.ne', log_div rest.ne' mean]
  ring

/-! ### The two means -/

section Means

variable {r : G → ℝ}

/-- The geometric mean of the others is a weighted product with the weights `1 / (N - 1)`. -/
theorem othersGeoMean_eq_prod (pos : ∀ C, 0 < r C) (C : G) :
    othersGeoMean r C = ∏ C' ∈ univ.erase C, r C' ^ (1 / ((Fintype.card G : ℝ) - 1)) :=
  (Real.finsetProd_rpow _ _ (fun C' _ => (pos C').le) _).symm

/-- The weights `1 / (N - 1)` of the other groups are positive and add up to one. -/
theorem othersWeight (two : 2 ≤ Fintype.card G) (C : G) :
    0 < 1 / ((Fintype.card G : ℝ) - 1) ∧
      ∑ _C' ∈ univ.erase C, 1 / ((Fintype.card G : ℝ) - 1) = 1 := by
  have groups : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
  have others := DifferentialTreatmentTest.card_sub_one_ne_zero two
  refine ⟨div_pos one_pos (by linarith), ?_⟩
  rw [sum_const, card_erase_of_mem (mem_univ C), card_univ, nsmul_eq_mul,
    Nat.cast_pred (by omega), mul_one_div_cancel others]

/-- **The geometric mean of the others is at most their plain mean.** -/
theorem othersGeoMean_le_mean (two : 2 ≤ Fintype.card G) (pos : ∀ C, 0 < r C) (C : G) :
    othersGeoMean r C ≤ (∑ C' ∈ univ.erase C, r C') / ((Fintype.card G : ℝ) - 1) := by
  obtain ⟨weight, total⟩ := othersWeight two C
  have means := Real.geom_mean_le_arith_mean_weighted (univ.erase C)
    (fun _ => 1 / ((Fintype.card G : ℝ) - 1)) r (fun _ _ => weight.le) total
    fun C' _ => (pos C').le
  rwa [← othersGeoMean_eq_prod pos, ← mul_sum, one_div_mul_eq_div] at means

/-- The two means are equal exactly when all other groups have the same value. -/
theorem othersGeoMean_eq_mean_iff (two : 2 ≤ Fintype.card G) (pos : ∀ C, 0 < r C) (C : G) :
    othersGeoMean r C = (∑ C' ∈ univ.erase C, r C') / ((Fintype.card G : ℝ) - 1) ↔
      ∀ C' ≠ C, ∀ C'' ≠ C, r C' = r C'' := by
  obtain ⟨weight, total⟩ := othersWeight two C
  have equality := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (univ.erase C)
    (fun _ => 1 / ((Fintype.card G : ℝ) - 1)) r (fun _ _ => weight) total fun C' _ => (pos C').le
  rw [← othersGeoMean_eq_prod pos, ← mul_sum, one_div_mul_eq_div] at equality
  rw [equality]
  simp only [mem_erase, mem_univ, and_true]

end Means

/-- **With equal answer shares the score is at most the pooled gap.** The geometric mean of the
other yes rates is at most their plain mean, and `log p` is negative. -/
theorem noReferenceScore_le_auditGap (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x) {A : ℝ}
    (equal : ∀ C, answersOf x C = A) (C : G) : noReferenceScore x C ≤ auditGap npmiY x C := by
  have : Nonempty G := ⟨C⟩
  have mean := othersGeoMean_pos both.groupRate_pos C
  rw [← sub_nonpos, noReferenceScore_sub_auditGap two both]
  refine div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ?_) both.log_overallRate_neg.le
  rw [one_le_div mean, restRate_eq_mean equal]
  exact othersGeoMean_le_mean two both.groupRate_pos C

/-- **With equal answer shares the score is the pooled gap exactly when all other groups have the
same yes rate.** -/
theorem noReferenceScore_eq_auditGap_iff (two : 2 ≤ Fintype.card G) (both : HasBothAnswers x)
    {A : ℝ} (equal : ∀ C, answersOf x C = A) (C : G) :
    noReferenceScore x C = auditGap npmiY x C ↔
      ∀ C' ≠ C, ∀ C'' ≠ C, groupRate x C' = groupRate x C'' := by
  have : Nonempty G := ⟨C⟩
  have mean := othersGeoMean_pos both.groupRate_pos C
  have rest := restRate_pos two both C
  rw [← sub_eq_zero, noReferenceScore_sub_auditGap two both, div_eq_zero_iff,
    or_iff_left both.log_overallRate_neg.ne, ← othersGeoMean_eq_mean_iff two both.groupRate_pos,
    ← restRate_eq_mean equal]
  constructor
  · intro zero
    exact ((div_eq_one_iff_eq mean.ne').1
      (Real.eq_one_of_pos_of_log_eq_zero (div_pos rest mean) zero)).symm
  · intro same
    rw [← same, div_self mean.ne', Real.log_one]

/-! ### Two groups -/

/-- **With two groups the score is the pooled gap**, for all counts. The pooled rest is the other
group. -/
theorem noReferenceScore_eq_auditGap_of_two (two : Fintype.card G = 2) (x : CountArr G I) (C : G) :
    noReferenceScore x C = auditGap npmiY x C := by
  obtain ⟨D, others⟩ : ∃ D, univ.erase C = {D} := card_eq_one.1 (by
    rw [card_erase_of_mem (mem_univ C), card_univ, two])
  have rest : ∀ f : G → ℝ, ∑ C', f C' - f C = f D := fun f => by
    rw [← sum_erase_eq_sub (mem_univ C), others, sum_singleton]
  rw [noReferenceScore, DifferentialTreatmentTest.gap, others, sum_singleton, two, auditGap,
    countGap, totalYes, totalAnswers, rest, rest]
  norm_num [groupNPMI, totalYes, totalAnswers]

section Statistic

variable [Fintype J]

/-- With two groups the statistic without a reference model is the largest absolute pooled gap of
the target. -/
theorem noReferenceStat_eq_targetStat_of_two (two : Fintype.card G = 2) (x : AuditCounts G I J) :
    noReferenceStat (targetTable x) = targetStat npmiY x :=
  sup_congr rfl fun h _ => by
    rw [noReferencePair, targetPair, noReferenceScore_eq_auditGap_of_two two]
    rfl

/-- **With two groups both statistics give the same p-value.** -/
theorem noReference_exactPValue_eq_of_two [DecidableEq I] (two : Fintype.card G = 2)
    (x : AuditCounts G I J) :
    exactPValue (Relabel G I) noReferenceStat (targetTable x) =
      exactPValue (Relabel G I) (targetStat npmiY) x := by
  rw [← funext (noReferenceStat_eq_targetStat_of_two two)]
  exact (DifferentialTreatmentTest.exactPValue_comp_equivariant (Γ := Relabel G I) targetTable
    (fun _ _ => rfl) noReferenceStat x).symm

end Statistic

/-! ### Three groups: the two numbers can name different groups -/

/-- The absolute value of `log u` is below that of `log v` when `1/v < u < v`. -/
theorem abs_log_lt_abs_log {u v : ℝ} (hu : 0 < u) (above : v⁻¹ < u) (below : u < v) :
    |log u| < |log v| := by
  have hv := hu.trans below
  have upper := Real.log_lt_log hu below
  have lower := Real.log_lt_log (inv_pos.2 hv) above
  rw [Real.log_inv] at lower
  exact (abs_lt.2 ⟨lower, upper⟩).trans_le (le_abs_self _)

/-- **The two numbers can name different groups.** Three groups give ten answers to every
instruction, of which `1`, `2` and `5` are yes. The largest absolute no-reference score is that of
the third group, whose rate is `1/2`. The largest absolute pooled gap is that of the first group,
whose rate is `1/10`. -/
theorem score_and_pooledGap_name_different_groups {I : Type*} [Fintype I] [Nonempty I] :
    (∀ C ≠ 2, |noReferenceScore (skewedCounts I) C| < |noReferenceScore (skewedCounts I) 2|) ∧
      ∀ C ≠ 0, |auditGap npmiY (skewedCounts I) C| < |auditGap npmiY (skewedCounts I) 0| := by
  have both := skewedCounts_hasBothAnswers (I := I)
  have rate := groupRate_skewedCounts (I := I)
  have equal := answersOf_eq (skewedCounts_equalAnswers (I := I))
  have scale : 0 < |log (4 / 15 : ℝ)| := abs_pos.2 (Real.log_neg (by norm_num) (by norm_num)).ne
  have score : ∀ C, |noReferenceScore (skewedCounts I) C| = |log (groupRate (skewedCounts I) C /
      othersGeoMean (groupRate (skewedCounts I)) C)| / |log (4 / 15 : ℝ)| := fun C => by
    rw [noReferenceScore_eq (by simp) both.groupRate_pos, overallRate_skewedCounts, abs_div]
  have pooled : ∀ C, |auditGap npmiY (skewedCounts I) C| = |log (groupRate (skewedCounts I) C /
      restRate (skewedCounts I) C)| / |log (4 / 15 : ℝ)| := fun C => by
    rw [auditGap_npmiY_eq (both.groupRate_pos C) (restRate_pos (by simp) both C),
      overallRate_skewedCounts, abs_div]
  -- The ratios to the geometric means are `√(1/10)`, `√(4/5)` and `√(25/2)`.
  have scoreRatio : ∀ C, groupRate (skewedCounts I) C / othersGeoMean (groupRate (skewedCounts I)) C
      = √(![1 / 10, 4 / 5, 25 / 2] C) := by
    have root : ∀ {a b t : ℝ}, 0 < a → a ^ 2 / b = t → a / √b = √t := fun {a b t} ha same => by
      rw [← same, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
    intro C
    fin_cases C
    · refine (congrArg _ (othersGeoMean_fin_three _ (C' := 1) (C'' := 2) rfl (by decide))).trans ?_
      refine root (both.groupRate_pos 0) ?_
      norm_num [rate, Matrix.cons_val]
    · refine (congrArg _ (othersGeoMean_fin_three _ (C' := 0) (C'' := 2) rfl (by decide))).trans ?_
      refine root (both.groupRate_pos 1) ?_
      norm_num [rate, Matrix.cons_val]
    · refine (congrArg _ (othersGeoMean_fin_three _ (C' := 0) (C'' := 1) rfl (by decide))).trans ?_
      refine root (both.groupRate_pos 2) ?_
      norm_num [rate, Matrix.cons_val]
  -- The ratios to the pooled rates are `2/7`, `2/3` and `10/3`.
  have pooledRatio : ∀ C, groupRate (skewedCounts I) C / restRate (skewedCounts I) C
      = ![2 / 7, 2 / 3, 10 / 3] C := by
    have sum : ∑ C, groupRate (skewedCounts I) C = 4 / 5 := by
      simp only [rate, Fin.sum_univ_three]
      norm_num [Matrix.cons_val]
    intro C
    rw [restRate_eq_mean equal, sum_erase_eq_sub (mem_univ C), sum, rate, Fintype.card_fin]
    fin_cases C <;> norm_num [Matrix.cons_val]
  have flip : |log (2 / 7 : ℝ)| = |log (7 / 2 : ℝ)| := by
    rw [show (2 / 7 : ℝ) = (7 / 2)⁻¹ by norm_num, Real.log_inv, abs_neg]
  have notLast : ∀ C : Fin 3, C ≠ 2 → C = 0 ∨ C = 1 := by decide
  have notFirst : ∀ C : Fin 3, C ≠ 0 → C = 1 ∨ C = 2 := by decide
  constructor
  · intro C other
    rw [score, score, scoreRatio, scoreRatio]
    refine div_lt_div_of_pos_right (abs_log_lt_abs_log ?_ ?_ ?_) scale
    · refine Real.sqrt_pos.2 ?_
      rcases notLast C other with rfl | rfl <;> norm_num
    · rw [← Real.sqrt_inv]
      refine Real.sqrt_lt_sqrt (by norm_num [Matrix.cons_val]) ?_
      rcases notLast C other with rfl | rfl <;> norm_num [Matrix.cons_val]
    · rcases notLast C other with rfl | rfl <;>
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [Matrix.cons_val])
  · intro C other
    rw [pooled, pooled, pooledRatio, pooledRatio]
    refine div_lt_div_of_pos_right ?_ scale
    refine lt_of_lt_of_eq (abs_log_lt_abs_log (v := 7 / 2) ?_ ?_ ?_) flip.symm <;>
      rcases notFirst C other with rfl | rfl <;> norm_num [Matrix.cons_val]

end LeanInterp.DifferentialTreatment
