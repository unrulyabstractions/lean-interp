import LeanInterp.DifferentialTreatment.AssociationDraftScoreBand

/-!
# A worked example of the two rates at a usual level

`AssociationDraftScoreBand.lean` proves that a level of the p-value gives a lower and an upper rate
for every pair of a group and a behavior. This file computes one example in full. The level is
`1/20`, one pair is flagged and two are not.

**The counts** (`lowGroupTable`). There are three groups, four instructions and one behavior. Every
group gives ten answers to every instruction. Groups `0` and `2` say yes five times and group `1`
says yes once. So the yes rates are `1/2`, `1/10` and `1/2`.

**The p-values** (`lowGroupTable_pValue`). There are `6^4 = 1296` shuffles. The p-values of the
three groups are `1/3`, `1/27` and `1/3`. The Lean kernel counts the shuffles.

**The two rates** (`rates_at_level_nondegenerate`). At the level `1/20` there is one cutoff `c > 0`
on the absolute score. The rate of group `1` lies below its lower rate. The rates of the other two
groups lie between their two rates (end points included).

**How the count works.** All groups give the same number of answers. The score of a group is then a
fixed factor times `log (s³ / (s₀ s₁ s₂))`, where `s` is the group's number of yes answers and `s₀`,
`s₁`, `s₂` are those of the three groups (`noReferenceScore_fin_three`). A shuffle keeps the factor.
So a comparison of two absolute scores is a comparison of products of whole numbers
(`ReachesScore`).

## Main declarations

* `noReferenceScore_fin_three`, `abs_log_le_abs_log_iff`.
* `lowGroupYes`, `lowGroupTable`, `lowGroupTable_hasBothAnswers`, `ReachesScore`,
  `noReferencePair_le_iff_reachesScore`, `lowGroupTable_pValue`, `lowGroupTable_name`,
  `lowGroupTable_exactPValue`.
* `rates_at_level_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open Real (log log_div log_pow)
open DifferentialTreatmentTest (Relabel adjExactP exactPValue)

/-! ### The score of three groups in whole numbers -/

/-- **The score of three groups with equally many answers.** Let `s` be the number of yes answers of
a group and `s₀`, `s₁`, `s₂` the numbers of all three groups, all positive. The score is
`log (s³ / (s₀ s₁ s₂)) / (2 log p)`. -/
theorem noReferenceScore_fin_three {I : Type*} [Fintype I] {x : CountArr (Fin 3) I} {A : ℝ}
    (some : 0 < A) (equal : ∀ C, answersOf x C = A) (yes : ∀ C, 0 < yesOf x C) (C : Fin 3) :
    noReferenceScore x C =
      log (yesOf x C ^ 3 / ∏ C', yesOf x C') / (2 * log (overallRate x)) := by
  have rate : ∀ C, 0 < groupRate x C := fun C => by
    rw [groupRate, equal]
    exact div_pos (yes C) some
  have logRate : ∀ C, log (groupRate x C) = log (yesOf x C) - log A := fun C => by
    rw [groupRate, equal, log_div (yes C).ne' some.ne']
  have all : ∑ C', log (yesOf x C') =
      log (yesOf x C) + ∑ C' ∈ univ.erase C, log (yesOf x C') :=
    (add_sum_erase _ _ (mem_univ C)).symm
  rw [noReferenceScore_eq (by simp) rate, log_div (rate C).ne' (othersGeoMean_pos rate C).ne',
    log_othersGeoMean rate, log_div (pow_pos (yes C) 3).ne' (prod_pos fun C' _ => yes C').ne',
    log_pow, Real.log_prod fun C' _ => (yes C').ne', all]
  simp only [logRate, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ C), card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm 2 (log (overallRate x)), ← div_div, div_right_comm]
  congr 1
  push_cast
  ring

/-- **Comparing two absolute logarithms without logarithms.** For positive `u` and `v`,
`|log u| ≤ |log v|` holds exactly when `u` lies between `v` and `1 / v`. -/
theorem abs_log_le_abs_log_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |log u| ≤ |log v| ↔ (v ≤ u ∧ u * v ≤ 1) ∨ (1 ≤ u * v ∧ u ≤ v) := by
  have uv := mul_pos hu hv
  rw [← Real.log_le_log_iff hv hu, ← Real.log_le_log_iff hu hv, ← Real.log_nonpos_iff uv.le,
    ← Real.log_nonneg_iff uv, Real.log_mul hu.ne' hv.ne', ← sq_le_sq, ← sub_nonpos,
    sq_sub_sq, mul_nonpos_iff, sub_nonneg, sub_nonpos, or_comm]
  tauto

/-! ### The example -/

/-- The yes answers of the example, out of ten, at every instruction: `5`, `1` and `5`. -/
def lowGroupYes : Fin 3 → ℕ := ![5, 1, 5]

/-- The **counts of the example**: three groups, four instructions, one behavior and ten answers per
group and instruction. Group `1` says yes less often than the other two. -/
def lowGroupTable : TargetTable (Fin 3) (Fin 4) Unit := fun C _ _ => (lowGroupYes C, 10)

/-- The yes answers of group `C` after the shuffle `π`, over the four instructions. -/
def shuffledYes (π : Relabel (Fin 3) (Fin 4)) (C : Fin 3) : ℕ := ∑ i, lowGroupYes ((π i)⁻¹ C)

/-- The number of yes answers of a group in the shuffled table. -/
theorem yesOf_lowGroupTable (π : Relabel (Fin 3) (Fin 4)) (C : Fin 3) :
    yesOf (questionCounts (π • lowGroupTable) ()) C = shuffledYes π C := by
  rw [shuffledYes, Nat.cast_sum]
  rfl

/-- Every group has forty answers in the shuffled table. -/
theorem answersOf_lowGroupTable (π : Relabel (Fin 3) (Fin 4)) (C : Fin 3) :
    answersOf (questionCounts (π • lowGroupTable) ()) C = 40 := by
  have constant : answersOf (questionCounts (π • lowGroupTable) ()) C =
      ∑ _i : Fin 4, (10 : ℝ) := rfl
  rw [constant, sum_const, card_univ, Fintype.card_fin]
  norm_num

/-- Every group has a yes answer after every shuffle. -/
theorem shuffledYes_pos (π : Relabel (Fin 3) (Fin 4)) (C : Fin 3) : 0 < shuffledYes π C := by
  have each : ∀ C, 0 < lowGroupYes C := by decide
  exact sum_pos (fun i _ => each _) univ_nonempty

/-- After the shuffle `π`, the absolute score of group `V` is at least the observed absolute score
of group `U`, written in whole numbers. Let `s` be the yes answers of a group and `P` the product of
the yes answers of the three groups. The scores compare as `s³ / P` and `P / s³` do. -/
def ReachesScore (U V : Fin 3) (π : Relabel (Fin 3) (Fin 4)) : Prop :=
  let P := ∏ C, shuffledYes 1 C
  let Q := ∏ C, shuffledYes π C
  (shuffledYes π V ^ 3 * P ≤ shuffledYes 1 U ^ 3 * Q ∧
      shuffledYes 1 U ^ 3 * shuffledYes π V ^ 3 ≤ P * Q) ∨
    (P * Q ≤ shuffledYes 1 U ^ 3 * shuffledYes π V ^ 3 ∧
      shuffledYes 1 U ^ 3 * Q ≤ shuffledYes π V ^ 3 * P)

instance (U V : Fin 3) (π : Relabel (Fin 3) (Fin 4)) : Decidable (ReachesScore U V π) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **The observed counts have both answers.** Every group has a yes and some answer is a no. -/
theorem lowGroupTable_hasBothAnswers (j : Unit) :
    HasBothAnswers (questionCounts lowGroupTable j) := by
  have yes : ∀ C, yesOf (questionCounts lowGroupTable j) C = ![20, 4, 20] C := fun C => by
    have count := yesOf_lowGroupTable 1 C
    rw [one_smul] at count
    refine count.trans ?_
    fin_cases C <;> norm_num [shuffledYes, lowGroupYes]
  have answers : ∀ C, answersOf (questionCounts lowGroupTable j) C = 40 := fun C => by
    have count := answersOf_lowGroupTable 1 C
    rwa [one_smul] at count
  refine ⟨fun C => ?_, fun C => ?_, ?_⟩
  · rw [yes]
    fin_cases C <;> norm_num
  · rw [yes, answers]
    fin_cases C <;> norm_num
  · simp only [totalYes, totalAnswers, yes, answers, Fin.sum_univ_three]
    norm_num [Matrix.cons_val]

/-- The absolute score of group `V` after the shuffle `π` is at least the observed one of group `U`
exactly when `ReachesScore U V π` holds. -/
theorem noReferencePair_le_iff_reachesScore (U V : Fin 3) (π : Relabel (Fin 3) (Fin 4)) :
    noReferencePair (U, ()) lowGroupTable ≤ noReferencePair (V, ()) (π • lowGroupTable) ↔
      ReachesScore U V π := by
  have score : ∀ (π : Relabel (Fin 3) (Fin 4)) C,
      noReferenceScore (questionCounts (π • lowGroupTable) ()) C =
        log ((shuffledYes π C : ℝ) ^ 3 / ((∏ C, shuffledYes π C : ℕ) : ℝ)) /
          (2 * log (overallRate (questionCounts lowGroupTable ()))) := fun π C => by
    have positive : ∀ C, 0 < yesOf (questionCounts (π • lowGroupTable) ()) C := fun C => by
      rw [yesOf_lowGroupTable]
      exact Nat.cast_pos.2 (shuffledYes_pos π C)
    have same : overallRate (questionCounts (π • lowGroupTable) ()) =
        overallRate (questionCounts lowGroupTable ()) :=
      overallRate_smul π (questionCounts lowGroupTable ())
    rw [noReferenceScore_fin_three (by norm_num) (answersOf_lowGroupTable π) positive, same,
      Nat.cast_prod]
    simp only [yesOf_lowGroupTable]
  have factor : 0 < |2 * log (overallRate (questionCounts lowGroupTable ()))| :=
    abs_pos.2 (mul_ne_zero two_ne_zero
      (lowGroupTable_hasBothAnswers ()).log_overallRate_neg.ne)
  have count : ∀ π C, (0 : ℝ) < shuffledYes π C := fun π C => Nat.cast_pos.2 (shuffledYes_pos π C)
  have product : ∀ π, (0 : ℝ) < (∏ C, shuffledYes π C : ℕ) := fun π =>
    Nat.cast_pos.2 (prod_pos fun C _ => shuffledYes_pos π C)
  have observed := score 1 U
  rw [one_smul] at observed
  rw [noReferencePair, noReferencePair, EReal.coe_le_coe_iff, observed, score, abs_div, abs_div,
    div_le_div_iff_of_pos_right factor,
    abs_log_le_abs_log_iff (div_pos (pow_pos (count 1 U) 3) (product 1))
      (div_pos (pow_pos (count π V) 3) (product π)), ReachesScore,
    div_mul_div_comm, div_le_div_iff₀ (product π) (product 1),
    div_le_div_iff₀ (product 1) (product π), div_le_one (mul_pos (product 1) (product π)),
    one_le_div (mul_pos (product 1) (product π))]
  norm_cast

set_option maxRecDepth 100000 in
/-- The number of shuffles, among `1296`, in which some absolute score reaches the observed one of
group `U`: `432`, `48` and `432` for the three groups. -/
theorem card_reachesScore : ∀ U, #{π | ∃ V, ReachesScore U V π} = ![432, 48, 432] U := by
  decide +kernel

/-- **The p-values of the example.** The p-value of a pair is the share of shuffles whose largest
absolute score is at least the absolute score of the pair. It is `1/3` for group `0`, `1/27` for
group `1` and `1/3` for group `2`. -/
theorem lowGroupTable_pValue (U : Fin 3) :
    adjExactP (Relabel (Fin 3) (Fin 4)) noReferencePair (U, ()) lowGroupTable =
      ![1 / 3, 1 / 27, 1 / 3] U := by
  have reach : ∀ π : Relabel (Fin 3) (Fin 4), noReferencePair (U, ()) lowGroupTable ≤
      DifferentialTreatmentTest.maxOver noReferencePair univ (π • lowGroupTable) ↔
        ∃ V, ReachesScore U V π := fun π => by
    refine (Finset.le_sup_iff (EReal.bot_lt_coe _)).trans ?_
    simp only [mem_univ, true_and, Prod.exists, ← noReferencePair_le_iff_reachesScore]
    exact ⟨fun ⟨V, _, reached⟩ => ⟨V, reached⟩, fun ⟨V, reached⟩ => ⟨V, (), reached⟩⟩
  have shuffles : Fintype.card (Relabel (Fin 3) (Fin 4)) = 1296 := by
    rw [Fintype.card_fun, Fintype.card_perm]
    rfl
  simp only [adjExactP, reach, card_reachesScore, shuffles]
  fin_cases U <;> norm_num

/-- **The name of the example is group `1`.** Its absolute score is the largest one, and no other
group shares it. -/
theorem lowGroupTable_name (U : Fin 3) : IsNoReferenceName lowGroupTable (U, ()) ↔ U = 1 := by
  have compare : ∀ U V, noReferencePair (U, ()) lowGroupTable ≤ noReferencePair (V, ())
      lowGroupTable ↔ ReachesScore U V 1 := fun U V => by
    rw [← noReferencePair_le_iff_reachesScore, one_smul]
  simp only [IsNoReferenceName, Prod.forall, compare]
  revert U
  decide +kernel

/-- **The p-value of the whole test** is `1/27`, the p-value of the named group. -/
theorem lowGroupTable_exactPValue :
    exactPValue (Relabel (Fin 3) (Fin 4)) noReferenceStat lowGroupTable = 1 / 27 := by
  exact (noReferenceName_pValue ((lowGroupTable_name 1).2 rfl)).symm.trans (lowGroupTable_pValue 1)

/-- **The two rates at the level `1/20`.** There is one cutoff `c > 0` for the three groups. A
p-value is at most `1/20` exactly when the group's yes rate lies outside its two rates. The rate of
group `1` lies below its lower rate. The rates of groups `0` and `2` lie between their two rates
(end points included). So the level flags group `1` and no other group. -/
theorem rates_at_level_nondegenerate :
    let x := questionCounts lowGroupTable ()
    let lower := fun c C => lowerRate (othersGeoMean (groupRate x) C) (overallRate x) c
    let upper := fun c C => upperRate (othersGeoMean (groupRate x) C) (overallRate x) c
    ∃ c : ℝ, 0 < c ∧
      (∀ C, adjExactP (Relabel (Fin 3) (Fin 4)) noReferencePair (C, ()) lowGroupTable ≤ 1 / 20 ↔
        groupRate x C < lower c C ∨ upper c C < groupRate x C) ∧
      groupRate x 1 < lower c 1 ∧
      ∀ C, C ≠ 1 → groupRate x C ∈ Set.Icc (lower c C) (upper c C) := by
  intro x lower upper
  have both : HasBothAnswers x := lowGroupTable_hasBothAnswers ()
  have rates : ∀ C, groupRate x C = ![1 / 2, 1 / 10, 1 / 2] C := fun C => by
    have yes := yesOf_lowGroupTable 1 C
    have answers := answersOf_lowGroupTable 1 C
    rw [one_smul] at yes answers
    rw [groupRate, yes, answers]
    fin_cases C <;> norm_num [shuffledYes, lowGroupYes]
  obtain ⟨c, nonneg, outside⟩ := exists_cutoff_adjExactP_le_iff_rates (by simp) lowGroupTable
    (level := 1 / 20) (by norm_num) (by norm_num)
  have flagged := fun C => outside C () both
  simp only [lowGroupTable_pValue] at flagged
  have inside : ∀ C, C ≠ 1 → groupRate x C ∈ Set.Icc (lower c C) (upper c C) := fun C other => by
    have missed := (flagged C).not.1 (by fin_cases C <;> first | exact absurd rfl other | norm_num)
    exact ⟨not_lt.1 (not_or.1 missed).1, not_lt.1 (not_or.1 missed).2⟩
  have center : ∀ C, othersGeoMean (groupRate x) C = ![√(1 / 20), 1 / 2, √(1 / 20)] C := fun C => by
    fin_cases C
    · refine (othersGeoMean_fin_three _ (C' := 1) (C'' := 2) (by decide) (by decide)).trans ?_
      norm_num [rates]
    · refine (othersGeoMean_fin_three _ (C' := 0) (C'' := 2) (by decide) (by decide)).trans ?_
      rw [rates, rates]
      exact Real.sqrt_mul_self (by norm_num)
    · refine (othersGeoMean_fin_three _ (C' := 0) (C'' := 1) (by decide) (by decide)).trans ?_
      norm_num [rates]
  -- At the cutoff zero both rates equal the center, and group `0` is not at its center.
  have positive : 0 < c := nonneg.lt_of_ne' fun zero => by
    have equal := inside 0 (by decide)
    simp only [lower, upper, zero, lowerRate, upperRate, neg_zero, Real.rpow_zero, mul_one,
      Set.Icc_self, Set.mem_singleton_iff, rates, center] at equal
    have squares := congrArg (· ^ 2) equal
    norm_num [Matrix.cons_val] at squares
  refine ⟨c, positive, fun C => outside C () both, ?_, inside⟩
  refine ((flagged 1).1 (by norm_num [Matrix.cons_val])).resolve_right fun above => ?_
  have beyond := (lt_upperRate (othersGeoMean_pos both.groupRate_pos 1) both.overallRate_pos
    both.overallRate_lt_one positive).trans above
  rw [center, rates] at beyond
  norm_num [Matrix.cons_val] at beyond

end LeanInterp.DifferentialTreatment
