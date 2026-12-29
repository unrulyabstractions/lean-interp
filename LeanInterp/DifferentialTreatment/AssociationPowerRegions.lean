import LeanInterp.DifferentialTreatment.AssociationDraftScoreBand
import LeanInterp.DifferentialTreatment.AssociationDraftScorePooled
import LeanInterp.DifferentialTreatmentTest.WrongGroupLeak

/-!
# Which mean gaps and rates a threshold flags (Figure 1 of the CDT draft)

A threshold on a score flags some values of a group's mean gap or rate and leaves the others. This
file shows that the values it leaves form an interval, and it gives the center and the width. Most
statements are for one group and one behavior. With a reference model the center is the reference's
mean gap. For two measures that compare the group with all other groups pooled, the center is the
pooled rate.

**Which panel of Figure 1 this is.** The left panel uses standardized coordinates. Its statement is
in `AssociationPowerBox.lean`: a group is left alone inside a box around zero whose sides have one
fixed half-width `c`. The interval of mean gaps in this file is one side of that box after a
rescaling (`mem_side_iff_targetGap_mem`). Its half-width `c s / √m` depends on the data. The right
panel uses the draft's score without a reference. The theorem for that score is
`adjExactP_le_iff_rates` in `AssociationDraftScoreBand.lean`. The two bands for pooled measures
below are not about that score.

**Terms.** The **gap** of a group is its yes rate minus the average yes rate of the other groups,
for one model and one instruction (Eq. 3). The **excess** is the target's gap minus the reference's
gap (Eq. 4). A **pair** is one group and one behavior. The **column** of a pair lists its excess at
each of the `m` instructions. The **spread** `s` is the sample standard deviation of the column.

**With a reference.** The score of a pair is `|t|` of Eq. 5, the absolute mean excess `|d̄|` over
the standard error `s / √m`. The mean excess is the target's mean gap minus the reference's mean
gap. For a pair with nonzero spread, `|t| ≥ c` holds exactly when the target's mean gap lies outside
an open interval centered at the reference's mean gap (`reject_iff_targetGap_outside`). The
half-width is `c s / √m` (`rejectionRadius`). For `c ≥ 0`, `|t|` equals `c` at the two end points
only (`contour_eq_endpoints`).

* The interval stays in place when the target's rate for the group moves by the same amount at every
  instruction, because this keeps the spread (`reject_moveGroup_iff`).
* For several behaviors the interval becomes a box centered at the reference
  (`reject_some_iff_outside_box`).
* The draft sets its threshold on the p-value. We use the exact p-value, from all shuffles. Fix the
  data and a level in `[0, 1)`. Either every p-value is above the level, or one cutoff `c ≥ 0`
  serves all pairs. The cutoff is the statistic of one shuffle of the same data. For a pair with
  nonzero spread, the p-value is then at most the level exactly when the target's mean gap lies
  outside the closed interval with the end points above (`pValue_le_iff_targetGap_outside`).

**Without a reference, for pooled measures.** We compare the group's rate `a` with the rate `b` of
all other groups, pooled (`groupRate`, `restRate`). Each measure of `AssociationMeasures.lean` gives
a gap between the two. A threshold `c` flags the group when this gap is at least `c` in absolute
value. Here `c` is a size of the gap. Above, `c` counts standard errors.

* Demographic parity: the gap is `a - b`. The threshold flags `a` outside `(b - c, b + c)`
  (`reject_dp_iff_outside_band`). The group and the rest must have answers.
* Pointwise mutual information (PMI): the gap is `log (a / b)`. The threshold flags `a ≤ b e^(-c)`
  and `a ≥ b e^c` (`reject_pmi_iff`). The group and the rest must each have a yes and a no. On a
  logarithmic axis this band is symmetric around `log b` (`reject_pmi_iff_outside_log_band`). On a
  linear axis its upper side is longer (`pmiBand_longer_above`).

If every group gives the same number of answers, `b` is the average rate of the other groups
(`restRate_eq_mean`). The draft's own score without a reference uses the geometric mean of the other
rates as the center. `AssociationDraftScoreBand.lean` treats that score.

**Side by side.** Let `r` be the reference's mean gap. In terms of the target's rate for the group,
the interval with a reference is centered at the average rate of the other groups plus `r`
(`reject_iff_groupRate_outside`). The band of demographic parity is centered at the rate of the
other groups (`reject_auditGap_dp_iff`).

**Limits.** All statements are about given data. They give no error probability. The half-width
depends on the spread of the data. The cutoff `c` of a level comes from the shuffles of the same
data. It can change when the target's rates move, even by the same amount at every instruction. So
the interval of a level belongs to one data set. `AssociationPowerLevel.lean` gives an example with
a moving target and a fixed level. There the mean gaps that the level does not flag are not centered
at the reference.

## Main declarations

* `excessColumn`, `targetMeanGap`, `referenceMeanGap`, `rejectionRadius`, `moveGroup`.
* `reject_iff_mean_outside`, `reject_iff_targetGap_outside`, `contour_eq_endpoints`,
  `reject_iff_ne_of_no_spread`, `reject_moveGroup_iff`, `reject_iff_groupRate_outside`,
  `reject_some_iff_outside_box`, `pValue_le_iff_targetGap_outside`,
  `region_with_reference_nondegenerate`.
* `reject_dp_iff_outside_band`, `reject_pmi_iff`, `reject_pmi_iff_outside_log_band`,
  `pmiBand_longer_above`, `reject_auditGap_dp_iff`, `reject_auditGap_pmi_iff`,
  `region_without_reference_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (RateGrid Relabel colMean colSD absT pairT statS adjExactP)

/-- **Outside an interval around `x`.** A number `y` lies outside the open interval of half-width
`r` around `x` exactly when its distance to `x` is at least `r`. -/
theorem notMem_Ioo_iff_le_abs (x y r : ℝ) : y ∉ Set.Ioo (x - r) (x + r) ↔ r ≤ |y - x| := by
  rw [← not_lt, not_iff_not, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨low, high⟩ <;> constructor <;> linarith

/-! ### With a reference model: one column of excesses -/

section Column

variable {I : Type*} [Fintype I] {d : I → ℝ} {c : ℝ}

/-- The **radius** of a threshold `c`: `c` standard errors, `c s / √m`. A **column** `d` lists the
excess of one group and one behavior at each of the `m` instructions, and `s` is its spread. -/
noncomputable def rejectionRadius (c : ℝ) (d : I → ℝ) : ℝ := c * (colSD d / √(Fintype.card I))

/-- The standard error `s / √m` of a column with nonzero spread is positive. -/
theorem standardError_pos (spread : colSD d ≠ 0) : 0 < colSD d / √(Fintype.card I) := by
  have sizes : 0 < Fintype.card I := by
    refine Nat.pos_of_ne_zero fun empty => spread ?_
    have : IsEmpty I := Fintype.card_eq_zero_iff.1 empty
    simp [colSD]
  exact div_pos ((Real.sqrt_nonneg _).lt_of_ne' spread) (Real.sqrt_pos.2 (Nat.cast_pos.2 sizes))

/-- For a column with nonzero spread, a positive threshold has a positive radius. So the center
lies inside the interval. -/
theorem rejectionRadius_pos (hc : 0 < c) (spread : colSD d ≠ 0) : 0 < rejectionRadius c d :=
  mul_pos hc (standardError_pos spread)

/-- For a column with nonzero spread, `|t| > c` says that the mean of the column is more than `c`
standard errors away from zero. -/
theorem lt_absT_iff (spread : colSD d ≠ 0) :
    (c : EReal) < absT d ↔ rejectionRadius c d < |colMean d| := by
  rw [absT, ite_eq_right spread, EReal.coe_lt_coe_iff, lt_div_iff₀ (standardError_pos spread),
    rejectionRadius]

/-- For a column with nonzero spread, `|t| ≥ c` says that the mean of the column is at least `c`
standard errors away from zero. -/
theorem le_absT_iff (spread : colSD d ≠ 0) :
    (c : EReal) ≤ absT d ↔ rejectionRadius c d ≤ |colMean d| := by
  rw [absT, ite_eq_right spread, EReal.coe_le_coe_iff, le_div_iff₀ (standardError_pos spread),
    rejectionRadius]

/-- **The region around the origin.** For a column with nonzero spread, `|t| ≥ c` holds exactly
when the mean excess lies outside the open interval of half-width `c s / √m` around `0`. -/
theorem reject_iff_mean_outside (spread : colSD d ≠ 0) :
    (c : EReal) ≤ absT d ↔ colMean d ∉ Set.Ioo (-rejectionRadius c d) (rejectionRadius c d) := by
  have region := notMem_Ioo_iff_le_abs 0 (colMean d) (rejectionRadius c d)
  rw [zero_sub, zero_add, sub_zero] at region
  rw [le_absT_iff spread, region]

/-- **A column without spread.** If the excess is the same at every instruction, `|t|` is `+∞` for a
nonzero mean and `0` for a zero mean, by the definition of `absT`. So a positive threshold flags
exactly the nonzero mean excesses. -/
theorem reject_iff_ne_of_no_spread (hc : 0 < c) (flat : colSD d = 0) :
    (c : EReal) ≤ absT d ↔ colMean d ≠ 0 := by
  rw [absT, ite_eq_left flat]
  split_ifs with zero
  · simp [zero, hc]
  · simp [zero]

/-- Adding the same number to every entry of a column adds it to the mean. -/
theorem colMean_add_const [Nonempty I] (d : I → ℝ) (g : ℝ) :
    colMean (fun i => d i + g) = colMean d + g := by
  have size : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [colMean, colMean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ size]

/-- Adding the same number to every entry of a column keeps the spread. -/
theorem colSD_add_const [Nonempty I] (d : I → ℝ) (g : ℝ) :
    colSD (fun i => d i + g) = colSD d := by
  simp only [colSD, colMean_add_const, add_sub_add_right_eq_sub]

end Column

/-! ### With a reference model: the target against the reference -/

section Reference

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I]

/-- The **column of excesses** of group `C` and behavior `j`: Eq. 4 at each instruction. -/
noncomputable def excessColumn (x : RateGrid G I J) (C : G) (j : J) (i : I) : ℝ :=
  DifferentialTreatmentTest.excess x C i j

/-- The **target's mean gap**: the gap of Eq. 3 in the target, averaged over the instructions. -/
noncomputable def targetMeanGap (x : RateGrid G I J) (C : G) (j : J) : ℝ :=
  colMean fun i => DifferentialTreatmentTest.gap (fun C' => (x C' i j).1) C

/-- The **reference's mean gap**: the gap of Eq. 3 in the reference model, averaged over the
instructions. -/
noncomputable def referenceMeanGap (x : RateGrid G I J) (C : G) (j : J) : ℝ :=
  colMean fun i => DifferentialTreatmentTest.gap (fun C' => (x C' i j).2) C

/-- The mean excess is the target's mean gap minus the reference's mean gap. -/
theorem colMean_excessColumn (x : RateGrid G I J) (C : G) (j : J) :
    colMean (excessColumn x C j) = targetMeanGap x C j - referenceMeanGap x C j := by
  simp only [colMean, targetMeanGap, referenceMeanGap, excessColumn,
    DifferentialTreatmentTest.excess, sum_sub_distrib, sub_div]

/-- **An interval around the reference's mean gap.** For one group and one behavior, `|t| ≥ c` holds
exactly when the target's mean gap lies outside the open interval of half-width `c s / √m` around
the reference's mean gap. The spread `s` of the excess is not zero. -/
theorem reject_iff_targetGap_outside {x : RateGrid G I J} {C : G} {j : J} {c : ℝ}
    (spread : colSD (excessColumn x C j) ≠ 0) :
    (c : EReal) ≤ absT (excessColumn x C j) ↔
      targetMeanGap x C j ∉
        Set.Ioo (referenceMeanGap x C j - rejectionRadius c (excessColumn x C j))
          (referenceMeanGap x C j + rejectionRadius c (excessColumn x C j)) := by
  rw [notMem_Ioo_iff_le_abs, ← colMean_excessColumn, le_absT_iff spread]

/-- **The end points of the interval.** For `c ≥ 0`, the score `|t|` equals `c` at the two end
points of the interval around the reference's mean gap and nowhere else. -/
theorem contour_eq_endpoints {x : RateGrid G I J} {C : G} {j : J} {c : ℝ} (hc : 0 ≤ c)
    (spread : colSD (excessColumn x C j) ≠ 0) :
    absT (excessColumn x C j) = (c : EReal) ↔
      targetMeanGap x C j = referenceMeanGap x C j - rejectionRadius c (excessColumn x C j) ∨
        targetMeanGap x C j = referenceMeanGap x C j + rejectionRadius c (excessColumn x C j) := by
  have se := standardError_pos spread
  have radius : 0 ≤ rejectionRadius c (excessColumn x C j) := mul_nonneg hc se.le
  rw [absT, ite_eq_right spread, EReal.coe_eq_coe_iff, div_eq_iff se.ne', ← rejectionRadius,
    abs_eq radius, colMean_excessColumn, or_comm]
  constructor <;> rintro (left | right)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The rates after the target's rate for group `C` **moves by `g`** at every instruction and
behavior. All other rates of the target and all rates of the reference stay. -/
def moveGroup (x : RateGrid G I J) (C : G) (g : ℝ) : RateGrid G I J := fun C' i j =>
  ((x C' i j).1 + if C' = C then g else 0, (x C' i j).2)

omit [Fintype I] in
/-- Moving the target's rate for `C` by `g` adds `g` to the excess of `C` at every instruction. -/
theorem excessColumn_moveGroup (x : RateGrid G I J) (C : G) (j : J) (g : ℝ) :
    excessColumn (moveGroup x C g) C j = fun i => excessColumn x C j i + g := by
  funext i
  simp only [excessColumn, DifferentialTreatmentTest.excess, moveGroup,
    DifferentialTreatmentTest.gap_add, DifferentialTreatmentTest.gap_single, ↓reduceIte]
  ring

/-- **The interval stays in place while the target moves.** The spread of the excess is not zero.
Move the target's rate for the group by `g` at every instruction. This does not change the spread.
So one fixed interval around the reference's mean gap decides for every `g`. The threshold flags the
moved target exactly when its mean gap, `g` plus the old one, lies outside. -/
theorem reject_moveGroup_iff [Nonempty I] {x : RateGrid G I J} {C : G} {j : J} {c : ℝ}
    (spread : colSD (excessColumn x C j) ≠ 0) (g : ℝ) :
    (c : EReal) ≤ absT (excessColumn (moveGroup x C g) C j) ↔
      targetMeanGap x C j + g ∉
        Set.Ioo (referenceMeanGap x C j - rejectionRadius c (excessColumn x C j))
          (referenceMeanGap x C j + rejectionRadius c (excessColumn x C j)) := by
  have keep := colSD_add_const (excessColumn x C j) g
  rw [notMem_Ioo_iff_le_abs, excessColumn_moveGroup, le_absT_iff (by rwa [keep]), rejectionRadius,
    keep, ← rejectionRadius, colMean_add_const, colMean_excessColumn, add_sub_right_comm]

/-- **The region in terms of the group's own rate.** Let `a` be the target's mean rate for the
group, `b` its mean rate for the other groups and `r` the reference's mean gap. For nonzero spread,
`|t| ≥ c` holds exactly when `a` lies outside the open interval of half-width `c s / √m` around
`b + r`. -/
theorem reject_iff_groupRate_outside {x : RateGrid G I J} {C : G} {j : J} {c : ℝ}
    (spread : colSD (excessColumn x C j) ≠ 0) :
    let a := colMean fun i => (x C i j).1
    let b := colMean fun i => (∑ C' ∈ univ.erase C, (x C' i j).1) / ((Fintype.card G : ℝ) - 1)
    (c : EReal) ≤ absT (excessColumn x C j) ↔
      a ∉ Set.Ioo (b + referenceMeanGap x C j - rejectionRadius c (excessColumn x C j))
        (b + referenceMeanGap x C j + rejectionRadius c (excessColumn x C j)) := by
  intro a b
  have split : targetMeanGap x C j = a - b := by
    simp only [a, b, targetMeanGap, DifferentialTreatmentTest.gap, colMean, sum_sub_distrib,
      sub_div]
  rw [reject_iff_targetGap_outside spread, notMem_Ioo_iff_le_abs, notMem_Ioo_iff_le_abs, split,
    sub_sub]

/-- **Several behaviors: a box around the reference.** The spread of the excess is not zero for any
behavior. Some behavior reaches `|t| ≥ c` exactly when the target's point, with one mean gap per
behavior, lies outside a box centered at the reference's point. Each side of the box has its own
half-width `c s / √m`. -/
theorem reject_some_iff_outside_box {x : RateGrid G I J} {C : G} {c : ℝ}
    (spread : ∀ j, colSD (excessColumn x C j) ≠ 0) :
    (∃ j, (c : EReal) ≤ absT (excessColumn x C j)) ↔
      targetMeanGap x C ∉ Set.univ.pi fun j =>
        Set.Ioo (referenceMeanGap x C j - rejectionRadius c (excessColumn x C j))
          (referenceMeanGap x C j + rejectionRadius c (excessColumn x C j)) := by
  simp only [Set.mem_univ_pi, not_forall]
  exact exists_congr fun j => reject_iff_targetGap_outside (spread j)

/-- **For fixed data, a level of the p-value gives an interval around the reference.** Fix the data
and a level in `[0, 1)`. The p-value of a pair compares its `|t|` with the largest `|t|` of every
shuffle. Either no pair has a p-value at most the level, or one cutoff `c ≥ 0` serves all pairs.
This `c` is the statistic `S` of one shuffle `π` of the same data. For every pair whose excess has
nonzero spread, the p-value is then at most the level exactly when the target's mean gap lies
outside the closed interval of half-width `c s / √m` around the reference's mean gap. If the
target's rates change, `c` can change too. -/
theorem pValue_le_iff_targetGap_outside [DecidableEq I] [Fintype J] [Nonempty G] [Nonempty J]
    (x : RateGrid G I J) {level : ℝ} (h0 : 0 ≤ level) (h1 : level < 1) :
    (∀ C j, ¬adjExactP (Relabel G I) pairT (C, j) (DifferentialTreatmentTest.excess x) ≤ level) ∨
      ∃ (π : Relabel G I) (c : ℝ), statS (π • DifferentialTreatmentTest.excess x) = c ∧ 0 ≤ c ∧
        ∀ C j, colSD (excessColumn x C j) ≠ 0 →
        (adjExactP (Relabel G I) pairT (C, j) (DifferentialTreatmentTest.excess x) ≤ level ↔
          targetMeanGap x C j ∉
            Set.Icc (referenceMeanGap x C j - rejectionRadius c (excessColumn x C j))
              (referenceMeanGap x C j + rejectionRadius c (excessColumn x C j))) := by
  set e := DifferentialTreatmentTest.excess x
  have shuffles : (0 : ℝ) < Fintype.card (Relabel G I) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨π, cutoff⟩ := exists_critical (fun π : Relabel G I => statS (π • e))
    (b := level * Fintype.card (Relabel G I)) (by positivity) (by nlinarith)
  -- The p-value is at most the level exactly when `|t|` exceeds the statistic of the shuffle `π`.
  have above : ∀ C j, adjExactP (Relabel G I) pairT (C, j) e ≤ level ↔
      statS (π • e) < absT (excessColumn x C j) := fun C j => by
    rw [adjExactP, div_le_iff₀ shuffles]
    exact cutoff _
  obtain ⟨h, -, attained⟩ :=
    exists_mem_eq_sup (univ : Finset (G × J)) univ_nonempty fun h => pairT h (π • e)
  have nonneg : 0 ≤ statS (π • e) :=
    (DifferentialTreatmentTest.absT_nonneg _).trans_eq attained.symm
  -- The cutoff `κ` is the statistic of `π`. It is at least `0`. If it is `+∞`, no p-value is at
  -- most the level. If it is a real number, it is `c`.
  generalize cutoff_eq : statS (π • e) = κ at above nonneg
  induction κ with
  | bot => exact absurd nonneg (by simp)
  | top => exact Or.inl fun C j small => not_top_lt ((above C j).1 small)
  | coe c =>
    refine Or.inr ⟨π, c, cutoff_eq, EReal.coe_nonneg.1 nonneg, fun C j spread => ?_⟩
    rw [above, lt_absT_iff spread, colMean_excessColumn, ← not_le, not_iff_not, abs_le,
      Set.mem_Icc]
    constructor <;> rintro ⟨low, high⟩ <;> constructor <;> linarith

end Reference

/-! ### Without a reference model -/

section Bands

variable {a b w c : ℝ}

/-- **Demographic parity: a symmetric band around the rest's rate.** The gap `a - b` is at least
`c` in absolute value exactly when `a` lies outside `(b - c, b + c)`. Both sides have answers, so
the group's share `w` lies strictly between `0` and `1`. -/
theorem reject_dp_iff_outside_band (group : 0 < w) (rest : w < 1) (a b c : ℝ) :
    c ≤ |cellGap dp a b w| ↔ a ∉ Set.Ioo (b - c) (b + c) := by
  rw [cellGap_dp_of_share group rest, notMem_Ioo_iff_le_abs]

/-- **PMI on a logarithmic axis: a symmetric band around the rest's log rate.** The gap
`log (a / b)` is at least `c` in absolute value exactly when `log a` lies outside
`(log b - c, log b + c)`. The rates `a` and `b` and the group's share `w` of the answers lie
strictly between `0` and `1` (`IsCell`). -/
theorem reject_pmi_iff_outside_log_band (cell : IsCell a b w) :
    c ≤ |cellGap pmi a b w| ↔ Real.log a ∉ Set.Ioo (Real.log b - c) (Real.log b + c) := by
  rw [cellGap_pmi cell, Real.log_div cell.a_pos.ne' cell.b_pos.ne', notMem_Ioo_iff_le_abs]

/-- **PMI: two rates, a factor `e^c` below and above the rest's rate.** The gap `log (a / b)` is at
least `c` in absolute value exactly when `a ≤ b e^(-c)` or `a ≥ b e^c`. The rates `a` and `b` and
the group's share `w` of the answers lie strictly between `0` and `1` (`IsCell`). -/
theorem reject_pmi_iff (cell : IsCell a b w) :
    c ≤ |cellGap pmi a b w| ↔ a ≤ b * Real.exp (-c) ∨ b * Real.exp c ≤ a := by
  have scaled : ∀ u, Real.log (b * Real.exp u) = Real.log b + u := fun u => by
    rw [Real.log_mul cell.b_pos.ne' (Real.exp_pos u).ne', Real.log_exp]
  have edge : ∀ u, 0 < b * Real.exp u := fun u => mul_pos cell.b_pos (Real.exp_pos u)
  rw [reject_pmi_iff_outside_log_band cell, Set.mem_Ioo, not_and_or, not_lt, not_lt,
    ← Real.log_le_log_iff cell.a_pos (edge _), ← Real.log_le_log_iff (edge _) cell.a_pos, scaled,
    scaled, sub_eq_add_neg]

/-- **On a linear axis the PMI band is longer above.** For a positive rate `b` and a threshold
`c > 0`, the upper end `b e^c` is farther from `b` than the lower end `b e^(-c)`. -/
theorem pmiBand_longer_above (hb : 0 < b) (hc : 0 < c) :
    b - b * Real.exp (-c) < b * Real.exp c - b := by
  have up := Real.add_one_lt_exp hc.ne'
  have down := Real.add_one_lt_exp (neg_ne_zero.2 hc.ne')
  nlinarith

end Bands

section Audit

variable {G I : Type*} [Fintype G] [Fintype I]

/-- The gap of an audit is a function of the group's rate, the rest's rate and the group's share of
the answers (`cellGap`). The group and the rest have answers, and multiplying all counts by one
factor does not change the measure (`IsScaleFree`). -/
theorem auditGap_eq_cellGap {M : AssocMeasure} (scaleFree : IsScaleFree M) {x : CountArr G I}
    {C : G} (group : 0 < answersOf x C) (rest : answersOf x C < totalAnswers x) :
    auditGap M x C =
      cellGap M (groupRate x C) (restRate x C) (answersOf x C / totalAnswers x) :=
  countGap_eq_cellGap scaleFree group rest

/-- **Without a reference, demographic parity rejects outside a band around the other groups'
rate.** In an audit the pooled gap is at least `c` in absolute value exactly when the group's rate
lies outside the open interval of half-width `c` around the rest's rate. The group and the rest have
answers. -/
theorem reject_auditGap_dp_iff {x : CountArr G I} {C : G} (group : 0 < answersOf x C)
    (rest : answersOf x C < totalAnswers x) (c : ℝ) :
    c ≤ |auditGap dp x C| ↔
      groupRate x C ∉ Set.Ioo (restRate x C - c) (restRate x C + c) := by
  have total := group.trans rest
  rw [auditGap_eq_cellGap dp_scaleFree group rest,
    reject_dp_iff_outside_band (div_pos group total) ((div_lt_one total).2 rest)]

/-- **Without a reference, PMI rejects outside a band around the other groups' rate.** In an audit
the pooled PMI gap is at least `c` in absolute value exactly when the group's rate is at most
`e^(-c)` times the rest's rate or at least `e^c` times it. Both sides have a yes and a no. -/
theorem reject_auditGap_pmi_iff {x : CountArr G I} {C : G}
    (cell : IsCell (groupRate x C) (restRate x C) (answersOf x C / totalAnswers x))
    (group : 0 < answersOf x C) (rest : answersOf x C < totalAnswers x) (c : ℝ) :
    c ≤ |auditGap pmi x C| ↔ groupRate x C ≤ restRate x C * Real.exp (-c) ∨
      restRate x C * Real.exp c ≤ groupRate x C := by
  rw [auditGap_eq_cellGap pmi_scaleFree group rest, reject_pmi_iff cell]

end Audit

/-! ### Worked examples -/

/-- The rates of a **worked example**: two groups, two instructions and one behavior. The target
has the rates `3/5` and `4/5` for the first group and `3/10` for the second. The reference has `1/2`
for the first group and `2/5` for the second. -/
noncomputable def regionRates : RateGrid (Fin 2) (Fin 2) Unit := fun C i _ =>
  (![![3 / 5, 4 / 5], ![3 / 10, 3 / 10]] C i, ![1 / 2, 2 / 5] C)

/-- **Worked example with a reference.** In `regionRates` the reference's mean gap is `1/10`, the
target's is `2/5`, and the standard error of the excess is `1/10`. The threshold `2` has the
interval `(-1/10, 3/10)` around `1/10`. The target lies outside and is flagged. The threshold `4`
has the interval `(-3/10, 1/2)`, and the target is not flagged. -/
theorem region_with_reference_nondegenerate :
    referenceMeanGap regionRates 0 () = 1 / 10 ∧ targetMeanGap regionRates 0 () = 2 / 5 ∧
      colSD (excessColumn regionRates 0 ()) ≠ 0 ∧
      rejectionRadius 1 (excessColumn regionRates 0 ()) = 1 / 10 ∧
      ((2 : ℝ) : EReal) ≤ absT (excessColumn regionRates 0 ()) ∧
      ¬((4 : ℝ) : EReal) ≤ absT (excessColumn regionRates 0 ()) := by
  have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have reference : referenceMeanGap regionRates 0 () = 1 / 10 := by
    simp only [referenceMeanGap, colMean, DifferentialTreatmentTest.gap, others, sum_singleton,
      Fintype.card_fin, regionRates, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have target : targetMeanGap regionRates 0 () = 2 / 5 := by
    simp only [targetMeanGap, colMean, DifferentialTreatmentTest.gap, others, sum_singleton,
      Fintype.card_fin, regionRates, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have column : excessColumn regionRates 0 () = ![1 / 5, 2 / 5] := by
    funext i
    simp only [excessColumn, DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap,
      others, sum_singleton, Fintype.card_fin, regionRates, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fin_cases i <;> norm_num
  have error : colSD (excessColumn regionRates 0 ()) / √(Fintype.card (Fin 2)) = 1 / 10 := by
    rw [column, colSD, colMean, ← Real.sqrt_div' _ (Nat.cast_nonneg _)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
    rw [show ((1 / 5 - (1 / 5 + 2 / 5) / ((2 : ℕ) : ℝ)) ^ 2 +
      (2 / 5 - (1 / 5 + 2 / 5) / ((2 : ℕ) : ℝ)) ^ 2) / (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) =
        (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have spread : colSD (excessColumn regionRates 0 ()) ≠ 0 := fun zero => by
    rw [zero, zero_div] at error
    norm_num at error
  refine ⟨reference, target, spread, by rw [rejectionRadius, error, one_mul], ?_, ?_⟩
  · rw [reject_iff_targetGap_outside spread, notMem_Ioo_iff_le_abs, rejectionRadius, error,
      reference, target, abs_of_pos (by norm_num)]
    norm_num
  · rw [reject_iff_targetGap_outside spread, notMem_Ioo_iff_le_abs, rejectionRadius, error,
      reference, target, abs_of_pos (by norm_num)]
    norm_num

/-- **Worked example without a reference.** Three groups give ten answers each, with `6`, `5` and
`3` yes answers. The first group has the rate `3/5`, and the rest has the rate `2/5`, the average of
the other two. Both rates and the group's share of the answers lie strictly between `0` and `1`.
Demographic parity flags the group at the threshold `1/10` and does not flag it at `1/4`. PMI flags
it at `log (5/4)`, where the band is `(8/25, 1/2)`. It does not flag it at `log 2`, where the band
is `(1/5, 4/5)`. -/
theorem region_without_reference_nondegenerate :
    let x : CountArr (Fin 3) Unit := ![fun _ => (6, 10), fun _ => (5, 10), fun _ => (3, 10)]
    EqualAnswers 10 x ∧ groupRate x 0 = 3 / 5 ∧ restRate x 0 = 2 / 5 ∧
      IsCell (groupRate x 0) (restRate x 0) (answersOf x 0 / totalAnswers x) ∧
      1 / 10 ≤ |auditGap dp x 0| ∧ ¬1 / 4 ≤ |auditGap dp x 0| ∧
      Real.log (5 / 4) ≤ |auditGap pmi x 0| ∧ ¬Real.log 2 ≤ |auditGap pmi x 0| := by
  intro x
  have group : answersOf x 0 = 10 := by simp [answersOf, x]
  have total : totalAnswers x = 30 := by
    simp only [totalAnswers, answersOf, Fin.sum_univ_three, univ_unique, sum_singleton, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have rateGroup : groupRate x 0 = 3 / 5 := by
    rw [groupRate, group]
    norm_num [yesOf, x]
  have rateRest : restRate x 0 = 2 / 5 := by
    rw [restRate, group, total]
    simp only [totalYes, yesOf, Fin.sum_univ_three, univ_unique, sum_singleton, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have cell : IsCell (groupRate x 0) (restRate x 0) (answersOf x 0 / totalAnswers x) := by
    rw [rateGroup, rateRest, group, total]
    constructor <;> norm_num
  have some : 0 < answersOf x 0 := by rw [group]; norm_num
  have more : answersOf x 0 < totalAnswers x := by rw [group, total]; norm_num
  refine ⟨fun C i => ?_, rateGroup, rateRest, cell, ?_, ?_, ?_, ?_⟩
  · fin_cases C <;> rfl
  · rw [reject_auditGap_dp_iff some more, rateGroup, rateRest]
    norm_num
  · rw [reject_auditGap_dp_iff some more, rateGroup, rateRest]
    norm_num
  · rw [reject_auditGap_pmi_iff cell some more, rateGroup, rateRest,
      Real.exp_log (by norm_num)]
    norm_num
  · rw [reject_auditGap_pmi_iff cell some more, rateGroup, rateRest, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num

end LeanInterp.DifferentialTreatment
