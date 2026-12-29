import LeanInterp.DifferentialTreatment.AssociationPowerRegions
import LeanInterp.DifferentialTreatmentTest.SignedStatistic

/-!
# The detection region in standardized coordinates (left panel of Figure 1 of the CDT draft)

The left panel of Figure 1 has one axis per behavior. This file states what a detection threshold is
in these coordinates: a box around the origin.

**Terms.** An audit compares a target model with a reference model. Both answer the same `m`
instructions for every group, and each behavior is one yes/no question about the answers. The **rate
gap** of a group is its yes rate minus the mean yes rate of the other groups (Eq. 3 of the draft).
The **excess** is the target's rate gap minus the reference's rate gap (Eq. 4). It has one value per
group, instruction and behavior. The **column** of a group and a behavior is the list of its
excesses over the instructions. The number `t` is the mean of the column divided by `s / √m`, where
`s` is the sample standard deviation of the column, called its **spread** (Eq. 5). The statistic `S`
is the largest `|t|` over all groups and behaviors.

**The point of a group.** The coordinate of a group on an axis is its `t` for that behavior, with
its sign. So a group with `K` behaviors is one point with `K` coordinates (`standardizedPoint`). If
the target has the same rates as the reference, every excess is zero, and the point of every group
is the origin (`standardizedPoint_reference`).

**A cutoff on `|t|` is a box around the origin.** The open box of a cutoff `c` has the side
`(-c, c)` on every axis. For `c > 0` it contains the origin (`zero_mem_openBox`). Some behavior of
the group reaches `|t| ≥ c` exactly when the point lies outside this box
(`some_reject_iff_outside_box`). For a real number `c`, `S ≥ c` holds exactly when the point of some
group lies outside the box (`le_statS_iff_some_outside_box`). The box is the same for all groups.
Its sides have the same length on every axis.

**A level of the p-value is a box too, for fixed data.** A **shuffle** permutes the group labels
separately at every instruction. The p-value of a group and a behavior is the share of all shuffles
whose `S` is at least the observed `|t|`. The draft draws random shuffles, and we use all of them.
Fix the data and a level in `[0, 1)`. Then there is one cutoff `c`, and the p-value is at most the
level exactly when `|t| > c`. The inequality is strict, so the box is now closed, with the sides
`[-c, c]`. Some behavior of a group has a p-value at most the level exactly when the point of the
group lies outside this closed box (`some_pValue_le_iff_outside_box`). The cutoff `c` is the value
of `S` for one shuffle of the same data. It can be `+∞`, and then the level flags nothing. Other
data can give another cutoff.

**No condition on the spread.** If all entries of a column are equal and not zero, the spread is
zero, and `tStat` sets `t = ±∞` with the sign of the entries. If all entries are zero, `t = 0`. A
point with an infinite coordinate lies outside every box with a finite `c`. So the statements above
hold for every column.

**The interval of mean gaps is this box, rescaled.** The mean gap of a model is the average of its
rate gap over the instructions. `AssociationPowerRegions.lean` gives the values of the target's mean
gap that a threshold on `|t|` flags. For a column with spread `s ≠ 0`, `t` is the target's mean gap
minus the reference's mean gap, divided by `s / √m` (`standardizedPoint_eq_rescaled`). So `t` lies
in `(-c, c)` exactly when the target's mean gap is less than `c s / √m` away from the reference's
mean gap (`mem_side_iff_targetGap_mem`). This half-width depends on the data, and each behavior has
its own.

## Main declarations

* `standardizedPoint`, `openBox`, `closedBox`, `zero_mem_openBox`, `standardizedPoint_reference`.
* `le_absT_iff_notMem_Ioo`, `lt_absT_iff_notMem_Icc`, `some_reject_iff_outside_box`,
  `le_statS_iff_some_outside_box`, `some_pValue_le_iff_outside_box`.
* `standardizedPoint_eq_rescaled`, `mem_side_iff_targetGap_mem`.
* `twoBehaviorRates`, `box_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (RateGrid ExcessGrid Relabel colMean colSD absT tStat absT_eq_max
  pairT statS adjExactP)

/-! ### One coordinate -/

section Coordinate

variable {I : Type*} [Fintype I]

/-- **A cutoff on `|t|` is an interval around zero for `t`.** The absolute value is at least `c`
exactly when `t` lies outside the open interval `(-c, c)`. This holds for every column. -/
theorem le_absT_iff_notMem_Ioo (d : I → ℝ) (c : EReal) :
    c ≤ absT d ↔ tStat d ∉ Set.Ioo (-c) c := by
  rw [absT_eq_max, le_max_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt, EReal.le_neg, or_comm]

/-- The same equivalence with a strict inequality and the closed interval `[-c, c]`. -/
theorem lt_absT_iff_notMem_Icc (d : I → ℝ) (c : EReal) :
    c < absT d ↔ tStat d ∉ Set.Icc (-c) c := by
  rw [absT_eq_max, lt_max_iff, Set.mem_Icc, not_and_or, not_le, not_le, EReal.lt_neg_comm, or_comm]

end Coordinate

/-! ### The point of a group and the box -/

section Box

variable {G I J : Type*} [Fintype I]

/-- The **standardized point** of group `C`: one coordinate per behavior, the signed `t` of Eq. 5.
-/
noncomputable def standardizedPoint (e : ExcessGrid G I J) (C : G) (j : J) : EReal :=
  tStat fun i => e C i j

/-- The **open box** with the side `(-c, c)` on every axis. Its center is the origin. -/
noncomputable def openBox (J : Type*) (c : EReal) : Set (J → EReal) :=
  Set.univ.pi fun _ => Set.Ioo (-c) c

/-- The **closed box** with the side `[-c, c]` on every axis. -/
noncomputable def closedBox (J : Type*) (c : EReal) : Set (J → EReal) :=
  Set.univ.pi fun _ => Set.Icc (-c) c

omit [Fintype I] in
/-- For a positive cutoff the origin lies inside the open box. -/
theorem zero_mem_openBox {c : EReal} (positive : 0 < c) : (fun _ => 0) ∈ openBox J c :=
  fun _ _ => ⟨by rwa [EReal.neg_lt_comm, neg_zero], positive⟩

/-- **One group: the detection region is the outside of a box.** Some behavior of the group reaches
`|t| ≥ c` exactly when the standardized point of the group lies outside the box with the sides
`(-c, c)`. -/
theorem some_reject_iff_outside_box (e : ExcessGrid G I J) (C : G) (c : EReal) :
    (∃ j, c ≤ pairT (C, j) e) ↔ standardizedPoint e C ∉ openBox J c := by
  simp only [openBox, Set.mem_univ_pi, not_forall]
  exact exists_congr fun j => le_absT_iff_notMem_Ioo _ c

/-- **All groups share one box.** For a real cutoff `c`, the statistic `S` of Eq. 5 is at least `c`
exactly when the standardized point of some group lies outside the box. -/
theorem le_statS_iff_some_outside_box [Fintype G] [Fintype J] (e : ExcessGrid G I J) (c : ℝ) :
    (c : EReal) ≤ statS e ↔ ∃ C, standardizedPoint e C ∉ openBox J c := by
  simp only [← some_reject_iff_outside_box]
  refine (Finset.le_sup_iff (EReal.bot_lt_coe c)).trans ?_
  simp only [mem_univ, true_and, Prod.exists]

variable [Fintype G] [DecidableEq G]

/-- **Equal rates give the origin.** If the target has the rates of the reference, every coordinate
is zero. Remark: every excess is zero, so this holds by construction. -/
theorem standardizedPoint_reference {x : RateGrid G I J}
    (same : ∀ C i j, (x C i j).1 = (x C i j).2) (C : G) :
    standardizedPoint (DifferentialTreatmentTest.excess x) C = fun _ => 0 := by
  funext j
  have zero : ∀ i, DifferentialTreatmentTest.excess x C i j = 0 := fun i => by
    simp only [DifferentialTreatmentTest.excess, same, sub_self]
  simp only [standardizedPoint, zero]
  simp [tStat, colSD, colMean]

/-- **For fixed data, a level of the p-value is a box around the origin.** Fix the excesses `e` and
a level in `[0, 1)`. There is one cutoff `c ≥ 0`, the statistic `S` of one shuffle `π` of the same
data. The p-value of a pair compares its `|t|` with the `S` of every shuffle. For every group and
behavior, it is at most the level exactly when the coordinate lies outside `[-c, c]`. So some
behavior of a group has a p-value at most the level exactly when the point of the group lies outside
the closed box. If `c = +∞`, the box holds every point and the level flags nothing. -/
theorem some_pValue_le_iff_outside_box [DecidableEq I] [Fintype J] [Nonempty G] [Nonempty J]
    (e : ExcessGrid G I J) {level : ℝ} (h0 : 0 ≤ level) (h1 : level < 1) :
    ∃ (π : Relabel G I) (c : EReal), statS (π • e) = c ∧ 0 ≤ c ∧
      (∀ C j, adjExactP (Relabel G I) pairT (C, j) e ≤ level ↔
        standardizedPoint e C j ∉ Set.Icc (-c) c) ∧
      ∀ C, (∃ j, adjExactP (Relabel G I) pairT (C, j) e ≤ level) ↔
        standardizedPoint e C ∉ closedBox J c := by
  have shuffles : (0 : ℝ) < Fintype.card (Relabel G I) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨π, cutoff⟩ := exists_critical (fun π : Relabel G I => statS (π • e))
    (b := level * Fintype.card (Relabel G I)) (by positivity) (by nlinarith)
  have pair : ∀ C j, adjExactP (Relabel G I) pairT (C, j) e ≤ level ↔
      standardizedPoint e C j ∉ Set.Icc (-statS (π • e)) (statS (π • e)) := fun C j => by
    rw [adjExactP, div_le_iff₀ shuffles, standardizedPoint, ← lt_absT_iff_notMem_Icc]
    exact cutoff _
  obtain ⟨h, -, attained⟩ :=
    exists_mem_eq_sup (univ : Finset (G × J)) univ_nonempty fun h => pairT h (π • e)
  refine ⟨π, _, rfl, (DifferentialTreatmentTest.absT_nonneg _).trans_eq attained.symm, pair,
    fun C => ?_⟩
  simp only [closedBox, Set.mem_univ_pi, not_forall]
  exact exists_congr fun j => pair C j

/-! ### From standardized coordinates to mean gaps -/

/-- **A coordinate is a rescaled difference of mean gaps.** If the spread `s` of the column is not
zero, the coordinate is the target's mean gap minus the reference's mean gap, divided by
`s / √m`. -/
theorem standardizedPoint_eq_rescaled {x : RateGrid G I J} {C : G} {j : J}
    (spread : colSD (excessColumn x C j) ≠ 0) :
    standardizedPoint (DifferentialTreatmentTest.excess x) C j =
      (((targetMeanGap x C j - referenceMeanGap x C j) /
        (colSD (excessColumn x C j) / √(Fintype.card I)) : ℝ) : EReal) := by
  rw [← colMean_excessColumn]
  exact ite_eq_right spread

/-- **One side of the box, in terms of the target's mean gap.** If the spread is not zero, the
coordinate lies in `(-c, c)` exactly when the target's mean gap lies in the interval of half-width
`c s / √m` around the reference's mean gap. -/
theorem mem_side_iff_targetGap_mem {x : RateGrid G I J} {C : G} {j : J} {c : ℝ}
    (spread : colSD (excessColumn x C j) ≠ 0) :
    standardizedPoint (DifferentialTreatmentTest.excess x) C j ∈ Set.Ioo (-(c : EReal)) c ↔
      targetMeanGap x C j ∈
        Set.Ioo (referenceMeanGap x C j - rejectionRadius c (excessColumn x C j))
          (referenceMeanGap x C j + rejectionRadius c (excessColumn x C j)) := by
  rw [← not_iff_not, ← reject_iff_targetGap_outside spread]
  exact (le_absT_iff_notMem_Ioo _ _).symm

end Box

/-! ### Worked example -/

/-- The rates of a **worked example** with two behaviors, two groups and two instructions. On the
first behavior they are `regionRates`. On the second the target has the rates `1/2` and `9/10` for
the first group, and every other rate is `1/2`. -/
noncomputable def twoBehaviorRates : RateGrid (Fin 2) (Fin 2) (Fin 2) := fun C i j =>
  if j = 0 then regionRates C i () else (![![1 / 2, 9 / 10], ![1 / 2, 1 / 2]] C i, 1 / 2)

/-- **Worked example.** The first group in `twoBehaviorRates` has the excesses `1/5` and `2/5` on
the first behavior, which gives `t = 3`. On the second behavior it has the excesses `0` and `2/5`,
which gives `t = 1`. So its point is `(3, 1)`. The point lies outside the box with the sides
`(-2, 2)` and inside the box with the sides `(-4, 4)`. -/
theorem box_nondegenerate :
    standardizedPoint (DifferentialTreatmentTest.excess twoBehaviorRates) 0 =
        (fun j => ((![3, 1] j : ℝ) : EReal)) ∧
      standardizedPoint (DifferentialTreatmentTest.excess twoBehaviorRates) 0 ∉
        openBox (Fin 2) ((2 : ℝ) : EReal) ∧
      standardizedPoint (DifferentialTreatmentTest.excess twoBehaviorRates) 0 ∈
        openBox (Fin 2) ((4 : ℝ) : EReal) := by
  have others : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have columns : ∀ j i, DifferentialTreatmentTest.excess twoBehaviorRates 0 i j =
      ![![1 / 5, 2 / 5], ![0, 2 / 5]] j i := fun j i => by
    simp only [DifferentialTreatmentTest.excess, DifferentialTreatmentTest.gap, others,
      sum_singleton, Fintype.card_fin, twoBehaviorRates, regionRates]
    fin_cases j <;> fin_cases i <;> norm_num
  -- The `t` of a column with two entries `a ≠ b` is `(a + b) / |a - b|`.
  have value : ∀ a b t : ℝ, a ≠ b → 0 ≤ t → (a + b) ^ 2 = t ^ 2 * (a - b) ^ 2 → 0 ≤ a + b →
      tStat ![a, b] = (t : EReal) := fun a b t differ ht squares positive => by
    have size : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 differ)
    have error : colSD ![a, b] / √(Fintype.card (Fin 2)) = |a - b| / 2 := by
      rw [colSD, colMean, ← Real.sqrt_div' _ (Nat.cast_nonneg _)]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
      rw [show ((a - (a + b) / ((2 : ℕ) : ℝ)) ^ 2 + (b - (a + b) / ((2 : ℕ) : ℝ)) ^ 2) /
          (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (|a - b| / 2) ^ 2 by
        rw [div_pow, sq_abs]; push_cast; ring, Real.sqrt_sq (by positivity)]
    have spread : colSD ![a, b] ≠ 0 := fun zero => by
      rw [zero, zero_div] at error
      linarith
    have mean : a + b = t * |a - b| :=
      (pow_left_inj₀ positive (by positivity) two_ne_zero).1 (by rw [squares, mul_pow, sq_abs])
    have ratio : colMean ![a, b] / (|a - b| / 2) = t := by
      simp only [colMean, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fintype.card_fin, mean]
      push_cast
      field_simp
    rw [tStat, ite_eq_right spread, error, ratio]
  have point : standardizedPoint (DifferentialTreatmentTest.excess twoBehaviorRates) 0 =
      fun j => ((![3, 1] j : ℝ) : EReal) := by
    funext j
    have column : (fun i => DifferentialTreatmentTest.excess twoBehaviorRates 0 i j) =
        ![![1 / 5, 2 / 5], ![0, 2 / 5]] j := funext (columns j)
    rw [standardizedPoint, column]
    fin_cases j
    · exact value (1 / 5) (2 / 5) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact value 0 (2 / 5) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨point, fun inside => ?_, fun j _ => ?_⟩
  · have first := (inside 0 (Set.mem_univ _)).2
    rw [point, EReal.coe_lt_coe_iff] at first
    norm_num at first
  · rw [point, Set.mem_Ioo, ← EReal.coe_neg, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    fin_cases j <;> norm_num

end LeanInterp.DifferentialTreatment
