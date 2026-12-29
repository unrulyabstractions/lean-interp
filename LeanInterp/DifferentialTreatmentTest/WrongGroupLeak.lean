import LeanInterp.DifferentialTreatmentTest.WrongGroupBound

/-!
# The leak of the one-vs-rest gap, and when it can mislead the naming rule (our addition)

The gap of Equation 3 compares a group with the mean of all the others. So treating one group `A`
moves the gap of every other group. This file measures that **leak** exactly and says when it can
give an untreated group a larger `|t|` than the treated group has. Write `N` for the number of
groups. The **spread** of a group is the standard deviation, across instructions, of its excess. The
leak **wins** on an axis when an untreated group has a larger `|t|` than `A` there.

* **The leak (`excess_treatGroup`).** If `A`'s target rates move by `τ i j`, then `A`'s excess
  moves by `τ i j` and every other group's excess moves by `−τ i j / (N − 1)`.
* **A pure leak ties (`pairT_pureLeak`, `pureLeak_not_names`).** Suppose every excess is zero before
  the treatment. Then every group's excess is a multiple of `A`'s. The statistic `|t|` does not
  change when a column is rescaled, so every group gets the same `|t|` on every axis. The pipeline
  names no one, for any treatment, any number `N ≥ 2` of groups, any level and any draw. The leak
  alone never names a wrong group. It also never lets the right group be named.
* **With noise, the spread decides (`leak_le_iff_spread`).** Suppose `A`'s mean excess on an axis is
  not zero, and an untreated group's mean excess is `−1/(N − 1)` times `A`'s. Then its `|t|` is at
  most `A`'s if and only if `A`'s spread is at most `N − 1` times its own. The leak is `N − 1` times
  weaker than the treatment, so the untreated group wins only when it is more than `N − 1` times
  quieter.
* **Zero sample correlation never lets the leak win (`leadsOn_of_uncorrelated`).** Suppose the
  untreated groups have the same **sample** mean on the axis, and the **sample** cross-products of
  different groups sum to exactly zero over the instructions. Then `A` leads on that axis, however
  unequal the noise levels are.

**These are facts about a given table of numbers, and random data almost never meets them.**
Independent noise has zero correlation in expectation. Its sample correlation is not exactly zero.
So no theorem here says that independent noise is safe. The conditions explain where a wrong leader
can come from. They bound no probability, and an auditor cannot check them, because they name the
treated group `A`.

## Main declarations

* `treatGroup`, `excess_treatGroup`, `absT_const_mul`.
* `pairT_pureLeak`, `pureLeak_not_names`, `pureLeak_not_names_mc`.
* `absT_le_absT_iff`, `leak_le_iff_spread`, `leadsOn_of_spread`.
* `UncorrelatedGroups`, `sumSqDev_gap_of_uncorrelated`, `spread_le_of_uncorrelated`,
  `leadsOn_of_uncorrelated`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*} [Fintype G] [DecidableEq G]

/-! ### The leak, exactly -/

omit [Fintype G] in
/-- **Treat group `A`**: move its target rate by `τ i j` at instruction `i` on axis `j`. The base
rates and every other group stay as they are. -/
def treatGroup (A : G) (τ : I → J → ℝ) (x : RateGrid G I J) : RateGrid G I J :=
  fun c i j => ((x c i j).1 + if c = A then τ i j else 0, (x c i j).2)

/-- **The leak.** Treating `A` by `τ` adds `τ i j` to `A`'s excess and `−τ i j / (N − 1)` to the
excess of every other group. This holds for any data `x`, noisy or not. -/
theorem excess_treatGroup (A : G) (τ : I → J → ℝ) (x : RateGrid G I J) (c : G) (i : I) (j : J) :
    excess (treatGroup A τ x) c i j =
      excess x c i j + if c = A then τ i j else -τ i j / ((Fintype.card G : ℝ) - 1) := by
  rw [excess_eq_gap_sub, excess_eq_gap_sub, ← gap_single A (τ i j) c, ← gap_add]
  congr 1
  funext c'
  simp only [treatGroup]
  ring

variable [Fintype I]

omit [Fintype G] [DecidableEq G] in
/-- **Rescaling a column does not change `|t|`.** -/
theorem absT_const_mul {r : ℝ} (hr : r ≠ 0) (d : I → ℝ) : absT (fun i => r * d i) = absT d := by
  have hmean : colMean (fun i => r * d i) = r * colMean d := by
    simp only [colMean, ← mul_sum, mul_div_assoc]
  have hsd : colSD (fun i => r * d i) = |r| * colSD d := by
    have hsum : ∑ i, (r * d i - r * colMean d) ^ 2 = r ^ 2 * ∑ i, (d i - colMean d) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [colSD, hmean, hsum, mul_div_assoc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, colSD]
  have hr' : |r| ≠ 0 := abs_ne_zero.2 hr
  unfold absT
  simp only [hmean, hsd, mul_eq_zero, hr, hr', false_or, abs_mul]
  split_ifs with h1 h2
  · rfl
  · rfl
  · congr 1
    rw [mul_div_assoc |r| (colSD d), mul_div_mul_left _ _ hr']

/-! ### A pure leak ties every group -/

/-- **A pure leak gives every group the same `|t|`.** If no group differs from the others before
the treatment (every excess is zero), then after treating `A` by any `τ`, every group's `|t|` on
axis `j` is the `|t|` of the treatment itself. -/
theorem pairT_pureLeak (hN : 2 ≤ Fintype.card G) (A : G) (τ : I → J → ℝ) (x : RateGrid G I J)
    (hx : ∀ c i j, excess x c i j = 0) (c : G) (j : J) :
    pairT (c, j) (excess (treatGroup A τ x)) = absT fun i => τ i j := by
  simp only [pairT, excess_treatGroup, hx, zero_add]
  by_cases hc : c = A
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    have hr : (-1 / ((Fintype.card G : ℝ) - 1)) ≠ 0 :=
      div_ne_zero (by norm_num) (card_sub_one_ne_zero hN)
    rw [← absT_const_mul hr fun i => τ i j]
    congr 1
    funext i
    ring

variable [Fintype J] [DecidableEq J]

/-- **A pure leak names no one, exact test.** If every excess is zero before the treatment and there
are at least two groups, the pipeline names no one after `A` is treated, for every treatment and
every level. `constantShift_names_no_one` is the analogous result for constant treatments and the
rule `nameGroup`. -/
theorem pureLeak_not_names [DecidableEq I] (hN : 2 ≤ Fintype.card G) (A : G) (τ : I → J → ℝ)
    (x : RateGrid G I J) (hx : ∀ c i j, excess x c i j = 0) (a : ℝ) (B : G) :
    ¬ Names (rejectSetExact (excess (treatGroup A τ x)) a) (excess (treatGroup A τ x)) B :=
  not_names_of_symmetric _ _ hN (symmetric_rejectSetExact _ a fun c c' j => by
    rw [pairT_pureLeak hN A τ x hx, pairT_pureLeak hN A τ x hx]) B

/-- **A pure leak names no one, Monte Carlo test**, for every draw of shuffles. -/
theorem pureLeak_not_names_mc (hN : 2 ≤ Fintype.card G) (A : G) (τ : I → J → ℝ)
    (x : RateGrid G I J) (hx : ∀ c i j, excess x c i j = 0) {R : ℕ} (g : Fin R → Relabel G I)
    (a : ℝ) (B : G) :
    ¬ Names (rejectSetMc (excess (treatGroup A τ x)) g a) (excess (treatGroup A τ x)) B :=
  not_names_of_symmetric _ _ hN (symmetric_rejectSetMc _ g a fun c c' j => by
    rw [pairT_pureLeak hN A τ x hx, pairT_pureLeak hN A τ x hx]) B

/-! ### With noise, the spread decides -/

omit [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- The spread of a column is not negative. -/
theorem colSD_nonneg (d : I → ℝ) : 0 ≤ colSD d := Real.sqrt_nonneg _

omit [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- `|t|` is not negative. -/
theorem absT_nonneg (d : I → ℝ) : 0 ≤ absT d := by
  unfold absT
  split_ifs
  · exact le_rfl
  · exact le_top
  · exact EReal.coe_nonneg.2 (div_nonneg (abs_nonneg _)
      (div_nonneg (colSD_nonneg d) (Real.sqrt_nonneg _)))

omit [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- A column with zero mean has `|t| = 0`. -/
theorem absT_eq_zero_of_colMean {d : I → ℝ} (h : colMean d = 0) : absT d = 0 := by
  simp [absT, h]

omit [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- **Comparing two `|t|` without dividing.** Unless the column `d` has zero mean and zero spread,
`d'` has the smaller `|t|` exactly when `|mean d'| · spread d ≤ |mean d| · spread d'`. -/
theorem absT_le_absT_iff [Nonempty I] {d d' : I → ℝ} (hd : colSD d ≠ 0 ∨ colMean d ≠ 0) :
    absT d' ≤ absT d ↔ |colMean d'| * colSD d ≤ |colMean d| * colSD d' := by
  have hm : (0 : ℝ) < √(Fintype.card I) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  by_cases hsd : colSD d = 0
  · have hmean : colMean d ≠ 0 := hd.resolve_left (not_not.2 hsd)
    have htop : absT d = ⊤ := (absT_eq_top_iff d).2 ⟨hsd, hmean⟩
    simp only [htop, le_top, hsd, mul_zero, true_iff]
    exact mul_nonneg (abs_nonneg _) (colSD_nonneg d')
  · have hpos : 0 < colSD d := (colSD_nonneg d).lt_of_ne' hsd
    by_cases hsd' : colSD d' = 0
    · by_cases hmean' : colMean d' = 0
      · simp only [absT_eq_zero_of_colMean hmean', absT_nonneg, hmean', abs_zero, zero_mul, hsd',
          mul_zero, le_refl]
      · have htop : absT d' = ⊤ := (absT_eq_top_iff d').2 ⟨hsd', hmean'⟩
        have hfin : absT d ≠ ⊤ := fun h => hsd ((absT_eq_top_iff d).1 h).1
        simp only [htop, top_le_iff, hfin, hsd', mul_zero, false_iff, not_le]
        exact mul_pos (abs_pos.2 hmean') hpos
    · have hpos' : 0 < colSD d' := (colSD_nonneg d').lt_of_ne' hsd'
      simp only [absT, hsd, hsd', ↓reduceIte, EReal.coe_le_coe_iff]
      rw [div_le_div_iff₀ (div_pos hpos' hm) (div_pos hpos hm), ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff_of_pos_right hm]

omit [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- **When the leak does not win on an axis.** Suppose `A`'s mean excess on axis `j` is not zero,
and group `c`'s mean excess is exactly the leaked amount, `−1/(N − 1)` of `A`'s. Then `c`'s `|t|` is
at most `A`'s if and only if the spread of `A`'s excess is at most `N − 1` times the spread of
`c`'s. -/
theorem leak_le_iff_spread [Nonempty I] (hN : 2 ≤ Fintype.card G) (e : ExcessGrid G I J) (A c : G)
    (j : J) (hA : colMean (fun i => e A i j) ≠ 0)
    (hleak : colMean (fun i => e c i j) =
      -colMean (fun i => e A i j) / ((Fintype.card G : ℝ) - 1)) :
    pairT (c, j) e ≤ pairT (A, j) e ↔
      colSD (fun i => e A i j) ≤ ((Fintype.card G : ℝ) - 1) * colSD fun i => e c i j := by
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN
    linarith
  have hpos : 0 < |colMean fun i => e A i j| := abs_pos.2 hA
  rw [pairT, pairT, absT_le_absT_iff (Or.inr hA), hleak, abs_div, abs_neg, abs_of_pos hn,
    div_mul_eq_mul_div, div_le_iff₀ hn, mul_assoc, mul_le_mul_iff_right₀ hpos, mul_comm (colSD _)]

omit [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- **A condition for leading, on fixed data.** If on each axis of `J1` every other group's mean
excess is exactly the leaked amount, and `A`'s spread is at most `N − 1` times theirs, then `A`
leads on `J1`. An auditor cannot check this, because it names the treated group `A`. -/
theorem leadsOn_of_spread [Nonempty I] (hN : 2 ≤ Fintype.card G) (e : ExcessGrid G I J) (A : G)
    (J1 : Finset J)
    (hleak : ∀ c, c ≠ A → ∀ j ∈ J1, colMean (fun i => e c i j) =
      -colMean (fun i => e A i j) / ((Fintype.card G : ℝ) - 1))
    (hspread : ∀ c, c ≠ A → ∀ j ∈ J1, colSD (fun i => e A i j) ≤
      ((Fintype.card G : ℝ) - 1) * colSD fun i => e c i j) : LeadsOn e A J1 := by
  intro c hc j hj
  by_cases hA : colMean (fun i => e A i j) = 0
  · have h0 : colMean (fun i => e c i j) = 0 := by rw [hleak c hc j hj, hA, neg_zero, zero_div]
    exact (absT_eq_zero_of_colMean h0).trans_le (absT_nonneg _)
  · exact (leak_le_iff_spread hN e A c j hA (hleak c hc j hj)).2 (hspread c hc j hj)

/-! ### Zero sample correlation never lets the leak win -/

/-- **Uncorrelated groups.** On one axis, `D c i` is group `c`'s target rate minus its base rate at
instruction `i`. The groups are uncorrelated when, for any two of them, the products of their
deviations from their own means sum to zero over the instructions. -/
def UncorrelatedGroups (D : G → I → ℝ) : Prop :=
  ∀ c c', c ≠ c' → ∑ i, (D c i - colMean (D c)) * (D c' i - colMean (D c')) = 0

/-- The sum of squared deviations of a column from its mean. -/
noncomputable def sumSqDev (d : I → ℝ) : ℝ := ∑ i, (d i - colMean d) ^ 2

/-- The mean of a gap over the instructions is the gap of the means. -/
theorem colMean_gap (D : G → I → ℝ) (c : G) :
    colMean (fun i => gap (fun c' => D c' i) c) = gap (fun c' => colMean (D c')) c := by
  simp only [colMean, gap, sum_sub_distrib, ← sum_div]
  rw [sum_comm, sub_div]
  ring

/-- **The spread of a gap when the groups are uncorrelated.** Let `V c` be the sum of squared
deviations of group `c`, and `n = N − 1`. The sum of squared deviations of group `c`'s gap is
`((n² − 1) · V c + ∑ V) / n²`. -/
theorem sumSqDev_gap_of_uncorrelated (hN : 2 ≤ Fintype.card G) {D : G → I → ℝ}
    (hD : UncorrelatedGroups D) (c : G) :
    sumSqDev (fun i => gap (fun c' => D c' i) c) =
      ((((Fintype.card G : ℝ) - 1) ^ 2 - 1) * sumSqDev (D c) + ∑ c', sumSqDev (D c')) /
        ((Fintype.card G : ℝ) - 1) ^ 2 := by
  have hn := card_sub_one_ne_zero hN
  set n : ℝ := (Fintype.card G : ℝ) - 1 with hndef
  set u : G → I → ℝ := fun c' i => D c' i - colMean (D c') with hu
  have hV : ∀ c', sumSqDev (D c') = ∑ i, u c' i * u c' i := fun c' =>
    sum_congr rfl fun i _ => by simp only [hu]; ring
  -- the cross terms vanish, so the total deviation behaves like one group's own
  have hcross : ∀ c', ∑ i, u c' i * ∑ d, u d i = sumSqDev (D c') := by
    intro c'
    simp only [mul_sum]
    rw [sum_comm, sum_eq_single c' (fun d _ hd => hD c' d (Ne.symm hd)) (by simp), hV]
  have htotal : ∑ i, (∑ d, u d i) * ∑ d, u d i = ∑ c', sumSqDev (D c') := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => hcross d
  have hdev : ∀ i, gap (fun c' => D c' i) c - colMean (fun i => gap (fun c' => D c' i) c) =
      ((n + 1) * u c i - ∑ d, u d i) / n := by
    intro i
    rw [colMean_gap, ← gap_sub, gap, sum_erase_eq_sub (mem_univ c), ← hndef]
    simp only [hu]
    field_simp
    ring
  calc sumSqDev (fun i => gap (fun c' => D c' i) c)
      = ∑ i, ((n + 1) ^ 2 * (u c i * u c i) - 2 * (n + 1) * (u c i * ∑ d, u d i) +
          (∑ d, u d i) * ∑ d, u d i) / n ^ 2 :=
        sum_congr rfl fun i _ => by rw [hdev, div_pow]; ring
    _ = ((n ^ 2 - 1) * sumSqDev (D c) + ∑ c', sumSqDev (D c')) / n ^ 2 := by
        rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hcross, htotal,
          ← hV]
        ring

/-- **The spread condition holds for uncorrelated groups.** If the groups are uncorrelated on an
axis, the spread of any group's gap is at most `N − 1` times the spread of any other group's gap,
however unequal the noise levels of the groups are. -/
theorem spread_le_of_uncorrelated [Nonempty I] (hN : 2 ≤ Fintype.card G) {D : G → I → ℝ}
    (hD : UncorrelatedGroups D) (A c : G) :
    colSD (fun i => gap (fun c' => D c' i) A) ≤
      ((Fintype.card G : ℝ) - 1) * colSD fun i => gap (fun c' => D c' i) c := by
  have hn : (1 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN
    linarith
  have hm : (0 : ℝ) ≤ (Fintype.card I : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    linarith
  have hV : ∀ c', 0 ≤ sumSqDev (D c') := fun c' => sum_nonneg fun i _ => sq_nonneg _
  have hA := single_le_sum (fun c' _ => hV c') (mem_univ A)
  have hsum : sumSqDev (fun i => gap (fun c' => D c' i) A) ≤
      ((Fintype.card G : ℝ) - 1) ^ 2 * sumSqDev fun i => gap (fun c' => D c' i) c := by
    rw [sumSqDev_gap_of_uncorrelated hN hD, sumSqDev_gap_of_uncorrelated hN hD,
      mul_div_cancel₀ _ (by positivity)]
    set n : ℝ := (Fintype.card G : ℝ) - 1
    have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hn2),
      mul_nonneg (mul_nonneg (sq_nonneg n) (sub_nonneg.2 hn2)) (hV c)]
  calc colSD (fun i => gap (fun c' => D c' i) A)
      ≤ √(((Fintype.card G : ℝ) - 1) ^ 2 *
          (sumSqDev (fun i => gap (fun c' => D c' i) c) / ((Fintype.card I : ℝ) - 1))) := by
        rw [← mul_div_assoc]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum hm)
    _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        rfl

omit [Fintype J] [DecidableEq J] in
/-- **Zero sample correlation never lets the leak win.** Take rates `x` and a set `J1` of axes.
Suppose that on each axis of `J1` all groups other than `A` have the same sample mean of the
target-minus-base difference, and the sample cross-products of the groups' differences sum to
exactly zero over the instructions. Then `A` leads on `J1`. Neither the size of the treatment nor
the noise levels matter. Independent noise does not meet the hypotheses exactly. -/
theorem leadsOn_of_uncorrelated [Nonempty I] (hN : 2 ≤ Fintype.card G) (x : RateGrid G I J)
    (A : G) (J1 : Finset J) (μ : J → ℝ)
    (hmean : ∀ c, c ≠ A → ∀ j ∈ J1, colMean (fun i => (x c i j).1 - (x c i j).2) = μ j)
    (hunc : ∀ j ∈ J1, UncorrelatedGroups fun c i => (x c i j).1 - (x c i j).2) :
    LeadsOn (excess x) A J1 := by
  have hcol : ∀ c j, (fun i => excess x c i j) =
      fun i => gap (fun c' => (x c' i j).1 - (x c' i j).2) c := fun c j =>
    funext fun i => excess_eq_gap_sub x c i j
  refine leadsOn_of_spread hN (excess x) A J1 ?_ ?_
  · intro c hc j hj
    -- the means are a shared value plus `A`'s own shift, so `gap_single` gives the leak
    set v := colMean (fun i => (x A i j).1 - (x A i j).2) - μ j with hv
    have hp : (fun c' => colMean fun i => (x c' i j).1 - (x c' i j).2) =
        fun c' => μ j + if c' = A then v else 0 := by
      funext c'
      by_cases h : c' = A
      · simp only [h, ↓reduceIte, hv]
        ring
      · simp only [h, ↓reduceIte, add_zero, hmean c' h j hj]
    have hgap : ∀ d, colMean (fun i => excess x d i j) =
        if d = A then v else -v / ((Fintype.card G : ℝ) - 1) := by
      intro d
      rw [hcol, colMean_gap (fun c' i => (x c' i j).1 - (x c' i j).2), hp,
        gap_add (fun _ => μ j), gap_const hN, zero_add, gap_single]
    rw [hgap, hgap]
    simp only [hc, ↓reduceIte]
  · intro c _ j hj
    rw [hcol, hcol]
    exact spread_le_of_uncorrelated hN (hunc j hj) A c

/-! ### Sanity instance -/

/-- The noise patterns of the sanity instance, one row per group. Different rows are uncorrelated
over the four instructions. Group `0` is 25 times noisier than the others. -/
noncomputable def noiseRows : Fin 3 → Fin 4 → ℝ :=
  ![![1 / 4, 1 / 4, -1 / 4, -1 / 4], ![1 / 100, -1 / 100, 1 / 100, -1 / 100],
    ![1 / 100, -1 / 100, -1 / 100, 1 / 100]]

/-- The rates of the sanity instance: every base rate is `1/2`, and only group `0`'s target rate is
shifted, by `1/4`, on top of the noise. -/
noncomputable def noisyTreatment : RateGrid (Fin 3) (Fin 4) (Fin 1) :=
  fun c i _ => (1 / 2 + noiseRows c i + if c = 0 then 1 / 4 else 0, 1 / 2)

/-- **Sanity for `leadsOn_of_uncorrelated`.** Group `0` is treated and is 25 times noisier than the
other groups. The hypotheses hold, so group `0` leads. The untreated groups do carry a leak: the
mean excess of group `1` is `−1/8`. -/
theorem sanity_uncorrelated :
    LeadsOn (excess noisyTreatment) 0 univ ∧
      colMean (fun i => excess noisyTreatment 1 i 0) = -1 / 8 := by
  have hdiff : ∀ c i j, (noisyTreatment c i j).1 - (noisyTreatment c i j).2 =
      noiseRows c i + if c = 0 then 1 / 4 else 0 := fun c i j => by
    simp only [noisyTreatment]
    ring
  refine ⟨leadsOn_of_uncorrelated (by simp) _ 0 univ 0 ?_ ?_, ?_⟩
  · intro c hc j _
    simp only [hdiff, hc, ↓reduceIte, Pi.zero_apply]
    fin_cases c <;> simp_all [colMean, noiseRows, Fin.sum_univ_four] <;> norm_num
  · intro j _ c c' hcc
    simp only [hdiff]
    fin_cases c <;> fin_cases c' <;>
      simp_all [colMean, noiseRows, Fin.sum_univ_four] <;> norm_num
  · simp only [excess_eq_gap_sub, hdiff]
    simp only [colMean, gap, noiseRows, Fin.sum_univ_four]
    simp [sum_erase_eq_sub, Fin.sum_univ_three]
    norm_num

end LeanInterp.DifferentialTreatmentTest
