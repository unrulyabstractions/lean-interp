import LeanInterp.DifferentialTreatment.NoiseRobustnessConvergence
import LeanInterp.DifferentialTreatmentTest.Registered

/-!
# The registered permutation test gives a small p-value to a clear treatment (our addition)

The registered test of the CDT paper (Section 4.1) computes the largest standardized excess `S` over
all (group, axis) pairs and compares it with its values after random relabellings of the groups,
drawn independently at each instruction. `DifferentialTreatmentTest/Registered.lean` proves that the
test is valid. This file bounds its p-value from above on data that show a treatment.
`ConsistentDiscoveryPermutationPower.lean` turns the bound into consistency of the power.

**Idea.** Fix the data, an array `e` of excesses for `n` instructions. The treated pair `(c₀, j₀)`
has a column whose total is of order `n`, so its `|t|` is of order `√n`. A relabelling draws, at
each instruction, the excess of a uniformly random group. The excesses of the groups sum to zero at
every instruction, so a relabelled column has mean zero. By Hoeffding's inequality its total is far
smaller than `n`, except for a share of relabellings that is exponentially small in `n`. Such a
relabelled column cannot reach the observed `|t|`.

One point needs care. The statistic `|t|` divides by the spread of the column, so a column with a
tiny spread could have a large `|t|`. We therefore ask that every axis either carries excesses of
real size (`ν > 0` below) or is exactly zero.

**Results.**

* `cross_le_of_absT_le`: comparing two values of `|t|` is comparing the ratios
  `(∑ d)² / ∑ d²` of the two columns.
* `sum_perm_inv_apply`: a uniformly random relabelling draws a uniformly random group.
* `share_relabel_le`: the share of relabellings that lift one pair to the observed `|t|` is at most
  `2 exp(-n δ² ν / (32 B⁴)) + exp(-n ν² / (8 B⁴))`. Here `B` bounds the excesses, `n δ / 2` bounds
  the observed total from below, and `n ν / 2` bounds the squared excesses of the axis from below.
* `exactPValue_statS_le_sum`: the p-value is at most the sum of these shares over all pairs.
* `mcRejectProb_ge`: if the exact p-value is `p`, the Monte Carlo test with `R` relabellings
  rejects at any level `a ≥ 1 / (R + 1)` with chance at least `1 - R p`.

## Main declarations

* `sum_sq_sub_mean`, `absT_of_pos`, `cross_le_of_absT_le`.
* `uniformRelabel`, `card_filter_div_eq_testMean`, `sum_perm_inv_apply`.
* `share_relabel_le`, `share_relabel_eq_zero`, `exactPValue_statS_le_sum`.
* `exactPValue_le_one`, `mcRejectProb_le_one`, `mcRejectProb_ge`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset
open DifferentialTreatmentTest (Relabel ExcessGrid absT colMean colSD pairT statS maxOver
  exactPValue mcPValue mcRejectProb absT_eq_top_iff)

/-! ### Comparing two values of `|t|` -/

section Column

variable {I : Type*} [Fintype I]

/-- The sum of squared deviations from the mean is `∑ d² - (∑ d)² / n`. -/
theorem sum_sq_sub_mean [Nonempty I] (d : I → ℝ) :
    ∑ i, (d i - colMean d) ^ 2 = ∑ i, d i ^ 2 - (∑ i, d i) ^ 2 / Fintype.card I := by
  have n_ne : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have expand : ∀ i, (d i - colMean d) ^ 2 =
      d i ^ 2 - 2 * colMean d * d i + colMean d ^ 2 := fun i => by ring
  have parts : ∑ i, (d i - colMean d) ^ 2 =
      ∑ i, d i ^ 2 - 2 * colMean d * ∑ i, d i + Fintype.card I * colMean d ^ 2 := by
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
  rw [parts, colMean]
  field_simp
  ring

/-- **The value of `|t|` on a column with positive spread.** Write `A = ∑ d` and
`V = ∑ d² - A² / n`. With at least two instructions and `V > 0`, `|t| = √((n - 1) / n) · |A| / √V`,
a finite number. -/
theorem absT_of_pos (two : 2 ≤ Fintype.card I) {d : I → ℝ}
    (spread : 0 < ∑ i, d i ^ 2 - (∑ i, d i) ^ 2 / Fintype.card I) :
    absT d = ((√(((Fintype.card I : ℝ) - 1) / Fintype.card I) * (|∑ i, d i| /
      √(∑ i, d i ^ 2 - (∑ i, d i) ^ 2 / Fintype.card I)) : ℝ) : EReal) := by
  have _ : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have n_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 (by omega)
  have rest_pos : (0 : ℝ) < (Fintype.card I : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast two
    linarith
  have sd : colSD d = √(∑ i, d i ^ 2 - (∑ i, d i) ^ 2 / Fintype.card I) /
      √((Fintype.card I : ℝ) - 1) := by
    rw [colSD, sum_sq_sub_mean, Real.sqrt_div spread.le]
  have root_V := Real.sqrt_pos.2 spread
  have root_rest := Real.sqrt_pos.2 rest_pos
  have root_n := Real.sqrt_pos.2 n_pos
  have sd_ne : colSD d ≠ 0 := by
    rw [sd]
    exact (div_pos root_V root_rest).ne'
  rw [absT, ite_eq_right sd_ne, sd, colMean, abs_div, abs_of_pos n_pos,
    Real.sqrt_div rest_pos.le]
  congr 1
  have square : (Fintype.card I : ℝ) = √(Fintype.card I : ℝ) * √(Fintype.card I : ℝ) :=
    (Real.mul_self_sqrt n_pos.le).symm
  field_simp
  rw [Real.sq_sqrt n_pos.le]

/-- **Comparing `|t|` compares normalized totals.** Suppose column `d` has a nonzero total and
`|t|(d) ≤ |t|(d')`. Then `d'` is not the zero column, and `(∑ d)² ∑ d'² ≤ (∑ d')² ∑ d²`. In words,
`d'` has at least the ratio `(∑ d)² / ∑ d²` of `d`. We assume two or more instructions. -/
theorem cross_le_of_absT_le (two : 2 ≤ Fintype.card I) {d d' : I → ℝ} (total : ∑ i, d i ≠ 0)
    (le : absT d ≤ absT d') : 0 < ∑ i, d' i ^ 2 ∧
      (∑ i, d i) ^ 2 * ∑ i, d' i ^ 2 ≤ (∑ i, d' i) ^ 2 * ∑ i, d i ^ 2 := by
  have _ : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have n_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 (by omega)
  have mean_ne : colMean d ≠ 0 := div_ne_zero total n_pos.ne'
  have A_sq : 0 < (∑ i, d i) ^ 2 := by positivity
  -- Column `d` has a positive `|t|`, which the zero column cannot reach.
  have squares_pos : 0 < ∑ i, d' i ^ 2 := by
    refine (sum_nonneg fun i _ => sq_nonneg (d' i)).lt_of_ne fun zero => ?_
    have all_zero : d' = fun _ => 0 := funext fun i =>
      pow_eq_zero_iff two_ne_zero |>.1
        ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (d' i)).1 zero.symm i (mem_univ i))
    rw [all_zero, DifferentialTreatmentTest.absT_zero] at le
    by_cases sd : colSD d = 0
    · rw [(absT_eq_top_iff d).2 ⟨sd, mean_ne⟩] at le
      exact absurd le (by simp)
    · have sd_pos : 0 < colSD d := (Real.sqrt_nonneg _).lt_of_ne (Ne.symm sd)
      rw [absT, ite_eq_right sd] at le
      have positive : 0 < |colMean d| / (colSD d / √(Fintype.card I : ℝ)) :=
        div_pos (abs_pos.2 mean_ne) (div_pos sd_pos (Real.sqrt_pos.2 n_pos))
      exact absurd (EReal.coe_nonpos.1 le) (not_le.2 positive)
  refine ⟨squares_pos, not_lt.1 fun lt => ?_⟩
  -- If the ratio of `d'` were smaller, `d'` would have positive spread and a smaller `|t|`.
  have schwarz : (∑ i, d i) ^ 2 / Fintype.card I ≤ ∑ i, d i ^ 2 := by
    have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (d i - colMean d)
    rw [sum_sq_sub_mean] at this
    linarith
  have spread' : 0 < ∑ i, d' i ^ 2 - (∑ i, d' i) ^ 2 / Fintype.card I := by
    have scaled : (∑ i, d' i) ^ 2 * ((∑ i, d i) ^ 2 / Fintype.card I) <
        (∑ i, d i) ^ 2 * ∑ i, d' i ^ 2 :=
      (mul_le_mul_of_nonneg_left schwarz (sq_nonneg _)).trans_lt lt
    have : (∑ i, d i) ^ 2 * ((∑ i, d' i) ^ 2 / Fintype.card I) <
        (∑ i, d i) ^ 2 * ∑ i, d' i ^ 2 := by
      calc _ = (∑ i, d' i) ^ 2 * ((∑ i, d i) ^ 2 / Fintype.card I) := by ring
        _ < _ := scaled
    linarith [lt_of_mul_lt_mul_left this A_sq.le]
  rw [absT_of_pos two spread'] at le
  rcases (sub_nonneg.2 schwarz).eq_or_lt with flat | spread
  · -- Column `d` has zero spread, so its `|t|` is infinite.
    have sd : colSD d = 0 := by rw [colSD, sum_sq_sub_mean, ← flat, zero_div, Real.sqrt_zero]
    rw [(absT_eq_top_iff d).2 ⟨sd, mean_ne⟩, top_le_iff] at le
    exact EReal.coe_ne_top _ le
  · rw [absT_of_pos two spread, EReal.coe_le_coe_iff] at le
    have factor_pos : 0 < √(((Fintype.card I : ℝ) - 1) / Fintype.card I) := by
      have : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast two
      exact Real.sqrt_pos.2 (div_pos (by linarith) n_pos)
    have ratio := le_of_mul_le_mul_left le factor_pos
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 spread) (Real.sqrt_pos.2 spread')] at ratio
    have squared := pow_le_pow_left₀ (by positivity) ratio 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt spread.le, Real.sq_sqrt spread'.le]
      at squared
    have : (∑ i, d i) ^ 2 * ((∑ i, d' i) ^ 2 / Fintype.card I) =
        (∑ i, d' i) ^ 2 * ((∑ i, d i) ^ 2 / Fintype.card I) := by ring
    nlinarith

end Column

/-! ### Random relabellings -/

section Relabelling

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

/-- The **law of a uniformly random permutation** of the groups. -/
noncomputable def uniformRelabel (G : Type*) [Fintype G] [DecidableEq G] (_ : Equiv.Perm G) : ℝ :=
  1 / Fintype.card (Equiv.Perm G)

/-- The uniform law on permutations is a probability vector. -/
theorem uniformRelabel_isProbabilityVector : IsProbabilityVector (uniformRelabel G) := by
  refine ⟨fun _ => by unfold uniformRelabel; positivity, ?_⟩
  simp only [uniformRelabel, sum_const, card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **A share of relabellings is a probability** under independent uniform permutations, one per
instruction. -/
theorem card_filter_div_eq_testMean (E : Relabel G I → Prop) [DecidablePred E] :
    (#{π : Relabel G I | E π} : ℝ) / Fintype.card (Relabel G I) =
      testMean (cellLaw fun _ : I => uniformRelabel G) fun π => if E π then 1 else 0 := by
  simp only [testMean, cellLaw, uniformRelabel, prod_const, card_univ, ← mul_sum]
  rw [natCast_card_filter, Fintype.card_fun, Nat.cast_pow, one_div, inv_pow, div_eq_inv_mul]

omit [Fintype I] [DecidableEq I] in
/-- **A uniformly random permutation sends `c` to a uniformly random group.** The average of
`f (σ⁻¹ c)` over permutations is the average of `f` over the groups. -/
theorem sum_perm_inv_apply (f : G → ℝ) (c : G) :
    ∑ σ, uniformRelabel G σ * f (σ⁻¹ c) = (∑ c', f c') / Fintype.card G := by
  have G_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  -- The average does not depend on `c`: swap `c` with `c'` before relabelling.
  have same : ∀ c', ∑ σ, uniformRelabel G σ * f (σ⁻¹ c') =
      ∑ σ, uniformRelabel G σ * f (σ⁻¹ c) := fun c' => by
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap c c')) _ _ fun σ => ?_
    simp [uniformRelabel, mul_inv_rev]
  have total : ∑ c', ∑ σ, uniformRelabel G σ * f (σ⁻¹ c') = ∑ c', f c' := by
    rw [sum_comm]
    simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, uniformRelabel_isProbabilityVector.2, one_mul]
  rw [eq_div_iff G_ne, ← total, sum_congr rfl fun c' _ => same c', sum_const, card_univ,
    nsmul_eq_mul, mul_comm]

variable {J : Type*} {e : ExcessGrid G I J}

/-- **Few relabellings lift a pair to the observed `|t|`.** Let `e` be an array of excesses on
`n ≥ 2` instructions, bounded by `B > 0`, whose groups sum to zero at every instruction. Suppose the
column `d` has total at least `n δ / 2` in size, with `δ > 0` and entries bounded by `B`. Suppose
axis `j` carries excesses of real size: the group averages of `e²` add up to at least `n ν / 2`,
with `ν > 0`. Then the share of relabellings under which the pair `(c, j)` reaches `|t|(d)` is at
most `2 exp(-n δ² ν / (32 B⁴)) + exp(-n ν² / (8 B⁴))`. -/
theorem share_relabel_le (two : 2 ≤ Fintype.card I) {B δ ν : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hν : 0 < ν) (bounded : ∀ c i j, |e c i j| ≤ B) (balanced : ∀ i j, ∑ c, e c i j = 0)
    {d : I → ℝ} (d_bounded : ∀ i, |d i| ≤ B) (d_large : Fintype.card I * δ / 2 ≤ |∑ i, d i|)
    (c : G) (j : J)
    (size : Fintype.card I * ν / 2 ≤ ∑ i, (∑ c', e c' i j ^ 2) / Fintype.card G) :
    (#{π : Relabel G I | absT d ≤ absT fun i => (π • e) c i j} : ℝ) /
        Fintype.card (Relabel G I) ≤
      2 * Real.exp (-(Fintype.card I * (δ ^ 2 * ν / (32 * B ^ 4)))) +
        Real.exp (-(Fintype.card I * (ν ^ 2 / (8 * B ^ 4)))) := by
  have _ : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have n_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 (by omega)
  set n : ℝ := (Fintype.card I : ℝ)
  -- The entry drawn at instruction `i`, and its square.
  set g : I → Equiv.Perm G → ℝ := fun i σ => e (σ⁻¹ c) i j
  set h : I → Equiv.Perm G → ℝ := fun i σ => e (σ⁻¹ c) i j ^ 2
  set P : I → Equiv.Perm G → ℝ := fun _ => uniformRelabel G
  have prob : ∀ i, IsProbabilityVector (P i) := fun _ => uniformRelabel_isProbabilityVector
  have g_mem : ∀ i σ, g i σ ∈ Set.Icc (-B) B := fun i σ => abs_le.1 (bounded _ i j)
  have h_mem : ∀ i σ, h i σ ∈ Set.Icc 0 (B ^ 2) := fun i σ =>
    ⟨sq_nonneg _, sq_le_sq' (abs_le.1 (bounded _ i j)).1 (abs_le.1 (bounded _ i j)).2⟩
  have g_mean : ∀ i, testMean (P i) (g i) = 0 := fun i => by
    rw [testMean, sum_perm_inv_apply (fun c' => e c' i j) c, balanced, zero_div]
  have h_mean : ∀ i, testMean (P i) (h i) = (∑ c', e c' i j ^ 2) / Fintype.card G := fun i =>
    sum_perm_inv_apply (fun c' => e c' i j ^ 2) c
  -- Hoeffding for the total: with `s = n κ`, the squared widths add up to `4 n B²`.
  set κ := δ * √ν / (4 * B)
  have κ_pos : 0 < κ := div_pos (mul_pos hδ (Real.sqrt_pos.2 hν)) (by linarith)
  have κ_sq : κ ^ 2 = δ ^ 2 * ν / (16 * B ^ 2) := by
    simp only [κ, div_pow, mul_pow, Real.sq_sqrt hν.le]
    ring
  have g_width : ∑ _i : I, (B - -B) ^ 2 = n * (4 * B ^ 2) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  have h_width : ∑ _i : I, (B ^ 2 - 0) ^ 2 = n * B ^ 4 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  have total_bound : ∀ x : ℝ, x = -2 * (n * κ) ^ 2 / (n * (4 * B ^ 2)) →
      Real.exp x = Real.exp (-(n * (δ ^ 2 * ν / (32 * B ^ 4)))) := fun x hx => by
    rw [hx, mul_pow, κ_sq]
    congr 1
    field_simp
    ring
  have up := testMean_cellLaw_sumAtLeast_le prob g_mem (mul_pos n_pos κ_pos).le
    (by rw [g_width]; positivity)
  have down := testMean_cellLaw_sumAtMost_le prob g_mem (mul_pos n_pos κ_pos).le
    (by rw [g_width]; positivity)
  have low := testMean_cellLaw_sumAtMost_le prob h_mem (by positivity : 0 ≤ n * ν / 4)
    (by rw [h_width]; positivity)
  simp only [g_mean, sum_const_zero, zero_add, zero_sub, g_width] at up down
  rw [total_bound _ rfl] at up down
  rw [h_width, show -2 * (n * ν / 4) ^ 2 / (n * B ^ 4) = -(n * (ν ^ 2 / (8 * B ^ 4))) by
    field_simp; ring] at low
  simp only [h_mean] at low
  set V := ∑ i, (∑ c', e c' i j ^ 2) / Fintype.card G
  -- On every relabelling that lifts the pair, one of the three rare events happens.
  have cover : ∀ π : Relabel G I, (if absT d ≤ absT fun i => (π • e) c i j then (1 : ℝ) else 0) ≤
      cellSumAtLeast g (n * κ) π + cellSumAtMost g (-(n * κ)) π +
        cellSumAtMost h (V - n * ν / 4) π := fun π => by
    have ind_nonneg : 0 ≤ cellSumAtLeast g (n * κ) π ∧ 0 ≤ cellSumAtMost g (-(n * κ)) π ∧
        0 ≤ cellSumAtMost h (V - n * ν / 4) π := by
      unfold cellSumAtLeast cellSumAtMost
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
    split_ifs with lifted
    · by_contra rare
      push Not at rare
      have not_up : ¬ n * κ ≤ ∑ i, g i (π i) := fun yes => by
        have : cellSumAtLeast g (n * κ) π = 1 := ite_eq_left yes
        linarith [ind_nonneg.2.1, ind_nonneg.2.2]
      have not_down : ¬ ∑ i, g i (π i) ≤ -(n * κ) := fun yes => by
        have : cellSumAtMost g (-(n * κ)) π = 1 := ite_eq_left yes
        linarith [ind_nonneg.1, ind_nonneg.2.2]
      have not_low : ¬ ∑ i, h i (π i) ≤ V - n * ν / 4 := fun yes => by
        have : cellSumAtMost h (V - n * ν / 4) π = 1 := ite_eq_left yes
        linarith [ind_nonneg.1, ind_nonneg.2.1]
      have total_ne : ∑ i, d i ≠ 0 := fun zero => by
        rw [zero, abs_zero] at d_large
        linarith [mul_pos n_pos hδ]
      obtain ⟨-, cross⟩ := cross_le_of_absT_le two total_ne lifted
      change (∑ i, d i) ^ 2 * ∑ i, h i (π i) ≤ (∑ i, g i (π i)) ^ 2 * ∑ i, d i ^ 2 at cross
      -- The observed column is large, the relabelled total is small, the squares are not.
      have observed : n ^ 2 * δ ^ 2 / 4 ≤ (∑ i, d i) ^ 2 := by
        rw [← sq_abs (∑ i, d i)]
        have := pow_le_pow_left₀ (by positivity) d_large 2
        linarith [show (n * δ / 2) ^ 2 = n ^ 2 * δ ^ 2 / 4 by ring]
      have squares_large : n * ν / 4 < ∑ i, h i (π i) := by linarith
      have relabelled : (∑ i, g i (π i)) ^ 2 < (n * κ) ^ 2 :=
        sq_lt_sq' (by linarith) (by linarith)
      have squares_small : ∑ i, d i ^ 2 ≤ n * B ^ 2 := by
        refine (sum_le_sum fun i _ => sq_le_sq' (abs_le.1 (d_bounded i)).1
          (abs_le.1 (d_bounded i)).2).trans_eq ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
      have left : n ^ 2 * δ ^ 2 / 4 * (n * ν / 4) < (∑ i, d i) ^ 2 * ∑ i, h i (π i) :=
        (mul_lt_mul_of_pos_left squares_large (by positivity)).trans_le
          (mul_le_mul_of_nonneg_right observed (sum_nonneg fun i _ => sq_nonneg _))
      have right : (∑ i, g i (π i)) ^ 2 * ∑ i, d i ^ 2 ≤ (n * κ) ^ 2 * (n * B ^ 2) :=
        mul_le_mul relabelled.le squares_small (sum_nonneg fun i _ => sq_nonneg _)
          (sq_nonneg _)
      have equal : (n * κ) ^ 2 * (n * B ^ 2) = n ^ 2 * δ ^ 2 / 4 * (n * ν / 4) := by
        rw [mul_pow, κ_sq]
        field_simp
        ring
      linarith
    · linarith [ind_nonneg.1, ind_nonneg.2.1, ind_nonneg.2.2]
  rw [card_filter_div_eq_testMean]
  refine (sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (cover π)
    ((cellLaw_isProbabilityVector prob).1 π)).trans ?_
  simp only [mul_add, sum_add_distrib]
  simp only [testMean] at up down low
  linarith

/-- **A zero axis is never lifted.** If the excesses of axis `j` are all zero, no relabelling brings
the pair `(c, j)` to the `|t|` of a column with nonzero total. -/
theorem share_relabel_eq_zero (two : 2 ≤ Fintype.card I) {d : I → ℝ} (total : ∑ i, d i ≠ 0)
    (c : G) {j : J} (zero : ∀ c i, e c i j = 0) :
    (#{π : Relabel G I | absT d ≤ absT fun i => (π • e) c i j} : ℝ) /
      Fintype.card (Relabel G I) = 0 := by
  have none : ∀ π : Relabel G I, ¬ absT d ≤ absT fun i => (π • e) c i j := fun π le => by
    have positive := (cross_le_of_absT_le two total le).1
    simp [DifferentialTreatmentTest.Arr.smul_apply, zero] at positive
  rw [filter_eq_empty_iff.2 fun π _ => none π, card_empty, Nat.cast_zero, zero_div]

/-- **The registered p-value is at most a sum over pairs.** The p-value of the largest `|t|` is at
most the sum, over all (group, axis) pairs, of the share of relabellings that lift the pair to the
`|t|` of one observed pair `h₀`. -/
theorem exactPValue_statS_le_sum [Fintype J] (h₀ : G × J) :
    exactPValue (Relabel G I) statS e ≤ ∑ h : G × J,
      (#{π : Relabel G I | pairT h₀ e ≤ absT fun i => (π • e) h.1 i h.2} : ℝ) /
        Fintype.card (Relabel G I) := by
  classical
  rw [exactPValue, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have cover : (univ.filter fun π : Relabel G I => statS e ≤ statS (π • e)) ⊆
      univ.biUnion fun h : G × J =>
        univ.filter fun π : Relabel G I => pairT h₀ e ≤ absT fun i => (π • e) h.1 i h.2 := by
    intro π hπ
    have reach : pairT h₀ e ≤ statS (π • e) :=
      (le_sup (f := fun h => pairT h e) (mem_univ h₀)).trans (mem_filter.1 hπ).2
    have _ : Nonempty (G × J) := ⟨h₀⟩
    -- The maximum over pairs is attained by some pair.
    obtain ⟨h, -, attained⟩ := exists_mem_eq_sup (univ : Finset (G × J)) univ_nonempty
      fun h => pairT h (π • e)
    refine mem_biUnion.2 ⟨h, mem_univ h, mem_filter.2 ⟨mem_univ π, reach.trans_eq ?_⟩⟩
    exact attained
  calc ((univ.filter fun π : Relabel G I => statS e ≤ statS (π • e)).card : ℝ)
      ≤ ((univ.biUnion fun h : G × J => univ.filter fun π : Relabel G I =>
          pairT h₀ e ≤ absT fun i => (π • e) h.1 i h.2).card : ℝ) :=
        Nat.cast_le.2 (card_le_card cover)
    _ ≤ _ := by exact_mod_cast card_biUnion_le

end Relabelling

/-! ### From the exact to the Monte Carlo p-value -/

section MonteCarlo

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {α : Type*} [LinearOrder α]

/-- An exact p-value is at most `1`. -/
theorem exactPValue_le_one (T : Y → α) (y : Y) : exactPValue Γ T y ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (card_le_univ _)) (Nat.cast_nonneg _)

/-- A Monte Carlo rejection chance is at most `1`. -/
theorem mcRejectProb_le_one (T : Y → α) (y : Y) (R : ℕ) (a : ℝ) :
    mcRejectProb Γ T y R a ≤ 1 := by
  refine div_le_one_of_le₀ ((sum_le_sum fun g _ => (?_ : _ ≤ (1 : ℝ))).trans_eq ?_) (by positivity)
  · split_ifs <;> norm_num
  · simp

/-- **A small exact p-value makes the Monte Carlo test reject.** If `1 / (R + 1) ≤ a`, the Monte
Carlo test with `R` uniform relabellings rejects at level `a` with chance at least `1 - R p`, where
`p` is the exact p-value. It rejects whenever no drawn relabelling reaches the observed value. -/
theorem mcRejectProb_ge (T : Y → α) (y : Y) (R : ℕ) {a : ℝ} (ha : 1 / ((R : ℝ) + 1) ≤ a) :
    1 - R * exactPValue Γ T y ≤ mcRejectProb Γ T y R a := by
  classical
  have card_pos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  set quiet : Finset Γ := univ.filter fun γ => ¬ T y ≤ T (γ • y)
  have quiet_card : (#quiet : ℝ) = Fintype.card Γ * (1 - exactPValue Γ T y) := by
    have parts := card_filter_add_card_filter_not (s := (univ : Finset Γ))
      fun γ => T y ≤ T (γ • y)
    rw [card_univ] at parts
    rw [exactPValue, mul_sub, mul_one, mul_div_cancel₀ _ card_pos.ne', ← parts]
    push_cast
    ring
  have pValue_le : exactPValue Γ T y ≤ 1 := exactPValue_le_one T y
  -- A draw of only quiet relabellings has the smallest p-value `1 / (R + 1)`.
  have rejects : ∀ g : Fin R → Γ, (if ∀ k, g k ∈ quiet then (1 : ℝ) else 0) ≤
      if mcPValue T y g ≤ a then 1 else 0 := fun g => by
    split_ifs with all rejected
    · exact le_rfl
    · refine absurd ?_ rejected
      have none : #{k : Fin R | T y ≤ T (g k • y)} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun k _ => (mem_filter.1 (all k)).2
      simpa [mcPValue, none] using ha
    · exact zero_le_one
    · exact le_rfl
  have count : (∑ g : Fin R → Γ, if ∀ k, g k ∈ quiet then (1 : ℝ) else 0) = (#quiet : ℝ) ^ R := by
    rw [← natCast_card_filter, show (univ.filter fun g : Fin R → Γ => ∀ k, g k ∈ quiet) =
      Fintype.piFinset fun _ => quiet by ext g; simp [Fintype.mem_piFinset],
      Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  have bernoulli := one_add_mul_le_pow (a := -exactPValue Γ T y) (by linarith) R
  calc 1 - R * exactPValue Γ T y = 1 + R * -exactPValue Γ T y := by ring
    _ ≤ (1 + -exactPValue Γ T y) ^ R := bernoulli
    _ = (#quiet : ℝ) ^ R / (Fintype.card Γ : ℝ) ^ R := by
        rw [quiet_card, mul_pow, mul_div_cancel_left₀ _ (pow_pos card_pos R).ne', sub_eq_add_neg]
    _ ≤ mcRejectProb Γ T y R a := by
        rw [mcRejectProb, ← count]
        exact div_le_div_of_nonneg_right (sum_le_sum fun g _ => rejects g) (by positivity)

end MonteCarlo

end LeanInterp.DifferentialTreatment.Consistency
