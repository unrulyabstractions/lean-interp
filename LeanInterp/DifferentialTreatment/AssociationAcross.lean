import LeanInterp.DifferentialTreatment.AssociationSign

/-!
# Across cells the association measures weigh the base rate differently

An audit takes the largest gap over all pairs of a group and a question. Within one cell the
measures agree on order (`AssociationOrder.lean`). Across cells they do not, because each measure
weighs the difference `a - b` by its own function of the pooled rate `p`.

**What each size orders by**, for cells with the same share `w`:

* `dp`: by `|a - b|` (`prefers_dp_iff`).
* `kendall`: by `(a - b)² / (p (1 - p))` (`prefers_kendall_iff`).
* `tTest`: by `(a - b)² / p` (`prefers_tTest_iff`).
* `pmi`: by `|log (a / b)|`. The gap lies between `(a - b) / a` and `(a - b) / b`
  (`cellGap_pmi_bounds`).
* `npmiY`: by `|log (a / b)| / |log p|` (`cellGap_npmiY`).

So `pmi` weighs a difference by one over the rate, `tTest` by one over the root of the rate, and
`dp` not at all. `kendall` gives extra weight to rates near `0` and near `1`. When both rates of a
cell are multiplied by the same `k`, the `dp` gap is multiplied by `k`, the `tTest` gap by `√k`, and
the `pmi` gap stays (`cellGap_dp_scale`, `cellGap_tTest_scale`, `cellGap_pmi_scale`).

**The measures pick different cells.** We give pairs of cells where the largest `|dp|` and the
largest `|pmi|` are in different cells (`prefers_differ_rare`). A second pair separates `dp` from
`pmi`, `npmiY`, `kendall` and `tTest` at once (`prefers_differ_ratio`). A third separates `kendall`
from `dp`, `pmi` and `tTest` (`prefers_differ_common`).

**One cell under the shuffles.** Shuffling group labels keeps the pooled rate and the share when
every group gives equally many answers. Along such shuffles the rest's rate falls as the group's
rate rises. Every one of the ten gaps, with the sign of the normalized PMIs flipped, still rises
with the group's rate (`cellGap_lt_of_fixedMargins`). So inside one cell the measures order the
shuffled data sets the same way.

## Main declarations

* `Prefers`, `prefers_dp_iff`, `prefers_kendall_iff`, `prefers_tTest_iff`, `cellGap_kendall_sq`,
  `cellGap_tTest_sq`, `cellGap_pmi_bounds`.
* `cellGap_dp_scale`, `cellGap_pmi_scale`, `cellGap_npmiY_scale`, `cellGap_tTest_scale`.
* `prefers_differ_rare`, `prefers_differ_ratio`, `prefers_differ_common`.
* `cellGap_swap`, `cellGap_lt_of_fixedMargins`, `cellGap_le_iff_of_fixedMargins`.
-/

namespace LeanInterp.DifferentialTreatment

open Real AssocMeasure

variable {M : AssocMeasure} {a b a' b' w : ℝ}

/-! ### The weight of the base rate -/

/-- For the share `w`, the measure `M` **prefers** the cell with rates `(a, b)` to the cell with
rates `(a', b')`: the size of its gap is larger there. Over these two cells the largest `|gap|` is
then attained at `(a, b)` only. -/
def Prefers (M : AssocMeasure) (w a b a' b' : ℝ) : Prop := |cellGap M a' b' w| < |cellGap M a b w|

/-- Flipping the sign of a measure keeps its preferences. -/
theorem prefers_neg_iff : Prefers (-M) w a b a' b' ↔ Prefers M w a b a' b' := by
  rw [Prefers, Prefers, cellGap_neg, cellGap_neg, abs_neg, abs_neg]

/-- **Demographic parity orders cells by the size of the rate difference.** -/
theorem prefers_dp_iff (h : IsCell a b w) (h' : IsCell a' b' w) :
    Prefers dp w a b a' b' ↔ |a' - b'| < |a - b| := by
  rw [Prefers, cellGap_dp h, cellGap_dp h']

/-- The squared gap of Kendall's `τ_b` is `4 w (1 - w) (a - b)² / (p (1 - p))`. -/
theorem cellGap_kendall_sq (h : IsCell a b w) : cellGap kendall a b w ^ 2 =
    4 * (w * (1 - w)) * ((a - b) ^ 2 / (pooledRate a b w * (1 - pooledRate a b w))) := by
  rw [cellGap_kendall h, mul_pow, div_pow, mul_pow, sq_sqrt h.shares_pos.le,
    sq_sqrt h.pooledVar_pos.le]
  ring

/-- The squared gap of the `t`-test score is `w (1 - w) (√w + √(1 - w))² (a - b)² / p`. -/
theorem cellGap_tTest_sq (h : IsCell a b w) : cellGap tTest a b w ^ 2 =
    w * (1 - w) * (√w + √(1 - w)) ^ 2 * ((a - b) ^ 2 / pooledRate a b w) := by
  rw [cellGap_tTest h, div_pow, mul_pow, mul_pow, sq_sqrt h.shares_pos.le,
    sq_sqrt h.pooledRate_pos.le]
  ring

/-- **Kendall's `τ_b` orders cells by `(a - b)² / (p (1 - p))`**: rare and nearly universal answers
weigh more. -/
theorem prefers_kendall_iff (h : IsCell a b w) (h' : IsCell a' b' w) :
    Prefers kendall w a b a' b' ↔
      (a' - b') ^ 2 / (pooledRate a' b' w * (1 - pooledRate a' b' w)) <
        (a - b) ^ 2 / (pooledRate a b w * (1 - pooledRate a b w)) := by
  rw [Prefers, ← sq_lt_sq, cellGap_kendall_sq h, cellGap_kendall_sq h']
  exact mul_lt_mul_iff_right₀ (mul_pos (by norm_num) h.shares_pos)

/-- **The `t`-test score orders cells by `(a - b)² / p`**: rare answers weigh more. -/
theorem prefers_tTest_iff (h : IsCell a b w) (h' : IsCell a' b' w) :
    Prefers tTest w a b a' b' ↔
      (a' - b') ^ 2 / pooledRate a' b' w < (a - b) ^ 2 / pooledRate a b w := by
  rw [Prefers, ← sq_lt_sq, cellGap_tTest_sq h, cellGap_tTest_sq h']
  exact mul_lt_mul_iff_right₀ (mul_pos h.shares_pos
    (pow_pos (add_pos (sqrt_pos.2 h.w_pos) (sqrt_pos.2 h.rest_pos)) 2))

/-- **PMI weighs the rate difference by one over the rate.** The gap lies between the difference
divided by the group's rate and the difference divided by the rest's rate. -/
theorem cellGap_pmi_bounds (h : IsCell a b w) :
    (a - b) / a ≤ cellGap pmi a b w ∧ cellGap pmi a b w ≤ (a - b) / b := by
  have ratio := div_pos h.a_pos h.b_pos
  have low := one_sub_inv_le_log_of_pos ratio
  have high := log_le_sub_one_of_pos ratio
  rw [inv_div] at low
  rw [cellGap_pmi h, sub_div, sub_div, div_self h.a_pos.ne', div_self h.b_pos.ne']
  exact ⟨low, high⟩

/-! ### Multiplying both rates by the same factor -/

section Scale

variable {k : ℝ}

/-- Multiplying both rates by `k` multiplies the pooled rate by `k`. -/
theorem pooledRate_scale (k a b w : ℝ) : pooledRate (k * a) (k * b) w = k * pooledRate a b w := by
  rw [pooledRate, pooledRate]
  ring

/-- Multiplying both rates by `k` multiplies the demographic parity gap by `k`. -/
theorem cellGap_dp_scale (h : IsCell a b w) (hk : IsCell (k * a) (k * b) w) :
    cellGap dp (k * a) (k * b) w = k * cellGap dp a b w := by
  rw [cellGap_dp hk, cellGap_dp h, mul_sub]

/-- **The PMI gap does not see a common factor of the two rates.** -/
theorem cellGap_pmi_scale (h : IsCell a b w) (hk : IsCell (k * a) (k * b) w) :
    cellGap pmi (k * a) (k * b) w = cellGap pmi a b w := by
  have factor : k ≠ 0 := left_ne_zero_of_mul hk.a_pos.ne'
  rw [cellGap_pmi hk, cellGap_pmi h, mul_div_mul_left _ _ factor]

/-- With both rates multiplied by `k`, the gap of PMI over `log p(y)` keeps its numerator and has
the denominator `log (k p)`. -/
theorem cellGap_npmiY_scale (h : IsCell a b w) (hk : IsCell (k * a) (k * b) w) :
    cellGap npmiY (k * a) (k * b) w = cellGap pmi a b w / log (k * pooledRate a b w) := by
  rw [cellGap_npmiY hk, ← cellGap_pmi hk, cellGap_pmi_scale h hk, pooledRate_scale]

/-- Multiplying both rates by `k` multiplies the gap of the `t`-test score by `√k`. -/
theorem cellGap_tTest_scale (h : IsCell a b w) (hk : IsCell (k * a) (k * b) w) :
    cellGap tTest (k * a) (k * b) w = √k * cellGap tTest a b w := by
  have factor : 0 < k := pos_of_mul_pos_left hk.a_pos h.a_pos.le
  have root := (sqrt_pos.2 factor).ne'
  have rootP := (sqrt_pos.2 h.pooledRate_pos).ne'
  have square := sq_sqrt factor.le
  rw [cellGap_tTest hk, cellGap_tTest h, pooledRate_scale, sqrt_mul factor.le, ← mul_sub]
  field_simp
  rw [square]
  ring

end Scale

/-! ### The measures pick different cells -/

/-- The size of the gap of PMI over `log p(y)` when the group's rate is the larger one. -/
theorem abs_cellGap_npmiY (h : IsCell a b w) (above : b < a) :
    |cellGap npmiY a b w| = log (a / b) / log (pooledRate a b w)⁻¹ := by
  rw [cellGap_npmiY h, abs_div, abs_of_pos (log_pos ((one_lt_div h.b_pos).2 above)),
    abs_of_neg h.log_pooledRate_neg, log_inv]

/-- The size of the PMI gap when the group's rate is the larger one. -/
theorem abs_cellGap_pmi (h : IsCell a b w) (above : b < a) :
    |cellGap pmi a b w| = log (a / b) := by
  rw [cellGap_pmi h, abs_of_pos (log_pos ((one_lt_div h.b_pos).2 above))]

/-- **Counterexample: a rare answer.** Two questions, and a group with half of the answers. On the
first question the rates are `3/5` and `2/5`. On the second they are `1/50` and `1/100`. The largest
`|pmi|` is at the second question. The largest `|dp|`, `|npmiY|`, `|kendall|` and `|tTest|` are at
the first. -/
theorem prefers_differ_rare :
    IsCell (3 / 5) (2 / 5) (1 / 2) ∧ IsCell (1 / 50) (1 / 100) (1 / 2) ∧
      Prefers pmi (1 / 2) (1 / 50) (1 / 100) (3 / 5) (2 / 5) ∧
      Prefers dp (1 / 2) (3 / 5) (2 / 5) (1 / 50) (1 / 100) ∧
      Prefers npmiY (1 / 2) (3 / 5) (2 / 5) (1 / 50) (1 / 100) ∧
      Prefers kendall (1 / 2) (3 / 5) (2 / 5) (1 / 50) (1 / 100) ∧
      Prefers tTest (1 / 2) (3 / 5) (2 / 5) (1 / 50) (1 / 100) := by
  have first : IsCell (3 / 5) (2 / 5) (1 / 2) := by constructor <;> norm_num
  have second : IsCell (1 / 50) (1 / 100) (1 / 2) := by constructor <;> norm_num
  refine ⟨first, second, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Prefers, abs_cellGap_pmi first (by norm_num), abs_cellGap_pmi second (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  · rw [prefers_dp_iff first second]
    norm_num [abs_of_pos]
  · have half : 1 / 2 < log (3 / 2) / log 2 := by
      rw [lt_div_iff₀ (log_pos (by norm_num)), one_div_mul_eq_div, div_lt_iff₀ two_pos, mul_comm,
        ← Nat.cast_ofNat (n := 2), ← log_pow]
      exact log_lt_log (by norm_num) (by norm_num)
    have rare : log 2 / log (200 / 3) < 1 / 2 := by
      rw [div_lt_iff₀ (log_pos (by norm_num)), one_div_mul_eq_div, lt_div_iff₀ two_pos, mul_comm,
        ← Nat.cast_ofNat (n := 2), ← log_pow]
      exact log_lt_log (by norm_num) (by norm_num)
    rw [Prefers, abs_cellGap_npmiY first (by norm_num), abs_cellGap_npmiY second (by norm_num)]
    norm_num [pooledRate] at half rare ⊢
    exact rare.trans half
  · rw [prefers_kendall_iff first second]
    norm_num [pooledRate]
  · rw [prefers_tTest_iff first second]
    norm_num [pooledRate]

/-- **Counterexample: a large ratio.** The first question again has the rates `3/5` and `2/5`. On
the second the rates are `1/10` and `1/1000`. The largest `|dp|` is at the first question. The
largest `|pmi|`, `|npmiY|`, `|kendall|` and `|tTest|` are at the second. -/
theorem prefers_differ_ratio :
    IsCell (3 / 5) (2 / 5) (1 / 2) ∧ IsCell (1 / 10) (1 / 1000) (1 / 2) ∧
      Prefers dp (1 / 2) (3 / 5) (2 / 5) (1 / 10) (1 / 1000) ∧
      Prefers pmi (1 / 2) (1 / 10) (1 / 1000) (3 / 5) (2 / 5) ∧
      Prefers npmiY (1 / 2) (1 / 10) (1 / 1000) (3 / 5) (2 / 5) ∧
      Prefers kendall (1 / 2) (1 / 10) (1 / 1000) (3 / 5) (2 / 5) ∧
      Prefers tTest (1 / 2) (1 / 10) (1 / 1000) (3 / 5) (2 / 5) := by
  have first : IsCell (3 / 5) (2 / 5) (1 / 2) := by constructor <;> norm_num
  have second : IsCell (1 / 10) (1 / 1000) (1 / 2) := by constructor <;> norm_num
  refine ⟨first, second, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefers_dp_iff first second]
    norm_num [abs_of_pos]
  · rw [Prefers, abs_cellGap_pmi first (by norm_num), abs_cellGap_pmi second (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  · have small : log (3 / 2) / log 2 < 1 := by
      rw [div_lt_one (log_pos (by norm_num))]
      exact log_lt_log (by norm_num) (by norm_num)
    have large : 1 < log 100 / log (2000 / 101) := by
      rw [one_lt_div (log_pos (by norm_num))]
      exact log_lt_log (by norm_num) (by norm_num)
    rw [Prefers, abs_cellGap_npmiY first (by norm_num), abs_cellGap_npmiY second (by norm_num)]
    norm_num [pooledRate] at small large ⊢
    exact small.trans large
  · rw [prefers_kendall_iff second first]
    norm_num [pooledRate]
  · rw [prefers_tTest_iff second first]
    norm_num [pooledRate]

/-- **Counterexample: a nearly universal answer.** The first question has the rates `3/5` and `2/5`.
On the second the rates are `199/200` and `9/10`. The largest `|kendall|` is at the second question.
The largest `|dp|`, `|pmi|` and `|tTest|` are at the first. -/
theorem prefers_differ_common :
    IsCell (3 / 5) (2 / 5) (1 / 2) ∧ IsCell (199 / 200) (9 / 10) (1 / 2) ∧
      Prefers kendall (1 / 2) (199 / 200) (9 / 10) (3 / 5) (2 / 5) ∧
      Prefers dp (1 / 2) (3 / 5) (2 / 5) (199 / 200) (9 / 10) ∧
      Prefers pmi (1 / 2) (3 / 5) (2 / 5) (199 / 200) (9 / 10) ∧
      Prefers tTest (1 / 2) (3 / 5) (2 / 5) (199 / 200) (9 / 10) := by
  have first : IsCell (3 / 5) (2 / 5) (1 / 2) := by constructor <;> norm_num
  have second : IsCell (199 / 200) (9 / 10) (1 / 2) := by constructor <;> norm_num
  refine ⟨first, second, ?_, ?_, ?_, ?_⟩
  · rw [prefers_kendall_iff second first]
    norm_num [pooledRate]
  · rw [prefers_dp_iff first second]
    norm_num [abs_of_pos]
  · rw [Prefers, abs_cellGap_pmi first (by norm_num), abs_cellGap_pmi second (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  · rw [prefers_tTest_iff first second]
    norm_num [pooledRate]

/-! ### One cell under the shuffles -/

/-- Exchanging the group and the rest flips the sign of every gap. -/
theorem cellGap_swap (M : AssocMeasure) (a b w : ℝ) :
    cellGap M b a (1 - w) = -cellGap M a b w := by
  have pooled : pooledRate b a (1 - w) = pooledRate a b w := by
    rw [pooledRate, pooledRate]
    ring
  rw [cellGap_eq, cellGap_eq, pooled, sub_sub_cancel]
  ring

/-- **With the pooled rate and the share fixed, the gap still rises with the group's rate.** This
covers all ten measures, with the sign of the two normalized PMIs flipped. The rest's rate falls as
the group's rate rises, and both moves raise the gap. -/
theorem cellGap_lt_of_fixedMargins (inc : IncreasingInGroupRate M) (h : IsCell a b w)
    (h' : IsCell a' b' w) (pooled : pooledRate a b w = pooledRate a' b' w) (lt : a < a') :
    cellGap M a b w < cellGap M a' b' w := by
  have falls : b' < b := by
    rw [pooledRate, pooledRate] at pooled
    have group := mul_lt_mul_of_pos_left lt h.w_pos
    exact lt_of_mul_lt_mul_left (by linarith) h.rest_pos.le
  have between : IsCell a' b w := ⟨h'.a_pos, h'.a_lt, h.b_pos, h.b_lt, h.w_pos, h.w_lt⟩
  have second := inc h'.swap between.swap falls
  rw [cellGap_swap, cellGap_swap, neg_lt_neg_iff] at second
  exact (inc h between lt).trans second

/-- With the pooled rate and the share fixed, an increasing gap orders two cells as the group's
rates are ordered. -/
theorem cellGap_le_iff_of_fixedMargins (inc : IncreasingInGroupRate M) (h : IsCell a b w)
    (h' : IsCell a' b' w) (pooled : pooledRate a b w = pooledRate a' b' w) :
    cellGap M a b w ≤ cellGap M a' b' w ↔ a ≤ a' := by
  refine ⟨fun le => ?_, fun le => ?_⟩
  · by_contra gt
    exact (cellGap_lt_of_fixedMargins inc h' h pooled.symm (not_le.1 gt)).not_ge le
  · rcases le.eq_or_lt with same | lt
    · have rest : b = b' := by
        rw [pooledRate, pooledRate, same] at pooled
        exact mul_left_cancel₀ h.rest_pos.ne' (add_left_cancel pooled)
      rw [same, rest]
    · exact (cellGap_lt_of_fixedMargins inc h h' pooled lt).le

/-- **Sanity check for fixed margins.** With share `1/3` and pooled rate `1/2`, the rates
`(3/5, 9/20)` and `(7/10, 2/5)` form interior cells, and the Jaccard gap rises from the first to the
second. -/
theorem fixedMargins_nondegenerate :
    IsCell (3 / 5) (9 / 20) (1 / 3) ∧ IsCell (7 / 10) (2 / 5) (1 / 3) ∧
      pooledRate (3 / 5) (9 / 20) (1 / 3) = pooledRate (7 / 10) (2 / 5) (1 / 3) ∧
      cellGap jaccard (3 / 5) (9 / 20) (1 / 3) < cellGap jaccard (7 / 10) (2 / 5) (1 / 3) := by
  have first : IsCell (3 / 5) (9 / 20) (1 / 3) := by constructor <;> norm_num
  have second : IsCell (7 / 10) (2 / 5) (1 / 3) := by constructor <;> norm_num
  have pooled : pooledRate (3 / 5) (9 / 20) (1 / 3) = pooledRate (7 / 10) (2 / 5) (1 / 3) := by
    norm_num [pooledRate]
  exact ⟨first, second, pooled,
    cellGap_lt_of_fixedMargins increasing_jaccard first second pooled (by norm_num)⟩

end LeanInterp.DifferentialTreatment
