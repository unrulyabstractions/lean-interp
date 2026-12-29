import LeanInterp.DifferentialTreatment.AssociationMeasures

/-!
# Within one cell all ten association gaps give the same order

We fix the rest's rate `b` and the group's share `w`, and let the group's rate `a` move. All ten
gaps of `AssociationMeasures.lean` are strictly monotone in `a`. The two normalized PMI gaps fall,
since their denominators are negative. The other eight rise. So any two measures order the possible
group rates of a cell the same way (`sameOrder`).

The normalized PMIs need an argument, because numerator and denominator both move. It follows from
the concavity of `x ↦ x^t` for `0 < t < 1`: when the log ratio of the group to the rest shrinks by
the factor `t`, the log of the pooled rate shrinks by less (`log_pooledRate_lt`). The gap of
Kendall's `τ_b` is a constant times `(p - b) / √(p (1 - p))`, and the gap of the `t`-test score is a
constant times `(p - b) / √p`. Both rise with the pooled rate `p`.

`AssociationSign.lean` derives the signs of the gaps from this order.

## Main declarations

* `IncreasingInGroupRate`, `IncreasingInGroupRate.lt_iff`, `sameOrder`.
* `increasing_dp`, `increasing_pmi`, `increasing_llr`, `increasing_pmiSq`, `increasing_sdc`,
  `increasing_jaccard`, `increasing_kendall`, `increasing_tTest`, `increasing_neg_npmiY`,
  `increasing_neg_npmiXY`.
* `orientedMeasures`, `increasing_of_mem_orientedMeasures`, `scaleFree_of_mem_orientedMeasures`: the
  ten measures as one set, with the sign of the two normalized PMIs flipped.
-/

namespace LeanInterp.DifferentialTreatment

open Real AssocMeasure

variable {M M' : AssocMeasure} {a a' b w : ℝ}

/-! ### Monotonicity in the group's rate -/

/-- The gap of `M` **increases in the group's rate**: with the rest's rate and the share fixed, a
higher rate of the group gives a larger gap. -/
def IncreasingInGroupRate (M : AssocMeasure) : Prop :=
  ∀ ⦃a a' b w : ℝ⦄, IsCell a b w → IsCell a' b w → a < a' → cellGap M a b w < cellGap M a' b w

/-- The pooled rate rises with the group's rate. -/
theorem pooledRate_lt_pooledRate (h : IsCell a b w) (lt : a < a') :
    pooledRate a b w < pooledRate a' b w := by
  rw [pooledRate, pooledRate]
  linarith [mul_lt_mul_of_pos_left lt h.w_pos]

/-- The log ratio `log (a / b)` rises with `a`. -/
theorem log_ratio_lt (h : IsCell a b w) (lt : a < a') : log (a / b) < log (a' / b) :=
  log_lt_log (div_pos h.a_pos h.b_pos) (div_lt_div_of_pos_right lt h.b_pos)

/-- The gap of demographic parity increases in the group's rate. -/
theorem increasing_dp : IncreasingInGroupRate dp := fun a a' b w h h' lt => by
  rw [cellGap_dp h, cellGap_dp h']
  linarith

/-- The gap of PMI increases in the group's rate. -/
theorem increasing_pmi : IncreasingInGroupRate pmi := fun a a' b w h h' lt => by
  rw [cellGap_pmi h, cellGap_pmi h']
  exact log_ratio_lt h lt

/-- The gap of the log-likelihood ratio increases in the group's rate. -/
theorem increasing_llr : IncreasingInGroupRate llr := fun a a' b w h h' lt => by
  rw [cellGap_llr h, cellGap_llr h']
  linarith [log_ratio_lt h lt]

/-- The gap of squared PMI increases in the group's rate. -/
theorem increasing_pmiSq : IncreasingInGroupRate pmiSq := fun a a' b w h h' lt => by
  rw [cellGap_pmiSq h, cellGap_pmiSq h']
  linarith [log_ratio_lt h lt]

/-- The gap of the Sørensen-Dice coefficient increases in the group's rate: the group's term rises
and the rest's term falls. -/
theorem increasing_sdc : IncreasingInGroupRate sdc := fun a a' b w h h' lt => by
  have pooled := pooledRate_lt_pooledRate h lt
  have restYes := mul_pos h.rest_pos h.b_pos
  have group : w * a / (w + pooledRate a b w) < w * a' / (w + pooledRate a' b w) := by
    rw [div_lt_div_iff₀ (add_pos h.w_pos h.pooledRate_pos) (add_pos h.w_pos h'.pooledRate_pos)]
    have key : w * a' * (w + pooledRate a b w) - w * a * (w + pooledRate a' b w) =
        w * (a' - a) * (w + (1 - w) * b) := by
      rw [pooledRate, pooledRate]
      ring
    have := mul_pos (mul_pos h.w_pos (sub_pos.2 lt)) (add_pos h.w_pos restYes)
    linarith
  have rest : (1 - w) * b / (1 - w + pooledRate a' b w) <
      (1 - w) * b / (1 - w + pooledRate a b w) :=
    div_lt_div_of_pos_left restYes (add_pos h.rest_pos h.pooledRate_pos) (by linarith)
  rw [cellGap_sdc, cellGap_sdc]
  linarith

/-- The gap of the Jaccard index increases in the group's rate: the group's term rises and the
rest's term falls. -/
theorem increasing_jaccard : IncreasingInGroupRate jaccard := fun a a' b w h h' lt => by
  have restYes := mul_pos h.rest_pos h.b_pos
  have groupYes := mul_pos h.w_pos h.a_pos
  have more := mul_lt_mul_of_pos_left lt h.w_pos
  have form : ∀ r, cellGap jaccard r b w =
      w * r / (w + (1 - w) * b) - (1 - w) * b / (1 - w + w * r) := fun r => by
    rw [cellGap_jaccard, pooledRate]
    congr 2 <;> ring
  have group : w * a / (w + (1 - w) * b) < w * a' / (w + (1 - w) * b) :=
    div_lt_div_of_pos_right more (add_pos h.w_pos restYes)
  have rest : (1 - w) * b / (1 - w + w * a') < (1 - w) * b / (1 - w + w * a) :=
    div_lt_div_of_pos_left restYes (add_pos h.rest_pos groupYes) (by linarith)
  rw [form, form]
  linarith

/-- The function `(p - b) / √(p (1 - p))` rises on `(0, 1)`: it is
`(1 - b) √p / √(1 - p) - b √(1 - p) / √p`. -/
theorem sub_div_sqrt_var_lt {p p' : ℝ} (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p) (lt : p < p')
    (hp1 : p' < 1) : (p - b) / √(p * (1 - p)) < (p' - b) / √(p' * (1 - p')) := by
  have form : ∀ {q : ℝ}, 0 < q → q < 1 →
      (q - b) / √(q * (1 - q)) = (1 - b) * (√q / √(1 - q)) - b * (√(1 - q) / √q) := by
    intro q h0 h1
    have r := (sqrt_pos.2 h0).ne'
    have s := (sqrt_pos.2 (sub_pos.2 h1)).ne'
    have squareQ := sq_sqrt h0.le
    have squareR := sq_sqrt (sub_pos.2 h1).le
    rw [sqrt_mul h0.le]
    field_simp
    rw [squareQ, squareR]
    ring
  have no : 0 < 1 - p' := sub_pos.2 hp1
  have up : √p / √(1 - p) < √p' / √(1 - p') :=
    div_lt_div₀ (sqrt_lt_sqrt hp.le lt) (sqrt_le_sqrt (by linarith)) (sqrt_nonneg _)
      (sqrt_pos.2 no)
  have down : √(1 - p') / √p' < √(1 - p) / √p :=
    div_lt_div₀ (sqrt_lt_sqrt no.le (by linarith)) (sqrt_le_sqrt lt.le) (sqrt_nonneg _)
      (sqrt_pos.2 hp)
  rw [form hp (lt.trans hp1), form (hp.trans lt) hp1]
  linarith [mul_lt_mul_of_pos_left up (sub_pos.2 hb1), mul_lt_mul_of_pos_left down hb]

/-- The gap of Kendall's `τ_b` increases in the group's rate. -/
theorem increasing_kendall : IncreasingInGroupRate kendall := fun a a' b w h h' lt => by
  have form : ∀ {r}, IsCell r b w → cellGap kendall r b w =
      2 * √(w * (1 - w)) / w * ((pooledRate r b w - b) /
        √(pooledRate r b w * (1 - pooledRate r b w))) := fun {r} hr => by
    have share := h.w_pos.ne'
    rw [cellGap_kendall hr, pooledRate_sub_right]
    field_simp
  rw [form h, form h']
  exact mul_lt_mul_of_pos_left
    (sub_div_sqrt_var_lt h.b_pos h.b_lt h.pooledRate_pos (pooledRate_lt_pooledRate h lt)
      h'.pooledRate_lt_one)
    (div_pos (mul_pos two_pos (sqrt_pos.2 h.shares_pos)) h.w_pos)

/-- The function `(p - b) / √p` rises for `p > 0`: it is `√p - b / √p`. -/
theorem sub_div_sqrt_lt {p p' : ℝ} (hb : 0 < b) (hp : 0 < p) (lt : p < p') :
    (p - b) / √p < (p' - b) / √p' := by
  have roots := sqrt_lt_sqrt hp.le lt
  rw [sub_div, sub_div, div_sqrt, div_sqrt]
  linarith [div_lt_div_of_pos_left hb (sqrt_pos.2 hp) roots]

/-- The gap of the `t`-test score increases in the group's rate. -/
theorem increasing_tTest : IncreasingInGroupRate tTest := fun a a' b w h h' lt => by
  have form : ∀ {r}, IsCell r b w → cellGap tTest r b w =
      √(w * (1 - w)) * (√w + √(1 - w)) / w *
        ((pooledRate r b w - b) / √(pooledRate r b w)) := fun {r} hr => by
    have share := h.w_pos.ne'
    rw [cellGap_tTest hr, pooledRate_sub_right]
    field_simp
  have factor : 0 < √(w * (1 - w)) * (√w + √(1 - w)) / w :=
    div_pos (mul_pos (sqrt_pos.2 h.shares_pos)
      (add_pos (sqrt_pos.2 h.w_pos) (sqrt_pos.2 h.rest_pos))) h.w_pos
  rw [form h, form h']
  exact mul_lt_mul_of_pos_left
    (sub_div_sqrt_lt h.b_pos h.pooledRate_pos (pooledRate_lt_pooledRate h lt)) factor

/-! ### The normalized PMIs -/

/-- **Concavity of `x ↦ x^t`** for `0 < t < 1`, at the two rates of a cell. -/
theorem pooledRate_rpow_le (h : IsCell a b w) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    w * a ^ t + (1 - w) * b ^ t ≤ pooledRate a b w ^ t :=
  (Real.concaveOn_rpow t0.le t1.le).2 (Set.mem_Ici.2 h.a_pos.le) (Set.mem_Ici.2 h.b_pos.le)
    h.w_pos.le h.rest_pos.le (add_sub_cancel w 1)

/-- A positive number is the exponential of its log, and `x^t` has the log `t log x`. -/
theorem eq_rpow_of_log_eq {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (h : log y = t * log x) :
    y = x ^ t := by
  rw [rpow_def_of_pos hx, mul_comm, ← h, exp_log hy]

/-- **The pooled rate moves less than the group's rate, in logs.** If the group's log ratio to the
rest shrinks by a factor `t` in `(0, 1)`, the log of the pooled rate stays below `t` times its old
value. -/
theorem log_pooledRate_lt (h : IsCell a b w) (h' : IsCell a' b w) {t : ℝ} (t0 : 0 < t)
    (t1 : t < 1) (shrink : log (a' / b) = t * log (a / b)) :
    log (pooledRate a' b w) < t * log (pooledRate a b w) := by
  have ratio := eq_rpow_of_log_eq (div_pos h.a_pos h.b_pos) (div_pos h'.a_pos h.b_pos) shrink
  have bt : 0 < b ^ t := rpow_pos_of_pos h.b_pos t
  have small : b < b ^ t := by
    simpa using rpow_lt_rpow_of_exponent_gt h.b_pos h.b_lt t1
  have rate : a' = a ^ t * (b / b ^ t) := by
    rw [div_rpow h.a_pos.le h.b_pos.le] at ratio
    rw [div_eq_iff h.b_pos.ne'] at ratio
    rw [ratio]
    ring
  have concave := pooledRate_rpow_le h t0 t1
  have factor : b / b ^ t < 1 := (div_lt_one bt).2 small
  have scaled : pooledRate a' b w = (w * a ^ t + (1 - w) * b ^ t) * (b / b ^ t) := by
    rw [pooledRate, rate]
    field_simp
  have sumPos : 0 < w * a ^ t + (1 - w) * b ^ t :=
    add_pos (mul_pos h.w_pos (rpow_pos_of_pos h.a_pos t)) (mul_pos h.rest_pos bt)
  have below : pooledRate a' b w < pooledRate a b w ^ t := by
    rw [scaled]
    exact (mul_lt_of_lt_one_right sumPos factor).trans_le concave
  rw [← log_rpow h.pooledRate_pos]
  exact log_lt_log h'.pooledRate_pos below

/-- The gap of PMI over `log p(y)`, with its sign flipped, increases in the group's rate. Below the
rest's rate both the log ratio and the log of the pooled rate shrink, and `log_pooledRate_lt` shows
that the log ratio shrinks faster. -/
theorem increasing_neg_npmiY : IncreasingInGroupRate (-npmiY) := fun a a' b w h h' lt => by
  have P := neg_pos.2 h.log_pooledRate_neg
  have P' := neg_pos.2 h'.log_pooledRate_neg
  have ratio := log_ratio_lt h lt
  have pooled := log_lt_log h.pooledRate_pos (pooledRate_lt_pooledRate h lt)
  rw [cellGap_neg, cellGap_neg, cellGap_npmiY h, cellGap_npmiY h', ← div_neg, ← div_neg]
  rcases le_or_gt 0 (log (a / b)) with above | below
  · exact div_lt_div₀ ratio (by linarith) (above.trans ratio.le) P'
  rcases le_or_gt 0 (log (a' / b)) with above' | below'
  · exact (div_neg_of_neg_of_pos below P).trans_le (div_nonneg above' P'.le)
  · have t0 : 0 < log (a' / b) / log (a / b) := div_pos_of_neg_of_neg below' below
    have t1 : log (a' / b) / log (a / b) < 1 := (div_lt_one_of_neg below).2 ratio
    have slower := log_pooledRate_lt h h' t0 t1 (div_mul_cancel₀ _ below.ne).symm
    rw [div_mul_eq_mul_div, lt_div_iff_of_neg below] at slower
    rw [div_lt_div_iff₀ P P']
    linarith

/-- The joint share `w a` of a cell lies in `(0, 1)`, so its log is negative. -/
theorem log_share_mul_neg (h : IsCell a b w) : log (w * a) < 0 :=
  log_neg (mul_pos h.w_pos h.a_pos)
    ((mul_lt_of_lt_one_right h.w_pos h.a_lt).trans h.w_lt)

/-- **The product `w p` moves less than the joint share `w a`, in logs.** This is the analogue of
`log_pooledRate_lt` for the denominator `log p(x, y)`. -/
theorem log_share_mul_pooledRate_lt (h : IsCell a b w) (h' : IsCell a' b w) {t : ℝ} (t0 : 0 < t)
    (t1 : t < 1) (shrink : log (w * a') = t * log (w * a)) :
    log (w * pooledRate a' b w) < t * log (w * pooledRate a b w) := by
  have wa := mul_pos h.w_pos h.a_pos
  have wb := mul_pos h.w_pos h.b_pos
  have joint := eq_rpow_of_log_eq wa (mul_pos h'.w_pos h'.a_pos) shrink
  have small : w * b < (w * b) ^ t := by
    simpa using rpow_lt_rpow_of_exponent_gt wb
      ((mul_lt_of_lt_one_right h.w_pos h.b_lt).trans h.w_lt) t1
  have concave := mul_le_mul_of_nonneg_left (pooledRate_rpow_le h t0 t1)
    (rpow_pos_of_pos h.w_pos t).le
  rw [← mul_rpow h.w_pos.le h.pooledRate_pos.le] at concave
  have split : w ^ t * (w * a ^ t + (1 - w) * b ^ t) =
      w * (w * a) ^ t + (1 - w) * (w * b) ^ t := by
    rw [mul_rpow h.w_pos.le h.a_pos.le, mul_rpow h.w_pos.le h.b_pos.le]
    ring
  have below : w * pooledRate a' b w < (w * pooledRate a b w) ^ t := by
    refine lt_of_lt_of_le ?_ concave
    rw [split, ← joint, pooledRate]
    linarith [mul_lt_mul_of_pos_left small h.rest_pos]
  rw [← log_rpow (mul_pos h.w_pos h.pooledRate_pos)]
  exact log_lt_log (mul_pos h.w_pos h'.pooledRate_pos) below

/-- The gap of PMI over `log p(x, y)`, with its sign flipped, is
`log (w p) / log (w a) - log ((1 - w) p) / log ((1 - w) b)`. -/
theorem cellGap_neg_npmiXY (h : IsCell a b w) : cellGap (-npmiXY) a b w =
    log (w * pooledRate a b w) / log (w * a) -
      log ((1 - w) * pooledRate a b w) / log ((1 - w) * b) := by
  have p := h.pooledRate_pos.ne'
  have side : ∀ {s r : ℝ}, 0 < s → 0 < r → log (s * r) ≠ 0 →
      log (r / pooledRate a b w) / log (s * r) =
        1 - log (s * pooledRate a b w) / log (s * r) := by
    intro s r hs hr hl
    rw [eq_sub_iff_add_eq, ← add_div, log_div hr.ne' p, log_mul hs.ne' p,
      show log r - log (pooledRate a b w) + (log s + log (pooledRate a b w)) =
        log s + log r by ring,
      ← log_mul hs.ne' hr.ne', div_self hl]
  rw [cellGap_neg, cellGap_npmiXY h, side h.w_pos h.a_pos (log_share_mul_neg h).ne,
    side h.rest_pos h.b_pos (log_share_mul_neg h.swap).ne]
  ring

/-- The gap of PMI over `log p(x, y)`, with its sign flipped, increases in the group's rate. -/
theorem increasing_neg_npmiXY : IncreasingInGroupRate (-npmiXY) := fun a a' b w h h' lt => by
  have X := log_share_mul_neg h
  have X' := log_share_mul_neg h'
  have joint : log (w * a) < log (w * a') :=
    log_lt_log (mul_pos h.w_pos h.a_pos) (mul_lt_mul_of_pos_left lt h.w_pos)
  have group : log (w * pooledRate a b w) / log (w * a) <
      log (w * pooledRate a' b w) / log (w * a') := by
    have t0 : 0 < log (w * a') / log (w * a) := div_pos_of_neg_of_neg X' X
    have t1 : log (w * a') / log (w * a) < 1 := (div_lt_one_of_neg X).2 joint
    have slower := log_share_mul_pooledRate_lt h h' t0 t1 (div_mul_cancel₀ _ X.ne).symm
    rw [div_mul_eq_mul_div, lt_div_iff_of_neg X] at slower
    rw [← neg_div_neg_eq, ← neg_div_neg_eq (log (w * pooledRate a' b w)),
      div_lt_div_iff₀ (neg_pos.2 X) (neg_pos.2 X')]
    linarith
  have rest : log ((1 - w) * pooledRate a' b w) / log ((1 - w) * b) <
      log ((1 - w) * pooledRate a b w) / log ((1 - w) * b) :=
    (div_lt_div_right_of_neg (log_share_mul_neg h.swap)).2
      (log_lt_log (mul_pos h.rest_pos h.pooledRate_pos)
        (mul_lt_mul_of_pos_left (pooledRate_lt_pooledRate h lt) h.rest_pos))
  rw [cellGap_neg_npmiXY h, cellGap_neg_npmiXY h']
  linarith

/-! ### The ten measures with one direction -/

/-- The **ten measures, oriented**: the eight measures whose gap rises with the group's rate, and
the negatives of the two normalized PMIs. -/
noncomputable def orientedMeasures : Set AssocMeasure :=
  {dp, pmi, -npmiY, -npmiXY, pmiSq, sdc, jaccard, llr, kendall, tTest}

/-- The gap of each of the ten oriented measures increases in the group's rate. -/
theorem increasing_of_mem_orientedMeasures (hM : M ∈ orientedMeasures) :
    IncreasingInGroupRate M := by
  simp only [orientedMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [increasing_dp, increasing_pmi, increasing_neg_npmiY, increasing_neg_npmiXY,
    increasing_pmiSq, increasing_sdc, increasing_jaccard, increasing_llr, increasing_kendall,
    increasing_tTest]

/-- Each of the ten oriented measures is scale free. -/
theorem scaleFree_of_mem_orientedMeasures (hM : M ∈ orientedMeasures) : IsScaleFree M := by
  simp only [orientedMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [dp_scaleFree, pmi_scaleFree, npmiY_scaleFree.neg, npmiXY_scaleFree.neg, pmiSq_scaleFree,
    sdc_scaleFree, jaccard_scaleFree, llr_scaleFree, kendall_scaleFree, tTest_scaleFree]

/-! ### The same order -/

/-- With the rest's rate and the share fixed, an increasing gap orders two group rates as the rates
themselves are ordered. -/
theorem IncreasingInGroupRate.lt_iff (inc : IncreasingInGroupRate M) (h : IsCell a b w)
    (h' : IsCell a' b w) : cellGap M a b w < cellGap M a' b w ↔ a < a' := by
  refine ⟨fun lt => ?_, inc h h'⟩
  by_contra ge
  rcases (not_lt.1 ge).eq_or_lt with same | gt
  · rw [same] at lt
    exact lt.false
  · exact (inc h' h gt).not_gt lt

/-- **Same cell, same order.** Any two of the measures order the possible group rates of one cell
the same way. -/
theorem sameOrder (inc : IncreasingInGroupRate M) (inc' : IncreasingInGroupRate M')
    (h : IsCell a b w) (h' : IsCell a' b w) :
    cellGap M a b w < cellGap M a' b w ↔ cellGap M' a b w < cellGap M' a' b w := by
  rw [inc.lt_iff h h', inc'.lt_iff h h']

/-! ### Sanity check -/

/-- **Sanity check.** The group rates `9/20 < 3/5`, against `2/5` for the rest with share `1/3`,
form interior cells. The hypotheses of `sameOrder` hold for demographic parity and for the negative
of PMI over `log p(y)`, and the two gaps order the cells the same way. -/
theorem sameOrder_nondegenerate :
    IsCell (9 / 20) (2 / 5) (1 / 3) ∧ IsCell (3 / 5) (2 / 5) (1 / 3) ∧
      cellGap dp (9 / 20) (2 / 5) (1 / 3) < cellGap dp (3 / 5) (2 / 5) (1 / 3) ∧
      cellGap (-npmiY) (9 / 20) (2 / 5) (1 / 3) < cellGap (-npmiY) (3 / 5) (2 / 5) (1 / 3) := by
  have near : IsCell (9 / 20) (2 / 5) (1 / 3) := by constructor <;> norm_num
  have far : IsCell (3 / 5) (2 / 5) (1 / 3) := by constructor <;> norm_num
  have rise := increasing_dp near far (by norm_num)
  exact ⟨near, far, rise, (sameOrder increasing_dp increasing_neg_npmiY near far).1 rise⟩

end LeanInterp.DifferentialTreatment
