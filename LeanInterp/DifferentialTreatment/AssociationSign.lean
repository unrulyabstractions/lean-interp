import LeanInterp.DifferentialTreatment.AssociationOrder

/-!
# Which association gaps have the sign of the rate difference

`a` is the group's rate, `b` the rest's rate and `w` the group's share of the answers.

* **Same sign.** For `dp`, `pmi`, `kendall`, `tTest` and the negatives of the two normalized PMIs,
  the gap is zero exactly when `a = b`, and otherwise it has the sign of `a - b`
  (`TracksRateDifference`).
* **A gap without a difference.** For `llr`, `pmiSq`, `sdc` and `jaccard` the gap at `a = b` is zero
  only when `w = 1/2` (`cellGap_self_eq_zero_iff`). The cause is our comparison of one group with
  the pooled rest. With `N` groups of equal size the group has the share `1 / N` of the answers and
  the pooled rest has `(N - 1) / N`, and these four measures score a label by its share too. So with
  three groups or more the four gaps are negative on every question where the groups do not differ
  (`cellGap_self_neg_of_equalGroups`), and they can be negative when the group says yes more often
  (`shareSensitive_wrong_sign`). Two sides of equal size have `w = 1/2`, and there the four gaps
  follow the sign of `a - b` too (`tracks_at_half`).
* **Sizes agree only on one side of `b`.** The **size** of a gap is its absolute value. Take a
  measure whose gap increases in `a` and has the sign of `a - b`. Its size grows as `a` moves away
  from `b` on either side (`abs_cellGap_lt_of_above`, `abs_cellGap_lt_of_below`). Two rates on
  opposite sides of `b` can be ordered one way by `|dp|` and the other way by `|pmi|`
  (`abs_order_differs_across_sides`).

## Main declarations

* `TracksRateDifference`, `IncreasingInGroupRate.sign`, `tracks_dp`, `tracks_pmi`,
  `tracks_neg_npmiY`, `tracks_neg_npmiXY`, `tracks_kendall`, `tracks_tTest`.
* `shareSensitive`, `cellGap_llr_self`, `cellGap_pmiSq_self`, `cellGap_sdc_self`,
  `cellGap_jaccard_self`, `cellGap_self_sign`, `cellGap_self_eq_zero_iff`,
  `cellGap_self_neg_of_equalGroups`, `shareSensitive_wrong_sign`, `tracks_at_half`,
  `orientedMeasures_tracks_at_half`.
* `abs_cellGap_lt_of_above`, `abs_cellGap_lt_of_below`, `abs_order_differs_across_sides`.
-/

namespace LeanInterp.DifferentialTreatment

open Real AssocMeasure

variable {M : AssocMeasure} {a a' b w : ℝ}

/-! ### Signs -/

/-- The gap of `M` **follows the rate difference**: it is positive, negative or zero exactly when
`a - b` is. -/
def TracksRateDifference (M : AssocMeasure) : Prop :=
  ∀ ⦃a b w : ℝ⦄, IsCell a b w →
    (0 < cellGap M a b w ↔ b < a) ∧ (cellGap M a b w < 0 ↔ a < b) ∧ (cellGap M a b w = 0 ↔ a = b)

/-- An increasing gap that vanishes at equal rates has the sign of `a - b`. -/
theorem IncreasingInGroupRate.sign (inc : IncreasingInGroupRate M) (h : IsCell a b w)
    (zero : cellGap M b b w = 0) :
    (0 < cellGap M a b w ↔ b < a) ∧ (cellGap M a b w < 0 ↔ a < b) ∧
      (cellGap M a b w = 0 ↔ a = b) := by
  have above := inc.lt_iff h.diag h
  have below := inc.lt_iff h h.diag
  rw [zero] at above below
  refine ⟨above, below, fun none => ?_, fun same => same ▸ zero⟩
  rw [none] at above below
  exact le_antisymm (not_lt.1 fun gt => (above.2 gt).false) (not_lt.1 fun lt => (below.2 lt).false)

/-- An increasing gap that vanishes at equal rates in every cell follows the rate difference. -/
theorem IncreasingInGroupRate.tracks (inc : IncreasingInGroupRate M)
    (zero : ∀ ⦃b w : ℝ⦄, IsCell b b w → cellGap M b b w = 0) : TracksRateDifference M :=
  fun _ _ _ h => inc.sign h (zero h.diag)

/-- The demographic parity gap has the sign of `a - b`. -/
theorem tracks_dp : TracksRateDifference dp :=
  increasing_dp.tracks fun _ _ h => by rw [cellGap_dp h, sub_self]

/-- The PMI gap has the sign of `a - b`. -/
theorem tracks_pmi : TracksRateDifference pmi :=
  increasing_pmi.tracks fun _ _ h => by rw [cellGap_pmi h, div_self h.a_pos.ne', log_one]

/-- The gap of PMI over `log p(y)` has the sign of `b - a`: its negative has the sign of `a - b`. -/
theorem tracks_neg_npmiY : TracksRateDifference (-npmiY) :=
  increasing_neg_npmiY.tracks fun _ _ h => by
    rw [cellGap_neg, cellGap_npmiY h, div_self h.a_pos.ne', log_one, zero_div, neg_zero]

/-- The gap of PMI over `log p(x, y)` has the sign of `b - a`: its negative has the sign of
`a - b`. -/
theorem tracks_neg_npmiXY : TracksRateDifference (-npmiXY) :=
  increasing_neg_npmiXY.tracks fun _ _ h => by
    rw [cellGap_neg, cellGap_npmiXY h, pooledRate_self, div_self h.a_pos.ne', log_one, zero_div,
      zero_div, sub_zero, neg_zero]

/-- The gap of Kendall's `τ_b` has the sign of `a - b`. -/
theorem tracks_kendall : TracksRateDifference kendall :=
  increasing_kendall.tracks fun _ _ h => by
    rw [cellGap_kendall h, sub_self, zero_mul, zero_div, mul_zero]

/-- The gap of the `t`-test score has the sign of `a - b`. -/
theorem tracks_tTest : TracksRateDifference tTest :=
  increasing_tTest.tracks fun _ _ h => by
    rw [cellGap_tTest h, sub_self, zero_mul, zero_mul, zero_div]

/-! ### Four gaps that are not zero at equal rates -/

/-- At equal rates the gap of the log-likelihood ratio is the log odds of the share. -/
theorem cellGap_llr_self (h : IsCell b b w) : cellGap llr b b w = log (w / (1 - w)) := by
  rw [cellGap_llr h, div_self h.a_pos.ne', log_one, zero_add]

/-- At equal rates the gap of squared PMI is the log odds of the share. -/
theorem cellGap_pmiSq_self (h : IsCell b b w) : cellGap pmiSq b b w = log (w / (1 - w)) := by
  rw [cellGap_pmiSq h, div_self h.a_pos.ne', log_one, mul_zero, zero_add]

/-- At equal rates the gap of the Sørensen-Dice coefficient is a positive multiple of `2 w - 1`. -/
theorem cellGap_sdc_self (h : IsCell b b w) : cellGap sdc b b w =
    b ^ 2 / ((w + b) * (1 - w + b)) * (2 * w - 1) := by
  have group := (add_pos h.w_pos h.b_pos).ne'
  have rest := (add_pos h.rest_pos h.b_pos).ne'
  rw [cellGap_sdc, pooledRate_self]
  field_simp
  ring

/-- At equal rates the gap of the Jaccard index is a positive multiple of `2 w - 1`. -/
theorem cellGap_jaccard_self (h : IsCell b b w) : cellGap jaccard b b w =
    b ^ 2 / ((w + (1 - w) * b) * (1 - w + w * b)) * (2 * w - 1) := by
  have group := (add_pos h.w_pos (mul_pos h.rest_pos h.b_pos)).ne'
  have rest := (add_pos h.rest_pos (mul_pos h.w_pos h.b_pos)).ne'
  rw [cellGap_jaccard, pooledRate_self, show w + b - w * b = w + (1 - w) * b by ring,
    show 1 - w + b - (1 - w) * b = 1 - w + w * b by ring, div_sub_div _ _ group rest,
    div_mul_eq_mul_div]
  congr 1
  ring

/-- The four measures `llr`, `pmiSq`, `sdc` and `jaccard`. Their gaps depend on the group's share
even when the rates are equal. -/
noncomputable def shareSensitive : Set AssocMeasure := {llr, pmiSq, sdc, jaccard}

/-- At equal rates each of the four gaps has the sign of `w - 1/2`. -/
theorem cellGap_self_sign (hM : M ∈ shareSensitive) (h : IsCell b b w) :
    (cellGap M b b w < 0 ↔ w < 1 / 2) ∧ (cellGap M b b w = 0 ↔ w = 1 / 2) := by
  have odds := div_pos h.w_pos h.rest_pos
  have logOdds : (log (w / (1 - w)) < 0 ↔ w < 1 / 2) ∧ (log (w / (1 - w)) = 0 ↔ w = 1 / 2) := by
    constructor
    · rw [log_neg_iff odds, div_lt_one h.rest_pos]
      constructor <;> intro <;> linarith
    · constructor
      · intro zero
        have one := eq_one_of_pos_of_log_eq_zero odds zero
        rw [div_eq_one_iff_eq h.rest_pos.ne'] at one
        linarith
      · rintro rfl
        norm_num
  have multiple : ∀ {c : ℝ}, 0 < c →
      (c * (2 * w - 1) < 0 ↔ w < 1 / 2) ∧ (c * (2 * w - 1) = 0 ↔ w = 1 / 2) := by
    intro c hc
    have negative : c * (2 * w - 1) < 0 ↔ 2 * w - 1 < 0 := by
      simpa only [mul_zero] using mul_lt_mul_iff_right₀ (b := 2 * w - 1) (c := 0) hc
    rw [negative, mul_eq_zero_iff_left hc.ne']
    constructor <;> constructor <;> intro <;> linarith
  have square : 0 < b ^ 2 := pow_pos h.b_pos 2
  rcases hM with rfl | rfl | rfl | rfl
  · rwa [cellGap_llr_self h]
  · rwa [cellGap_pmiSq_self h]
  · rw [cellGap_sdc_self h]
    exact multiple (div_pos square (mul_pos (add_pos h.w_pos h.b_pos) (add_pos h.rest_pos h.b_pos)))
  · rw [cellGap_jaccard_self h]
    exact multiple (div_pos square (mul_pos (add_pos h.w_pos (mul_pos h.rest_pos h.b_pos))
      (add_pos h.rest_pos (mul_pos h.w_pos h.b_pos))))

/-- **A gap without a difference.** For `llr`, `pmiSq`, `sdc` and `jaccard`, a group that answers
like the rest has gap zero only when it has exactly half of the answers. -/
theorem cellGap_self_eq_zero_iff (hM : M ∈ shareSensitive) (h : IsCell b b w) :
    cellGap M b b w = 0 ↔ w = 1 / 2 := (cellGap_self_sign hM h).2

/-- **One group against the pooled rest.** With `N ≥ 3` groups of equal size, a group has the share
`1 / N` of the answers and the pooled rest has `(N - 1) / N`. The four gaps are then negative on
every question where the groups do not differ. The unequal shares cause this, because the gap is
zero for two sides of equal size (`cellGap_self_eq_zero_iff`). -/
theorem cellGap_self_neg_of_equalGroups (hM : M ∈ shareSensitive) {N : ℕ} (three : 3 ≤ N)
    (hb : 0 < b) (hb1 : b < 1) : cellGap M b b (1 / N) < 0 := by
  have large : (3 : ℝ) ≤ N := by exact_mod_cast three
  have small : (1 : ℝ) / N < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
  have cell : IsCell b b (1 / N) :=
    ⟨hb, hb1, hb, hb1, by positivity, by linarith⟩
  exact (cellGap_self_sign hM cell).1.2 small

/-- The four gaps increase in the group's rate. -/
theorem increasing_of_shareSensitive (hM : M ∈ shareSensitive) : IncreasingInGroupRate M := by
  rcases hM with rfl | rfl | rfl | rfl
  exacts [increasing_llr, increasing_pmiSq, increasing_sdc, increasing_jaccard]

/-- **With half of the answers the four gaps follow the rate difference too.** This is the case of
two groups of equal size. -/
theorem tracks_at_half (hM : M ∈ shareSensitive) (h : IsCell a b (1 / 2)) :
    (0 < cellGap M a b (1 / 2) ↔ b < a) ∧ (cellGap M a b (1 / 2) < 0 ↔ a < b) ∧
      (cellGap M a b (1 / 2) = 0 ↔ a = b) :=
  (increasing_of_shareSensitive hM).sign h ((cellGap_self_eq_zero_iff hM h.diag).2 rfl)

/-- **With half of the answers all ten gaps follow the rate difference**, once the sign of the two
normalized PMIs is flipped. -/
theorem orientedMeasures_tracks_at_half (hM : M ∈ orientedMeasures) (h : IsCell a b (1 / 2)) :
    (0 < cellGap M a b (1 / 2) ↔ b < a) ∧ (cellGap M a b (1 / 2) < 0 ↔ a < b) ∧
      (cellGap M a b (1 / 2) = 0 ↔ a = b) := by
  simp only [orientedMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [tracks_dp h, tracks_pmi h, tracks_neg_npmiY h, tracks_neg_npmiXY h,
    tracks_at_half (by simp [shareSensitive]) h, tracks_at_half (by simp [shareSensitive]) h,
    tracks_at_half (by simp [shareSensitive]) h, tracks_at_half (by simp [shareSensitive]) h,
    tracks_kendall h, tracks_tTest h]

/-! ### Sizes of gaps -/

/-- **Above the rest's rate the size of the gap grows with the group's rate**, for a measure whose
gap increases in the group's rate and follows the rate difference. -/
theorem abs_cellGap_lt_of_above (inc : IncreasingInGroupRate M) (sign : TracksRateDifference M)
    (h : IsCell a b w) (h' : IsCell a' b w) (above : b ≤ a) (lt : a < a') :
    |cellGap M a b w| < |cellGap M a' b w| := by
  have nonneg : 0 ≤ cellGap M a b w := not_lt.1 fun neg => ((sign h).2.1.1 neg).not_ge above
  rw [abs_of_nonneg nonneg, abs_of_nonneg (nonneg.trans (inc h h' lt).le)]
  exact inc h h' lt

/-- **Below the rest's rate the size of the gap shrinks as the group's rate rises**, for a measure
whose gap increases in the group's rate and follows the rate difference. -/
theorem abs_cellGap_lt_of_below (inc : IncreasingInGroupRate M) (sign : TracksRateDifference M)
    (h : IsCell a b w) (h' : IsCell a' b w) (lt : a < a') (below : a' ≤ b) :
    |cellGap M a' b w| < |cellGap M a b w| := by
  have nonpos : cellGap M a' b w ≤ 0 := not_lt.1 fun pos => ((sign h').1.1 pos).not_ge below
  rw [abs_of_nonpos nonpos, abs_of_nonpos ((inc h h' lt).le.trans nonpos)]
  exact neg_lt_neg (inc h h' lt)

/-- **Counterexample: across the rest's rate the sizes can disagree.** The rest says yes with rate
`2/5` and the group has half of the answers. A group rate of `3/5` is further from the rest than
`11/50` in `|dp|`, by `1/5` against `9/50`. In `|pmi|` it is nearer, `log (3/2)` against
`log (20/11)`. -/
theorem abs_order_differs_across_sides :
    IsCell (3 / 5) (2 / 5) (1 / 2) ∧ IsCell (11 / 50) (2 / 5) (1 / 2) ∧
      |cellGap dp (11 / 50) (2 / 5) (1 / 2)| < |cellGap dp (3 / 5) (2 / 5) (1 / 2)| ∧
      |cellGap pmi (3 / 5) (2 / 5) (1 / 2)| < |cellGap pmi (11 / 50) (2 / 5) (1 / 2)| := by
  have high : IsCell (3 / 5) (2 / 5) (1 / 2) := by constructor <;> norm_num
  have low : IsCell (11 / 50) (2 / 5) (1 / 2) := by constructor <;> norm_num
  refine ⟨high, low, ?_, ?_⟩
  · rw [cellGap_dp high, cellGap_dp low]
    norm_num [abs_of_neg, abs_of_pos]
  · rw [cellGap_pmi high, cellGap_pmi low, abs_of_pos (log_pos (by norm_num)),
      abs_of_neg (log_neg (by norm_num) (by norm_num)), ← log_inv]
    exact log_lt_log (by norm_num) (by norm_num)

/-! ### Sanity checks -/

/-- **Sanity check for the signs and the sizes.** The group rates `9/20 < 3/5`, against `2/5` for
the rest with share `1/3`, form interior cells. The gap of PMI over `log p(y)` is negative in both,
and its size grows as the group's rate moves away from the rest's. -/
theorem tracks_nondegenerate :
    IsCell (9 / 20) (2 / 5) (1 / 3) ∧ IsCell (3 / 5) (2 / 5) (1 / 3) ∧
      cellGap npmiY (9 / 20) (2 / 5) (1 / 3) < 0 ∧
      |cellGap npmiY (9 / 20) (2 / 5) (1 / 3)| < |cellGap npmiY (3 / 5) (2 / 5) (1 / 3)| := by
  obtain ⟨near, far, -, -⟩ := sameOrder_nondegenerate
  have positive := (tracks_neg_npmiY near).1.2 (by norm_num)
  have sizes := abs_cellGap_lt_of_above increasing_neg_npmiY tracks_neg_npmiY near far
    (by norm_num) (by norm_num)
  rw [cellGap_neg] at positive
  rw [cellGap_neg, cellGap_neg, abs_neg, abs_neg] at sizes
  exact ⟨near, far, neg_pos.1 positive, sizes⟩

/-- **Counterexample: the wrong sign.** Three groups of equal size. The group says yes with rate
`21/50` and the rest with rate `2/5`, so the group says yes more often. The gaps of `llr`, `pmiSq`,
`sdc` and `jaccard` are all negative. -/
theorem shareSensitive_wrong_sign (hM : M ∈ shareSensitive) :
    IsCell (21 / 50) (2 / 5) (1 / 3) ∧ 0 < cellGap dp (21 / 50) (2 / 5) (1 / 3) ∧
      cellGap M (21 / 50) (2 / 5) (1 / 3) < 0 := by
  have cell : IsCell (21 / 50) (2 / 5) (1 / 3) := by constructor <;> norm_num
  refine ⟨cell, by rw [cellGap_dp cell]; norm_num, ?_⟩
  rcases hM with rfl | rfl | rfl | rfl
  · rw [cellGap_llr cell, ← log_mul (by norm_num) (by norm_num)]
    exact log_neg (by norm_num) (by norm_num)
  · rw [cellGap_pmiSq cell, two_mul, ← log_mul (by norm_num) (by norm_num),
      ← log_mul (by norm_num) (by norm_num)]
    exact log_neg (by norm_num) (by norm_num)
  · rw [cellGap_sdc, pooledRate]
    norm_num
  · rw [cellGap_jaccard, pooledRate]
    norm_num

end LeanInterp.DifferentialTreatment
