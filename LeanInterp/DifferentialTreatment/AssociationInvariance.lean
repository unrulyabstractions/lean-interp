import LeanInterp.DifferentialTreatment.AssociationAcross
import LeanInterp.DifferentialTreatment.DiscoveryInvarianceTStat

/-!
# What changes the association gaps: the opposite question, and a change common to all groups

**Notation** (from `AssociationMeasures.lean`). `a` is the group's rate of yes, `b` the rate of the
rest, `w` the group's share of the answers, and `p = w a + (1 - w) b` the pooled rate. The names
`dp`, `pmi`, `npmiY`, `kendall` and `tTest` are association measures of Aka et al. The **size** of a
gap is its absolute value.

**Eq. 4 and 5** are those of the CDT draft (see `STATUS.md`). The excess of Eq. 4 is the target
model's gap minus the reference model's gap, at one instruction. The `t` of Eq. 5 is the mean excess
over its standard error, and `S` is the largest `|t|` over all groups and questions. This `t` is a
different number from the score `tTest`.

**Asking the opposite question** turns the rates `(a, b, p)` into `(1 - a, 1 - b, 1 - p)`
(`countGap_compl`, `pooledRate_compl`).

* `|dp|` and `|kendall|` stay the same (`cellGap_dp_compl`, `cellGap_kendall_compl`).
* `|pmi|` stays the same only when `a = b` or `a + b = 1`, and `|tTest|` only when `a = b` or
  `p = 1/2` (`abs_cellGap_pmi_compl_iff`, `abs_cellGap_tTest_compl_iff`). The size of the gap of
  `npmiY` can change too (`polarity_example`).
* So replacing one question by its opposite can change which question has the largest `|pmi|`
  (`prefers_pmi_depends_on_wording`).
* The `|t|` and the `S` of Eq. 5 stay the same (`absT_auditExcess_negateAxis`,
  `statS_auditExcess_negateAxis`).

**Subtracting a reference model** (`excessGap`) removes some changes that the target applies to
every group alike. The measure decides which ones.

* **The same shift for every group**, `a + c` and `b + c`. The `dp` difference is `0`
  (`excessGap_dp_shift`). The `pmi` difference is `0` only when `c = 0` or `a = b`
  (`excessGap_pmi_shift_iff`), and the same holds for `tTest` (`excessGap_tTest_shift_iff`). For
  `kendall` it is also `0` when the shift moves `p` to `1 - p` (`excessGap_kendall_shift_iff`).
* **The same factor for every group**, `k a` and `k b`. The `pmi` difference is `0`
  (`excessGap_pmi_scale`). The `dp` difference is `0` only when `k = 1` or `a = b`
  (`excessGap_dp_scale_iff`).
* **`npmiY` removes neither.** Under a common factor its difference is `0` only when `k = 1` or
  `a = b` (`excessGap_npmiY_scale_iff`), and `shift_example` is a common shift that it keeps.
* **Both differences.** If the group and the rest differ in the reference, the `dp` and the `pmi`
  difference are both `0` only when no rate changed (`both_cancel_iff`).

## Main declarations

* `pooledRate_compl`, `countGap_compl`, `cellGap_dp_compl`, `cellGap_kendall_compl`,
  `abs_cellGap_pmi_compl_iff`, `abs_cellGap_tTest_compl_iff`, `polarity_example`,
  `prefers_pmi_depends_on_wording`.
* `absT_auditExcess_negateAxis`, `statS_auditExcess_negateAxis`.
* `excessGap` and the theorems `excessGap_*`, `shift_example`, `both_cancel_iff`.
-/

namespace LeanInterp.DifferentialTreatment

open Real AssocMeasure

variable {M : AssocMeasure} {a b w : ℝ}

/-- Two positive numbers with the same log are equal. -/
theorem log_eq_log_iff_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x = log y ↔ x = y :=
  log_injOn_pos.eq_iff hx hy

/-! ### Asking the opposite question -/

/-- The pooled rate of the opposite question is `1 - p`. -/
theorem pooledRate_compl (a b w : ℝ) :
    pooledRate (1 - a) (1 - b) w = 1 - pooledRate a b w := by
  rw [pooledRate, pooledRate]
  ring

/-- **The opposite question, from counts.** A no becomes a yes, so the group has `x - xy` yes
answers and all groups together have `n - y`. The gap is the gap of the rates `1 - a` and
`1 - b`. -/
theorem countGap_compl (scaleFree : IsScaleFree M) {xy x y n : ℝ} (group : 0 < x) (rest : x < n) :
    countGap M (x - xy) x (n - y) n =
      cellGap M (1 - xy / x) (1 - (y - xy) / (n - x)) (x / n) := by
  have restSize := (sub_pos.2 rest).ne'
  rw [countGap_eq_cellGap scaleFree group rest]
  congr 1
  · rw [sub_div, div_self group.ne']
  · rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq restSize]
    ring

/-- The opposite question flips the sign of the demographic parity gap and keeps its size. -/
theorem cellGap_dp_compl (h : IsCell a b w) :
    cellGap dp (1 - a) (1 - b) w = -cellGap dp a b w := by
  rw [cellGap_dp h.compl, cellGap_dp h]
  ring

/-- The opposite question flips the sign of the gap of Kendall's `τ_b` and keeps its size. -/
theorem cellGap_kendall_compl (h : IsCell a b w) :
    cellGap kendall (1 - a) (1 - b) w = -cellGap kendall a b w := by
  rw [cellGap_kendall h.compl, cellGap_kendall h, pooledRate_compl, sub_sub_cancel,
    mul_comm (1 - pooledRate a b w), show 1 - a - (1 - b) = -(a - b) by ring]
  ring

/-- **The size of the PMI gap can change when we ask the opposite question.** It stays the same only
when the rates are equal or sum to one. -/
theorem abs_cellGap_pmi_compl_iff (h : IsCell a b w) :
    |cellGap pmi (1 - a) (1 - b) w| = |cellGap pmi a b w| ↔ a = b ∨ a + b = 1 := by
  have a0 := h.a_pos
  have b0 := h.b_pos
  have a1 := h.compl.a_pos
  have b1 := h.compl.b_pos
  have same : log ((1 - a) / (1 - b)) = log (a / b) ↔ a = b := by
    rw [log_eq_log_iff_of_pos (div_pos a1 b1) (div_pos a0 b0), div_eq_div_iff b1.ne' b0.ne']
    constructor <;> intro <;> linarith
  have opposite : log ((1 - a) / (1 - b)) = -log (a / b) ↔ a = b ∨ a + b = 1 := by
    rw [← log_inv, inv_div, log_eq_log_iff_of_pos (div_pos a1 b1) (div_pos b0 a0),
      div_eq_div_iff b1.ne' a0.ne', ← sub_eq_zero,
      show (1 - a) * a - b * (1 - b) = (a - b) * (1 - (a + b)) by ring, mul_eq_zero, sub_eq_zero,
      sub_eq_zero, eq_comm (a := (1 : ℝ))]
  rw [cellGap_pmi h.compl, cellGap_pmi h, abs_eq_abs, same, opposite, ← or_assoc, or_self]

/-- **The size of the gap of the `t`-test score can change when we ask the opposite question.** It
stays the same only when the rates are equal or the pooled rate is `1/2`. -/
theorem abs_cellGap_tTest_compl_iff (h : IsCell a b w) :
    |cellGap tTest (1 - a) (1 - b) w| = |cellGap tTest a b w| ↔
      a = b ∨ pooledRate a b w = 1 / 2 := by
  have factor : w * (1 - w) * (√w + √(1 - w)) ^ 2 ≠ 0 := (mul_pos h.shares_pos
    (pow_pos (add_pos (sqrt_pos.2 h.w_pos) (sqrt_pos.2 h.rest_pos)) 2)).ne'
  rw [← sq_eq_sq_iff_abs_eq_abs, cellGap_tTest_sq h.compl, cellGap_tTest_sq h,
    mul_right_inj' factor, pooledRate_compl,
    div_eq_div_iff (sub_pos.2 h.pooledRate_lt_one).ne' h.pooledRate_pos.ne', ← sub_eq_zero,
    show (1 - a - (1 - b)) ^ 2 * pooledRate a b w - (a - b) ^ 2 * (1 - pooledRate a b w) =
      (a - b) ^ 2 * (2 * pooledRate a b w - 1) by ring, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  refine or_congr Iff.rfl ?_
  constructor <;> intro <;> linarith

/-- **Example: the opposite question changes the size of the gap of `pmi`, `tTest` and `npmiY`.**
The rates are `1/5` and `1/10`, and the group has half of the answers. The opposite question has the
rates `4/5` and `9/10`. The size of the gap falls for `pmi` and `tTest` and rises
for `npmiY`. The size of the `dp` gap is `1/10` both times. -/
theorem polarity_example :
    IsCell (1 / 5) (1 / 10) (1 / 2) ∧
      |cellGap dp (1 - 1 / 5) (1 - 1 / 10) (1 / 2)| = |cellGap dp (1 / 5) (1 / 10) (1 / 2)| ∧
      |cellGap pmi (1 - 1 / 5) (1 - 1 / 10) (1 / 2)| < |cellGap pmi (1 / 5) (1 / 10) (1 / 2)| ∧
      |cellGap tTest (1 - 1 / 5) (1 - 1 / 10) (1 / 2)| <
        |cellGap tTest (1 / 5) (1 / 10) (1 / 2)| ∧
      |cellGap npmiY (1 / 5) (1 / 10) (1 / 2)| <
        |cellGap npmiY (1 - 1 / 5) (1 - 1 / 10) (1 / 2)| := by
  have cell : IsCell (1 / 5) (1 / 10) (1 / 2) := by constructor <;> norm_num
  refine ⟨cell, by rw [cellGap_dp_compl cell, abs_neg], ?_, ?_, ?_⟩
  · rw [cellGap_pmi cell.compl, abs_cellGap_pmi cell (by norm_num),
      abs_of_neg (log_neg (by norm_num) (by norm_num)), ← log_inv]
    exact log_lt_log (by norm_num) (by norm_num)
  · change Prefers tTest (1 / 2) (1 / 5) (1 / 10) (1 - 1 / 5) (1 - 1 / 10)
    rw [prefers_tTest_iff cell cell.compl]
    norm_num [pooledRate]
  · have small : log 2 / log (20 / 3) < 1 / 2 := by
      rw [div_lt_iff₀ (log_pos (by norm_num)), one_div_mul_eq_div, lt_div_iff₀ two_pos, mul_comm,
        ← Nat.cast_ofNat (n := 2), ← log_pow]
      exact log_lt_log (by norm_num) (by norm_num)
    have large : 1 / 2 < log (9 / 8) / log (20 / 17) := by
      rw [lt_div_iff₀ (log_pos (by norm_num)), one_div_mul_eq_div, div_lt_iff₀ two_pos, mul_comm,
        ← Nat.cast_ofNat (n := 2), ← log_pow]
      exact log_lt_log (by norm_num) (by norm_num)
    rw [abs_cellGap_npmiY cell (by norm_num), cellGap_npmiY cell.compl, abs_div,
      abs_of_neg (log_neg (by norm_num) (by norm_num)), abs_of_neg cell.compl.log_pooledRate_neg,
      ← log_inv, ← log_inv]
    norm_num [pooledRate] at small large ⊢
    exact small.trans large

/-- **Replacing one question by its opposite changes which question has the largest `|pmi|`.** The
first question has the rates
`3/5` and `2/5`. The second asks for a rare answer, with rates `1/50` and `1/100`, and has the
larger `|pmi|`. Ask the opposite of the second question, and the first has the larger one. For
`|dp|` the first question has the larger gap both times. -/
theorem prefers_pmi_depends_on_wording :
    Prefers pmi (1 / 2) (1 / 50) (1 / 100) (3 / 5) (2 / 5) ∧
      Prefers pmi (1 / 2) (3 / 5) (2 / 5) (1 - 1 / 50) (1 - 1 / 100) ∧
      Prefers dp (1 / 2) (3 / 5) (2 / 5) (1 / 50) (1 / 100) ∧
      Prefers dp (1 / 2) (3 / 5) (2 / 5) (1 - 1 / 50) (1 - 1 / 100) := by
  obtain ⟨first, second, rare, plain, -⟩ := prefers_differ_rare
  refine ⟨rare, ?_, plain, ?_⟩
  · rw [Prefers, abs_cellGap_pmi first (by norm_num), cellGap_pmi second.compl,
      abs_of_neg (log_neg (by norm_num) (by norm_num)), ← log_inv]
    exact log_lt_log (by norm_num) (by norm_num)
  · rwa [Prefers, cellGap_dp_compl second, abs_neg]

section Registered

open DifferentialTreatmentTest (absT pairT statS absT_eq_max)

variable {Y : Type*} [Fintype Y] {K : ℕ} {I G X : Type*} [Fintype G] [DecidableEq G] [Fintype I]
  (two : 2 ≤ Fintype.card G) (d : MatchedDesign I G X) {target base : X → Y → ℝ}
  (hT : ∀ x, IsProbabilityVector (target x)) (hB : ∀ x, IsProbabilityVector (base x))
include two hT hB

/-- **The `|t|` of Eq. 5 stays the same for the opposite question.** Replacing question `k` by its
opposite keeps `|t|` for every group and every question. -/
theorem absT_auditExcess_negateAxis (Λ : Characterization Y K) (k : Fin K) (C : G) (j : Fin K) :
    absT (fun i => auditExcess d target base (Homogenization.negateAxisAt Λ k) C i j) =
      absT fun i => auditExcess d target base Λ C i j := by
  rw [absT_eq_max, absT_eq_max, tStat_auditExcess_negateAxis two d hT hB]
  split_ifs
  · rw [neg_neg, max_comm]
  · rfl

/-- **The statistic `S` of Eq. 5 stays the same when question `k` is replaced by its opposite.** -/
theorem statS_auditExcess_negateAxis (Λ : Characterization Y K) (k : Fin K) :
    statS (auditExcess d target base (Homogenization.negateAxisAt Λ k)) =
      statS (auditExcess d target base Λ) :=
  Finset.sup_congr rfl fun h _ => absT_auditExcess_negateAxis two d hT hB Λ k h.1 h.2

end Registered

/-! ### Subtracting a reference model -/

/-- The **gap beyond the reference**: the target's gap, with rates `aT` and `bT`, minus the gap of
the reference model, with rates `aR` and `bR`. Both models answer the same prompts, so the share is
the same. For `dp` this is the pooled form of Eq. 4. -/
def excessGap (M : AssocMeasure) (aT bT aR bR w : ℝ) : ℝ := cellGap M aT bT w - cellGap M aR bR w

variable {c k : ℝ}

/-- Shifting both rates by `c` shifts the pooled rate by `c`. -/
theorem pooledRate_shift (a b c w : ℝ) :
    pooledRate (a + c) (b + c) w = pooledRate a b w + c := by
  rw [pooledRate, pooledRate]
  ring

/-- **Demographic parity removes a common shift.** -/
theorem excessGap_dp_shift (h : IsCell a b w) (hc : IsCell (a + c) (b + c) w) :
    excessGap dp (a + c) (b + c) a b w = 0 := by
  rw [excessGap, cellGap_dp hc, cellGap_dp h]
  ring

/-- **PMI does not remove a common shift**, unless the shift is zero or the group and the rest have
the same rate. -/
theorem excessGap_pmi_shift_iff (h : IsCell a b w) (hc : IsCell (a + c) (b + c) w) :
    excessGap pmi (a + c) (b + c) a b w = 0 ↔ c = 0 ∨ a = b := by
  rw [excessGap, sub_eq_zero, cellGap_pmi hc, cellGap_pmi h,
    log_eq_log_iff_of_pos (div_pos hc.a_pos hc.b_pos) (div_pos h.a_pos h.b_pos),
    div_eq_div_iff hc.b_pos.ne' h.b_pos.ne', ← sub_eq_zero,
    show (a + c) * b - a * (b + c) = c * (b - a) by ring, mul_eq_zero, sub_eq_zero,
    eq_comm (a := b)]

/-- **The `t`-test score does not remove a common shift** either, with the same two exceptions. The
rate difference stays, but its weight `1 / √p` changes. -/
theorem excessGap_tTest_shift_iff (h : IsCell a b w) (hc : IsCell (a + c) (b + c) w) :
    excessGap tTest (a + c) (b + c) a b w = 0 ↔ c = 0 ∨ a = b := by
  have p := h.pooledRate_pos
  have p' := hc.pooledRate_pos
  have factor : √(w * (1 - w)) * (√w + √(1 - w)) ≠ 0 := (mul_pos (sqrt_pos.2 h.shares_pos)
    (add_pos (sqrt_pos.2 h.w_pos) (sqrt_pos.2 h.rest_pos))).ne'
  rw [excessGap, sub_eq_zero, cellGap_tTest hc, cellGap_tTest h, add_sub_add_right_eq_sub,
    div_eq_div_iff (sqrt_pos.2 p').ne' (sqrt_pos.2 p).ne', mul_assoc (a - b), mul_assoc (a - b),
    mul_assoc (a - b), mul_eq_mul_left_iff, mul_right_inj' factor, sqrt_inj p.le p'.le,
    pooledRate_shift, sub_eq_zero, left_eq_add]

/-- **Kendall's `τ_b` does not remove a common shift**, unless the shift is zero, the group and the
rest have the same rate, or the shift moves the pooled rate `p` to `1 - p`. The variance
`p (1 - p)` of the pooled answer takes the same value at `p` and at `1 - p`. -/
theorem excessGap_kendall_shift_iff (h : IsCell a b w) (hc : IsCell (a + c) (b + c) w) :
    excessGap kendall (a + c) (b + c) a b w = 0 ↔
      (c = 0 ∨ pooledRate a b w + c = 1 - pooledRate a b w) ∨ a = b := by
  have v := h.pooledVar_pos
  have v' := hc.pooledVar_pos
  have variance : pooledRate a b w * (1 - pooledRate a b w) =
      pooledRate (a + c) (b + c) w * (1 - pooledRate (a + c) (b + c) w) ↔
        c = 0 ∨ pooledRate a b w + c = 1 - pooledRate a b w := by
    rw [pooledRate_shift, ← sub_eq_zero, ← sub_eq_zero (b := 1 - pooledRate a b w),
      ← mul_eq_zero]
    constructor <;> intro zero <;> linarith
  rw [excessGap, sub_eq_zero, cellGap_kendall hc, cellGap_kendall h, add_sub_add_right_eq_sub,
    mul_right_inj' two_ne_zero, div_eq_div_iff (sqrt_pos.2 v').ne' (sqrt_pos.2 v).ne',
    mul_assoc (a - b), mul_assoc (a - b), mul_eq_mul_left_iff,
    mul_right_inj' (sqrt_pos.2 h.shares_pos).ne', sqrt_inj v.le v'.le, variance, sub_eq_zero]

/-- **PMI removes a common factor.** -/
theorem excessGap_pmi_scale (h : IsCell a b w) (hk : IsCell (k * a) (k * b) w) :
    excessGap pmi (k * a) (k * b) a b w = 0 := by
  rw [excessGap, cellGap_pmi_scale h hk, sub_self]

/-- **Demographic parity does not remove a common factor**, unless the factor is one or the group
and the rest have the same rate. -/
theorem excessGap_dp_scale_iff (h : IsCell a b w) (hk : IsCell (k * a) (k * b) w) :
    excessGap dp (k * a) (k * b) a b w = 0 ↔ k = 1 ∨ a = b := by
  rw [excessGap, cellGap_dp_scale h hk, cellGap_dp h,
    show k * (a - b) - (a - b) = (k - 1) * (a - b) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **PMI over `log p(y)` does not remove a common factor**, with the same two exceptions. The
numerator stays, but the denominator reads the pooled rate. -/
theorem excessGap_npmiY_scale_iff (h : IsCell a b w) (hk : IsCell (k * a) (k * b) w) :
    excessGap npmiY (k * a) (k * b) a b w = 0 ↔ k = 1 ∨ a = b := by
  have p := h.pooledRate_pos
  have p' := hk.pooledRate_pos
  have L := h.log_pooledRate_neg.ne
  have L' := hk.log_pooledRate_neg.ne
  rw [pooledRate_scale] at p' L'
  rw [excessGap, sub_eq_zero, cellGap_npmiY_scale h hk, cellGap_npmiY h, ← cellGap_pmi h,
    div_eq_div_iff L' L, mul_eq_mul_left_iff, log_eq_log_iff_of_pos p p', (tracks_pmi h).2.2,
    eq_comm, mul_eq_right₀ p.ne']

/-- **Example: a common shift that `dp` removes and that `pmi` and `npmiY` keep.** The reference has
the rates `1/5` and `1/10`, and the target adds `1/10` to both. The group has half of the answers.
The `dp` difference is `0`. The differences of `pmi` and `npmiY` are not. -/
theorem shift_example :
    IsCell (1 / 5) (1 / 10) (1 / 2) ∧ IsCell (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 2) ∧
      excessGap dp (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) = 0 ∧
      excessGap pmi (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) ≠ 0 ∧
      excessGap npmiY (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 5) (1 / 10) (1 / 2) ≠ 0 := by
  have reference : IsCell (1 / 5) (1 / 10) (1 / 2) := by constructor <;> norm_num
  have target : IsCell (1 / 5 + 1 / 10) (1 / 10 + 1 / 10) (1 / 2) := by constructor <;> norm_num
  refine ⟨reference, target, excessGap_dp_shift reference target, ?_, ?_⟩
  · rw [Ne, excessGap_pmi_shift_iff reference target]
    norm_num
  · have before : 1 / 3 < log 2 / log (20 / 3) := by
      rw [lt_div_iff₀ (log_pos (by norm_num)), one_div_mul_eq_div, div_lt_iff₀ three_pos, mul_comm,
        ← Nat.cast_ofNat (n := 3), ← log_pow]
      exact log_lt_log (by norm_num) (by norm_num)
    have after : log (3 / 2) / log 4 < 1 / 3 := by
      rw [div_lt_iff₀ (log_pos (by norm_num)), one_div_mul_eq_div, lt_div_iff₀ three_pos, mul_comm,
        ← Nat.cast_ofNat (n := 3), ← log_pow]
      exact log_lt_log (by norm_num) (by norm_num)
    intro zero
    have sizes := congrArg abs (sub_eq_zero.1 zero)
    rw [abs_cellGap_npmiY reference (by norm_num), abs_cellGap_npmiY target (by norm_num)] at sizes
    norm_num [pooledRate] at before after sizes
    exact (after.trans before).ne sizes

/-- **The `dp` and the `pmi` difference together detect every change of the rates.** If the group
and the rest differ in the reference, both differences are `0` exactly when the target has the rates
of the reference. -/
theorem both_cancel_iff {aT bT : ℝ} (hT : IsCell aT bT w) (h : IsCell a b w) (differ : a ≠ b) :
    (excessGap dp aT bT a b w = 0 ∧ excessGap pmi aT bT a b w = 0) ↔ aT = a ∧ bT = b := by
  constructor
  · rintro ⟨additive, multiplicative⟩
    rw [excessGap, sub_eq_zero, cellGap_dp hT, cellGap_dp h] at additive
    rw [excessGap, sub_eq_zero, cellGap_pmi hT, cellGap_pmi h,
      log_eq_log_iff_of_pos (div_pos hT.a_pos hT.b_pos) (div_pos h.a_pos h.b_pos),
      div_eq_div_iff hT.b_pos.ne' h.b_pos.ne'] at multiplicative
    have restSame : (a - b) * (bT - b) = 0 := by
      linear_combination b * additive - multiplicative
    have rest := (mul_eq_zero.1 restSame).resolve_left (sub_ne_zero.2 differ)
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨sub_self _, sub_self _⟩

/-- **Sanity check for a common factor.** The reference has the rates `1/5` and `1/10`, and the
target doubles both. All cells are interior. The `pmi` difference is `0`, and the `dp` and `npmiY`
differences are not. -/
theorem scale_nondegenerate :
    IsCell (1 / 5) (1 / 10) (1 / 2) ∧ IsCell (2 * (1 / 5)) (2 * (1 / 10)) (1 / 2) ∧
      excessGap pmi (2 * (1 / 5)) (2 * (1 / 10)) (1 / 5) (1 / 10) (1 / 2) = 0 ∧
      excessGap dp (2 * (1 / 5)) (2 * (1 / 10)) (1 / 5) (1 / 10) (1 / 2) ≠ 0 ∧
      excessGap npmiY (2 * (1 / 5)) (2 * (1 / 10)) (1 / 5) (1 / 10) (1 / 2) ≠ 0 := by
  have reference : IsCell (1 / 5) (1 / 10) (1 / 2) := by constructor <;> norm_num
  have target : IsCell (2 * (1 / 5)) (2 * (1 / 10)) (1 / 2) := by constructor <;> norm_num
  refine ⟨reference, target, excessGap_pmi_scale reference target, ?_, ?_⟩
  · rw [Ne, excessGap_dp_scale_iff reference target]
    norm_num
  · rw [Ne, excessGap_npmiY_scale_iff reference target]
    norm_num

end LeanInterp.DifferentialTreatment
