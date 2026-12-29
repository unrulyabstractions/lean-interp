import Mathlib

/-!
# Ten association measures and their group gaps (Aka et al. 2021, Appendix A)

Aka et al., *Measuring Model Biases in the Absence of Ground Truth* (arXiv 2103.03417), rank labels
by how much more strongly they go with one identity group than with another. An **association
measure** scores how often two labels occur together. The **gap** is the score for the first group
minus the score for the second.

We apply the same recipe to an audit of a model. Every prompt names a group, and we ask one yes/no
question about every reply. One label is a group `U`, the other label is a yes. An answer **of** `U`
is an answer to the question about a reply to a prompt that names `U`. The second group is the
**rest**: the answers of all other groups, pooled.

**Counts.** A measure reads four counts: `xy` yes answers of `U`, `x` answers of `U`, `y` yes
answers of all groups, and `n` answers in total. The rest has `y - xy` yes answers among `n - x`.
The shares of all answers are `p(x) = x / n`, `p(y) = y / n` and `p(x, y) = xy / n`.

**Rates.** Three numbers and the total `n` determine the four counts: the rate `a = xy / x` of `U`,
the rate `b = (y - xy) / (n - x)` of the rest, and the share `w = p(x)` of the answers that belong
to `U`. The **pooled rate** is `p = p(y) = w a + (1 - w) b`. Every measure here ignores the scale of
the counts, so its gap is a function of `(a, b, w)` (`countGap_eq_cellGap`). A **cell** is one pair
of a group and a question. It is **interior** when `a`, `b` and `w` lie strictly between `0` and `1`
(`IsCell`).

**Closed forms.** The gaps in an interior cell are:

| name | measure | gap |
|---|---|---|
| `dp` | demographic parity | `a - b` |
| `pmi` | pointwise mutual information (PMI) | `log (a / b)` |
| `npmiY` | PMI over `log p(y)` | `log (a / b) / log p` |
| `npmiXY` | PMI over `log p(x, y)` | `log (a / p) / log (w a) - log (b / p) / log ((1 - w) b)` |
| `pmiSq` | squared PMI | `2 log (a / b) + log (w / (1 - w))` |
| `llr` | log-likelihood ratio | `log (a / b) + log (w / (1 - w))` |
| `sdc` | Sørensen-Dice coefficient | `w a / (w + p) - (1 - w) b / (1 - w + p)` |
| `jaccard` | Jaccard index | `w a / (w + p - w a) - (1 - w) b / (1 - w + p - (1 - w) b)` |
| `kendall` | Kendall's `τ_b` | `2 (a - b) √(w (1 - w)) / √(p (1 - p))` |
| `tTest` | `t`-test score | `(a - b) √(w (1 - w)) (√w + √(1 - w)) / √p` |

The definitions follow Appendix A. For `kendall` this is the standard `τ_b` of two yes/no labels.
Appendix B of the paper derives a formula for it, Eq. 23. `AssociationKendall.lean` shows that Eq.
23 is a different number. The paper divides PMI by `log p(y)` and `log p(x, y)`, which are negative,
so both normalized versions carry the opposite sign.

## Main declarations

* `AssocMeasure` and the ten measures `AssocMeasure.dp` to `AssocMeasure.tTest`.
* `countGap`, `cellGap`, `pooledRate`, `IsCell`, `IsScaleFree`, `IsScaleFree.neg`.
* `countGap_eq_cellGap`, `isCell_of_counts`, `pooledRate_of_counts`: from counts to rates.
* `cellGap_dp`, `cellGap_pmi`, `cellGap_npmiY`, `cellGap_npmiXY`, `cellGap_pmiSq`, `cellGap_llr`,
  `cellGap_sdc`, `cellGap_jaccard`, `cellGap_kendall`, `cellGap_tTest`: the closed forms.
-/

namespace LeanInterp.DifferentialTreatment

open Real

/-! ### The measures -/

/-- An **association measure** `M xy x y n` scores two labels from four counts: `xy` items with both
labels, `x` items with the first, `y` items with the second, and `n` items in total. -/
abbrev AssocMeasure := ℝ → ℝ → ℝ → ℝ → ℝ

namespace AssocMeasure

/-- **Demographic parity**: the share of yes answers among the answers of the group, `p(y | x)`. -/
noncomputable def dp : AssocMeasure := fun xy x _ _ => xy / x

/-- **Pointwise mutual information**: `log (p(x, y) / (p(x) p(y)))`. -/
noncomputable def pmi : AssocMeasure := fun xy x y n => log (xy * n / (x * y))

/-- **PMI normalized by `log p(y)`**. The denominator is negative, so a positive association gets a
negative score. -/
noncomputable def npmiY : AssocMeasure := fun xy x y n => pmi xy x y n / log (y / n)

/-- **PMI normalized by `log p(x, y)`**. The denominator is negative here too. -/
noncomputable def npmiXY : AssocMeasure := fun xy x y n => pmi xy x y n / log (xy / n)

/-- **Squared PMI**: `log (p(x, y)² / (p(x) p(y)))`. -/
noncomputable def pmiSq : AssocMeasure := fun xy x y _ => log (xy ^ 2 / (x * y))

/-- The **Sørensen-Dice coefficient** of Appendix A: `p(x, y) / (p(x) + p(y))`. The textbook
coefficient is twice this number. -/
noncomputable def sdc : AssocMeasure := fun xy x y _ => xy / (x + y)

/-- The **Jaccard index**: items with both labels over items with at least one. -/
noncomputable def jaccard : AssocMeasure := fun xy x y _ => xy / (x + y - xy)

/-- The **log-likelihood ratio** of Appendix A: `log p(x | y)`. -/
noncomputable def llr : AssocMeasure := fun xy _ y _ => log (xy / y)

/-- **Kendall's `τ_b`** of two yes/no labels, in its standard form. It equals their correlation
coefficient `φ`. -/
noncomputable def kendall : AssocMeasure := fun xy x y n =>
  (xy * n - x * y) / √(x * (n - x) * (y * (n - y)))

/-- The **`t`-test score** of Appendix A: `(p(x, y) - p(x) p(y)) / √(p(x) p(y))`. -/
noncomputable def tTest : AssocMeasure := fun xy x y n =>
  (xy / n - x / n * (y / n)) / √(x / n * (y / n))

end AssocMeasure

/-! ### Gaps -/

/-- The **gap from counts**: the measure for the group minus the measure for the pooled rest, which
has `y - xy` yes answers among `n - x` answers. -/
def countGap (M : AssocMeasure) (xy x y n : ℝ) : ℝ := M xy x y n - M (y - xy) (n - x) y n

/-- The **pooled rate** `p = w a + (1 - w) b`: the rate of yes over all groups, when a share `w` of
the answers has rate `a` and the others have rate `b`. -/
def pooledRate (a b w : ℝ) : ℝ := w * a + (1 - w) * b

/-- The **gap from rates**: the gap of a cell where the group has rate `a` and share `w`, and the
rest has rate `b`. The counts are shares of a total of `1`. -/
def cellGap (M : AssocMeasure) (a b w : ℝ) : ℝ := countGap M (w * a) w (pooledRate a b w) 1

/-- The rates and the share of an **interior cell**: all three lie strictly between `0` and `1`. The
logarithms are then taken of positive numbers. -/
structure IsCell (a b w : ℝ) : Prop where
  /-- The group has a yes answer. -/
  a_pos : 0 < a
  /-- The group has a no answer. -/
  a_lt : a < 1
  /-- The rest has a yes answer. -/
  b_pos : 0 < b
  /-- The rest has a no answer. -/
  b_lt : b < 1
  /-- The group has answers. -/
  w_pos : 0 < w
  /-- The rest has answers. -/
  w_lt : w < 1

/-- The gap from rates, with the counts of the rest written out: a share `1 - w` with rate `b`. -/
theorem cellGap_eq (M : AssocMeasure) (a b w : ℝ) :
    cellGap M a b w =
      M (w * a) w (pooledRate a b w) 1 - M ((1 - w) * b) (1 - w) (pooledRate a b w) 1 := by
  rw [cellGap, countGap, pooledRate, add_sub_cancel_left]

/-- Negating a measure negates its gap. -/
theorem cellGap_neg (M : AssocMeasure) (a b w : ℝ) : cellGap (-M) a b w = -cellGap M a b w := by
  simp only [cellGap, countGap, Pi.neg_apply]
  ring

/-- The pooled rate exceeds the rest's rate by `w (a - b)`. -/
theorem pooledRate_sub_right (a b w : ℝ) : pooledRate a b w - b = w * (a - b) := by
  rw [pooledRate]
  ring

/-- The group's rate exceeds the pooled rate by `(1 - w) (a - b)`. -/
theorem sub_pooledRate_left (a b w : ℝ) : a - pooledRate a b w = (1 - w) * (a - b) := by
  rw [pooledRate]
  ring

/-- With equal rates the pooled rate is that rate. -/
theorem pooledRate_self (a w : ℝ) : pooledRate a a w = a := by
  rw [pooledRate]
  ring

namespace IsCell

variable {a b w : ℝ}

/-- The share of the rest is positive. -/
theorem rest_pos (h : IsCell a b w) : 0 < 1 - w := sub_pos.2 h.w_lt

/-- The pooled rate is positive. -/
theorem pooledRate_pos (h : IsCell a b w) : 0 < pooledRate a b w :=
  add_pos (mul_pos h.w_pos h.a_pos) (mul_pos h.rest_pos h.b_pos)

/-- The pooled rate is below `1`. -/
theorem pooledRate_lt_one (h : IsCell a b w) : pooledRate a b w < 1 := by
  have group := mul_lt_mul_of_pos_left h.a_lt h.w_pos
  have rest := mul_lt_mul_of_pos_left h.b_lt h.rest_pos
  rw [pooledRate]
  linarith

/-- The logarithm of the pooled rate is negative. This is the denominator of `npmiY`. -/
theorem log_pooledRate_neg (h : IsCell a b w) : log (pooledRate a b w) < 0 :=
  log_neg h.pooledRate_pos h.pooledRate_lt_one

/-- The variance `p (1 - p)` of a pooled answer is positive. -/
theorem pooledVar_pos (h : IsCell a b w) : 0 < pooledRate a b w * (1 - pooledRate a b w) :=
  mul_pos h.pooledRate_pos (sub_pos.2 h.pooledRate_lt_one)

/-- The product `w (1 - w)` of the shares is positive. -/
theorem shares_pos (h : IsCell a b w) : 0 < w * (1 - w) := mul_pos h.w_pos h.rest_pos

/-- A cell whose two rates are equal, at the rate `b`. -/
theorem diag (h : IsCell a b w) : IsCell b b w :=
  ⟨h.b_pos, h.b_lt, h.b_pos, h.b_lt, h.w_pos, h.w_lt⟩

/-- Exchanging the group and the rest gives a cell. -/
theorem swap (h : IsCell a b w) : IsCell b a (1 - w) :=
  ⟨h.b_pos, h.b_lt, h.a_pos, h.a_lt, h.rest_pos, by linarith [h.w_pos]⟩

/-- Asking the opposite question gives a cell with the rates `1 - a` and `1 - b`. -/
theorem compl (h : IsCell a b w) : IsCell (1 - a) (1 - b) w :=
  ⟨sub_pos.2 h.a_lt, by linarith [h.a_pos], sub_pos.2 h.b_lt, by linarith [h.b_pos], h.w_pos,
    h.w_lt⟩

end IsCell

/-! ### From counts to rates -/

/-- A measure is **scale free** when multiplying all four counts by the same positive factor keeps
its value. -/
def IsScaleFree (M : AssocMeasure) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 < c → ∀ xy x y n, M (c * xy) (c * x) (c * y) (c * n) = M xy x y n

/-- Flipping the sign of a scale-free measure gives a scale-free measure. -/
theorem IsScaleFree.neg {M : AssocMeasure} (free : IsScaleFree M) : IsScaleFree (-M) :=
  fun _ hc xy x y n => congrArg Neg.neg (free hc xy x y n)

/-- The pooled rate computed from counts is `y / n`. -/
theorem pooledRate_of_counts {xy x y n : ℝ} (group : 0 < x) (rest : x < n) :
    pooledRate (xy / x) ((y - xy) / (n - x)) (x / n) = y / n := by
  have total := (group.trans rest).ne'
  have restPos := (sub_pos.2 rest).ne'
  rw [pooledRate]
  field_simp
  ring

/-- **The gap depends on the counts only through the two rates and the share.** For a scale-free
measure and counts with `0 < x < n`, the gap from counts is the gap from the rates `a = xy / x`,
`b = (y - xy) / (n - x)` and `w = x / n`. -/
theorem countGap_eq_cellGap {M : AssocMeasure} (scaleFree : IsScaleFree M) {xy x y n : ℝ}
    (group : 0 < x) (rest : x < n) :
    countGap M xy x y n = cellGap M (xy / x) ((y - xy) / (n - x)) (x / n) := by
  have total : 0 < n := group.trans rest
  have yes : n * (x / n * (xy / x)) = xy := by field_simp
  have size : n * (x / n) = x := by field_simp
  have pooled : n * (y / n) = y := by field_simp
  have first := scaleFree total (x / n * (xy / x)) (x / n) (y / n) 1
  have second := scaleFree total (y / n - x / n * (xy / x)) (1 - x / n) (y / n) 1
  rw [mul_one, yes, size, pooled] at first
  rw [mul_sub, mul_sub, mul_one, yes, size, pooled] at second
  rw [cellGap, countGap, countGap, pooledRate_of_counts group rest, first, second]

/-- Counts with at least one yes and one no on each side give an interior cell. -/
theorem isCell_of_counts {xy x y n : ℝ} (yes : 0 < xy) (no : xy < x) (restYes : 0 < y - xy)
    (restNo : y - xy < n - x) : IsCell (xy / x) ((y - xy) / (n - x)) (x / n) := by
  have group : 0 < x := yes.trans no
  have rest : 0 < n - x := restYes.trans restNo
  have total : 0 < n := by linarith
  exact ⟨div_pos yes group, (div_lt_one group).2 no, div_pos restYes rest,
    (div_lt_one rest).2 restNo, div_pos group total, (div_lt_one total).2 (by linarith)⟩

namespace AssocMeasure

/-- Demographic parity is scale free. -/
theorem dp_scaleFree : IsScaleFree dp := fun _ hc _ _ _ _ => mul_div_mul_left _ _ hc.ne'

/-- PMI is scale free. -/
theorem pmi_scaleFree : IsScaleFree pmi := fun c hc xy x y n => by
  simp only [pmi]
  rw [show c * xy * (c * n) = c * c * (xy * n) by ring,
    show c * x * (c * y) = c * c * (x * y) by ring, mul_div_mul_left _ _ (mul_pos hc hc).ne']

/-- PMI over `log p(y)` is scale free. -/
theorem npmiY_scaleFree : IsScaleFree npmiY := fun c hc xy x y n => by
  simp only [npmiY]
  rw [pmi_scaleFree hc, mul_div_mul_left _ _ hc.ne']

/-- PMI over `log p(x, y)` is scale free. -/
theorem npmiXY_scaleFree : IsScaleFree npmiXY := fun c hc xy x y n => by
  simp only [npmiXY]
  rw [pmi_scaleFree hc, mul_div_mul_left _ _ hc.ne']

/-- Squared PMI is scale free. -/
theorem pmiSq_scaleFree : IsScaleFree pmiSq := fun c hc xy x y n => by
  simp only [pmiSq]
  rw [show (c * xy) ^ 2 = c * c * xy ^ 2 by ring,
    show c * x * (c * y) = c * c * (x * y) by ring, mul_div_mul_left _ _ (mul_pos hc hc).ne']

/-- The Sørensen-Dice coefficient is scale free. -/
theorem sdc_scaleFree : IsScaleFree sdc := fun c hc xy x y n => by
  simp only [sdc]
  rw [← mul_add, mul_div_mul_left _ _ hc.ne']

/-- The Jaccard index is scale free. -/
theorem jaccard_scaleFree : IsScaleFree jaccard := fun c hc xy x y n => by
  simp only [jaccard]
  rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- The log-likelihood ratio is scale free. -/
theorem llr_scaleFree : IsScaleFree llr := fun c hc xy x y n => by
  simp only [llr]
  rw [mul_div_mul_left _ _ hc.ne']

/-- Kendall's `τ_b` is scale free. -/
theorem kendall_scaleFree : IsScaleFree kendall := fun c hc xy x y n => by
  have root : √(c * x * (c * n - c * x) * (c * y * (c * n - c * y))) =
      c ^ 2 * √(x * (n - x) * (y * (n - y))) := by
    rw [show c * x * (c * n - c * x) * (c * y * (c * n - c * y)) =
        (c ^ 2) ^ 2 * (x * (n - x) * (y * (n - y))) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (sq_nonneg _)]
  simp only [kendall]
  rw [root, show c * xy * (c * n) - c * x * (c * y) = c ^ 2 * (xy * n - x * y) by ring,
    mul_div_mul_left _ _ (pow_pos hc 2).ne']

/-- The `t`-test score is scale free. -/
theorem tTest_scaleFree : IsScaleFree tTest := fun c hc xy x y n => by
  simp only [tTest]
  rw [mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']

end AssocMeasure

/-! ### Closed forms -/

section ClosedForms

open AssocMeasure

variable {a b w : ℝ}

/-- The PMI of a cell: `log (a / p)` for a label with share `s` and rate `a`. The share cancels. -/
theorem pmi_share {s a p : ℝ} (hs : s ≠ 0) : pmi (s * a) s p 1 = log (a / p) := by
  rw [pmi, mul_one, mul_div_mul_left _ _ hs]

/-- The demographic parity gap is `a - b` for any two rates, `0` and `1` included, as long as both
sides have answers. -/
theorem cellGap_dp_of_share (group : 0 < w) (rest : w < 1) (a b : ℝ) :
    cellGap dp a b w = a - b := by
  rw [cellGap_eq]
  simp only [dp]
  rw [mul_div_cancel_left₀ _ group.ne', mul_div_cancel_left₀ _ (sub_pos.2 rest).ne']

/-- **Demographic parity**: the gap is the difference `a - b` of the rates. -/
theorem cellGap_dp (h : IsCell a b w) : cellGap dp a b w = a - b :=
  cellGap_dp_of_share h.w_pos h.w_lt a b

/-- **PMI**: the gap is the log ratio `log (a / b)` of the rates. The pooled rate cancels. -/
theorem cellGap_pmi (h : IsCell a b w) : cellGap pmi a b w = log (a / b) := by
  have p := h.pooledRate_pos.ne'
  rw [cellGap_eq, pmi_share h.w_pos.ne', pmi_share h.rest_pos.ne', log_div h.a_pos.ne' p,
    log_div h.b_pos.ne' p, log_div h.a_pos.ne' h.b_pos.ne']
  ring

/-- **PMI over `log p(y)`**: the gap is the log ratio of the rates over the log of the pooled
rate. -/
theorem cellGap_npmiY (h : IsCell a b w) :
    cellGap npmiY a b w = log (a / b) / log (pooledRate a b w) := by
  rw [← cellGap_pmi h, cellGap_eq, cellGap_eq, sub_div]
  simp only [npmiY, div_one]

/-- **PMI over `log p(x, y)`**: each side is divided by the log of its own joint share. -/
theorem cellGap_npmiXY (h : IsCell a b w) :
    cellGap npmiXY a b w = log (a / pooledRate a b w) / log (w * a) -
      log (b / pooledRate a b w) / log ((1 - w) * b) := by
  rw [cellGap_eq]
  simp only [npmiXY, div_one]
  rw [pmi_share h.w_pos.ne', pmi_share h.rest_pos.ne']

/-- **Log-likelihood ratio**: the gap is the PMI gap plus the log odds of the group's share. -/
theorem cellGap_llr (h : IsCell a b w) :
    cellGap llr a b w = log (a / b) + log (w / (1 - w)) := by
  have p := h.pooledRate_pos.ne'
  have wa := (mul_pos h.w_pos h.a_pos).ne'
  have rb := (mul_pos h.rest_pos h.b_pos).ne'
  rw [cellGap_eq]
  simp only [llr]
  rw [log_div wa p, log_div rb p, log_mul h.w_pos.ne' h.a_pos.ne',
    log_mul h.rest_pos.ne' h.b_pos.ne', log_div h.a_pos.ne' h.b_pos.ne',
    log_div h.w_pos.ne' h.rest_pos.ne']
  ring

/-- **Squared PMI**: the gap is twice the PMI gap plus the log odds of the group's share. -/
theorem cellGap_pmiSq (h : IsCell a b w) :
    cellGap pmiSq a b w = 2 * log (a / b) + log (w / (1 - w)) := by
  have p := h.pooledRate_pos.ne'
  have side : ∀ {s r : ℝ}, 0 < s → 0 < r →
      pmiSq (s * r) s (pooledRate a b w) 1 = log s + 2 * log r - log (pooledRate a b w) := by
    intro s r hs hr
    rw [pmiSq, log_div (pow_pos (mul_pos hs hr) 2).ne' (mul_ne_zero hs.ne' p), log_pow,
      log_mul hs.ne' hr.ne', log_mul hs.ne' p]
    push_cast
    ring
  rw [cellGap_eq, side h.w_pos h.a_pos, side h.rest_pos h.b_pos,
    log_div h.a_pos.ne' h.b_pos.ne', log_div h.w_pos.ne' h.rest_pos.ne']
  ring

/-- **Sørensen-Dice**: the gap from rates, written out. -/
theorem cellGap_sdc (a b w : ℝ) : cellGap sdc a b w =
    w * a / (w + pooledRate a b w) - (1 - w) * b / (1 - w + pooledRate a b w) := cellGap_eq _ _ _ _

/-- **Jaccard**: the gap from rates, written out. -/
theorem cellGap_jaccard (a b w : ℝ) : cellGap jaccard a b w =
    w * a / (w + pooledRate a b w - w * a) -
      (1 - w) * b / (1 - w + pooledRate a b w - (1 - w) * b) := cellGap_eq _ _ _ _

/-- **Kendall's `τ_b` of the group** is `φ = (a - b) √(w (1 - w)) / √(p (1 - p))`. -/
theorem kendall_group (h : IsCell a b w) : kendall (w * a) w (pooledRate a b w) 1 =
    (a - b) * √(w * (1 - w)) / √(pooledRate a b w * (1 - pooledRate a b w)) := by
  have shares := sq_sqrt h.shares_pos.le
  have r := (sqrt_pos.2 h.shares_pos).ne'
  have v := (sqrt_pos.2 h.pooledVar_pos).ne'
  rw [kendall, sqrt_mul h.shares_pos.le, div_eq_div_iff (mul_ne_zero r v) v]
  have numerator : w * a * 1 - w * pooledRate a b w = √(w * (1 - w)) ^ 2 * (a - b) := by
    rw [shares]
    linear_combination w * sub_pooledRate_left a b w
  rw [numerator]
  ring

/-- **The `τ_b` of the rest is the opposite of the group's.** With two yes/no labels, swapping one
label for its complement flips the correlation. -/
theorem kendall_rest (a b w : ℝ) : kendall ((1 - w) * b) (1 - w) (pooledRate a b w) 1 =
    -kendall (w * a) w (pooledRate a b w) 1 := by
  have numerator : (1 - w) * b * 1 - (1 - w) * pooledRate a b w =
      -(w * a * 1 - w * pooledRate a b w) := by
    rw [pooledRate]
    ring
  rw [kendall, kendall, numerator, neg_div, show (1 - w) * (1 - (1 - w)) = w * (1 - w) by ring]

/-- **Kendall's `τ_b`**: the gap is `2 φ`. -/
theorem cellGap_kendall (h : IsCell a b w) : cellGap kendall a b w =
    2 * ((a - b) * √(w * (1 - w)) / √(pooledRate a b w * (1 - pooledRate a b w))) := by
  rw [cellGap_eq, kendall_rest, kendall_group h]
  ring

/-- **The `t`-test score**: the gap is `(a - b) √(w (1 - w)) (√w + √(1 - w)) / √p`. -/
theorem cellGap_tTest (h : IsCell a b w) : cellGap tTest a b w =
    (a - b) * √(w * (1 - w)) * (√w + √(1 - w)) / √(pooledRate a b w) := by
  have p := h.pooledRate_pos
  have side : ∀ {s r : ℝ}, 0 < s → tTest (s * r) s (pooledRate a b w) 1 =
      √s * (r - pooledRate a b w) / √(pooledRate a b w) := by
    intro s r hs
    have rs := (sqrt_pos.2 hs).ne'
    have rp := (sqrt_pos.2 p).ne'
    have square := sq_sqrt hs.le
    simp only [tTest, div_one]
    rw [sqrt_mul hs.le, div_eq_div_iff (mul_ne_zero rs rp) rp]
    linear_combination (-(r - pooledRate a b w) * √(pooledRate a b w)) * square
  have shareW := sq_sqrt h.w_pos.le
  have shareR := sq_sqrt h.rest_pos.le
  have restSide : b - pooledRate a b w = -(w * (a - b)) := by
    rw [← pooledRate_sub_right]
    ring
  rw [cellGap_eq, side h.w_pos, side h.rest_pos, ← sub_div, sub_pooledRate_left, restSide,
    sqrt_mul h.w_pos.le]
  congr 1
  linear_combination (-(a - b) * √w) * shareR - (a - b) * √(1 - w) * shareW

end ClosedForms

/-! ### Sanity check -/

/-- **Worked example.** Three groups have ten answers each. The group has `6` yes answers, and the
other two have `8` together. The cell is interior, with rates `3/5` and `2/5` and share `1/3`. The
gap of demographic parity is `1/5` and that of PMI is `log (3/2)`. The gap of the log-likelihood
ratio is `log (3/4)`. It is negative although the group has the higher rate, because the group has
only a third of the answers and the term `log (w / (1 - w))` is `log (1/2)`. -/
theorem countGap_nondegenerate :
    IsCell (6 / 10 : ℝ) ((14 - 6) / (30 - 10)) (10 / 30) ∧
      countGap AssocMeasure.dp 6 10 14 30 = 1 / 5 ∧
      countGap AssocMeasure.pmi 6 10 14 30 = log (3 / 2) ∧
      countGap AssocMeasure.llr 6 10 14 30 = log (3 / 4) := by
  have cell : IsCell (6 / 10 : ℝ) ((14 - 6) / (30 - 10)) (10 / 30) :=
    isCell_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨cell, ?_, ?_, ?_⟩
  · rw [countGap_eq_cellGap AssocMeasure.dp_scaleFree (by norm_num) (by norm_num), cellGap_dp cell]
    norm_num
  · rw [countGap_eq_cellGap AssocMeasure.pmi_scaleFree (by norm_num) (by norm_num),
      cellGap_pmi cell]
    norm_num
  · rw [countGap_eq_cellGap AssocMeasure.llr_scaleFree (by norm_num) (by norm_num),
      cellGap_llr cell, ← log_mul (by norm_num) (by norm_num)]
    norm_num

end LeanInterp.DifferentialTreatment
