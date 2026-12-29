import LeanInterp.DifferentialTreatment.AssociationMeasures

/-!
# Eq. 23 of Aka et al. 2021 is not Kendall's `τ_b`

Appendix B of Aka et al. (arXiv 2103.03417, version 3) recalls the definition
`τ_b = (n_c - n_d) / √((n₀ - n₁) (n₀ - n₂))`, where `n_c` counts the concordant pairs of items and
`n_d` the discordant pairs. For two yes/no labels it then derives Eq. 23 (`kendallEq23`). We compare
Eq. 23 with the definition.

A pair of items is **concordant** when one item has both labels and the other has neither, so there
are `C₁₁ C₀₀` concordant pairs (`card_concordant`). It is **discordant** when each item has exactly
one label and the labels differ, so there are `C₁₀ C₀₁` of them (`card_discordant`). Here `C₁₁`
counts the items with both labels, `C₁₀` and `C₀₁` those with only the first or only the second, and
`C₀₀` those with neither.

* The definition with these counts gives the standard `τ_b` of `AssociationMeasures.lean`
  (`tauB_eq_kendall`), and it is zero for independent labels (`kendall_eq_zero_of_independent`).
* The appendix instead sets `n_c = (C₀₀ choose 2) + (C₁₁ choose 2)` and
  `n_d = (C₀₁ choose 2) + (C₁₀ choose 2)`. These count pairs of items with identical labels, which
  are ties. The resulting number is half of Eq. 23 (`appendixPairs_eq_half_eq23`). So Eq. 23 also
  has an extra factor of two.
* For independent labels Eq. 23 equals `(1 - 1/n) (1 - 2 p(x)) (1 - 2 p(y))` over the root of the
  two variances (`kendallEq23_of_independent`). It vanishes only when one of the labels covers
  exactly half of the items (`kendallEq23_eq_zero_iff`). Take `16` items and two labels of size `4`
  that share one item. The labels are independent and Eq. 23 gives `5/4` (`kendallEq23_example`). A
  correlation is `0` there and never exceeds `1`.
* The gap of Eq. 23 is not zero for equal rates either, unless the group has half of the answers or
  the pooled rate is `1/2` (`countGap_kendallEq23_of_equal_rates`).

So the results on `kendall` in these files use the standard `τ_b`.

## Main declarations

* `kendallEq23`, `pairsOf`, `tauBDenominator`, `card_concordant`, `card_discordant`,
  `tauB_eq_kendall`, `appendixPairs_eq_half_eq23`.
* `kendall_eq_zero_of_independent`, `kendallEq23_of_independent`, `kendallEq23_eq_zero_iff`,
  `kendallEq23_example`, `countGap_kendallEq23_of_equal_rates`.
-/

namespace LeanInterp.DifferentialTreatment

open Real AssocMeasure

/-! ### Concordant and discordant pairs -/

section Pairs

variable {ι : Type*} [Fintype ι] (first second : ι → Bool)

/-- **There are `C₁₁ C₀₀` concordant pairs.** We list each pair with the item that has both labels
in front, so every unordered pair is counted once. -/
theorem card_concordant :
    (Finset.univ.filter fun p : ι × ι =>
        (first p.1 ∧ second p.1) ∧ (!first p.2 ∧ !second p.2)).card =
      (Finset.univ.filter fun i => first i ∧ second i).card *
        (Finset.univ.filter fun i => !first i ∧ !second i).card := by
  rw [← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]

/-- **There are `C₁₀ C₀₁` discordant pairs.** We list each pair with the item that has only the
first label in front. -/
theorem card_discordant :
    (Finset.univ.filter fun p : ι × ι =>
        (first p.1 ∧ !second p.1) ∧ (!first p.2 ∧ second p.2)).card =
      (Finset.univ.filter fun i => first i ∧ !second i).card *
        (Finset.univ.filter fun i => !first i ∧ second i).card := by
  rw [← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]

end Pairs

/-- The number of pairs among `m` items, `m (m - 1) / 2`. -/
noncomputable def pairsOf (m : ℝ) : ℝ := m * (m - 1) / 2

/-- Pairs of items that a yes/no label tells apart: `n₀ - n₁ = x (n - x)`. -/
theorem pairsOf_sub (x n : ℝ) : pairsOf n - (pairsOf x + pairsOf (n - x)) = x * (n - x) := by
  simp only [pairsOf]
  ring

variable {xy x y n : ℝ}

/-- The **denominator of `τ_b`**: the root of the numbers of pairs that each label tells apart. -/
noncomputable def tauBDenominator (x y n : ℝ) : ℝ :=
  √((pairsOf n - (pairsOf x + pairsOf (n - x))) * (pairsOf n - (pairsOf y + pairsOf (n - y))))

/-- **The definition of `τ_b` gives the standard form.** The four cells hold `xy`, `x - xy`,
`y - xy` and `n - x - y + xy` items. -/
theorem tauB_eq_kendall (xy x y n : ℝ) :
    (xy * (n - x - y + xy) - (x - xy) * (y - xy)) / tauBDenominator x y n = kendall xy x y n := by
  rw [tauBDenominator, pairsOf_sub, pairsOf_sub, kendall]
  congr 1
  ring

/-! ### Eq. 23 -/

/-- **Eq. 23 of Aka et al.**, their formula for `τ_b`, with `p(x) = x / n`, `p(y) = y / n` and
`p(x, y) = xy / n`. -/
noncomputable def kendallEq23 : AssocMeasure := fun xy x y n =>
  (n ^ 2 * (1 - 2 * (x / n) - 2 * (y / n) + 2 * (xy / n) + 2 * (x / n) * (y / n)) +
      n * (2 * (x / n) + 2 * (y / n) - 4 * (xy / n) - 1)) /
    (n ^ 2 * √((x / n - (x / n) ^ 2) * (y / n - (y / n) ^ 2)))

/-- **The pair counts of the appendix give half of Eq. 23.** They count pairs inside each of the
four cells. -/
theorem appendixPairs_eq_half_eq23 (hn : 0 < n) (xy x y : ℝ) :
    (pairsOf (n - x - y + xy) + pairsOf xy - (pairsOf (y - xy) + pairsOf (x - xy))) /
        tauBDenominator x y n = kendallEq23 xy x y n / 2 := by
  have root : √(x * (n - x) * (y * (n - y))) =
      n ^ 2 * √((x / n - (x / n) ^ 2) * (y / n - (y / n) ^ 2)) := by
    rw [show x * (n - x) * (y * (n - y)) =
        (n ^ 2) ^ 2 * ((x / n - (x / n) ^ 2) * (y / n - (y / n) ^ 2)) by field_simp,
      sqrt_mul (sq_nonneg _), sqrt_sq (sq_nonneg _)]
  rw [tauBDenominator, pairsOf_sub, pairsOf_sub, root, kendallEq23, div_right_comm]
  congr 1
  simp only [pairsOf]
  field_simp
  ring

/-! ### Independent labels -/

/-- The standard `τ_b` is zero when the labels are independent, `p(x, y) = p(x) p(y)`. -/
theorem kendall_eq_zero_of_independent (independent : xy * n = x * y) : kendall xy x y n = 0 := by
  rw [kendall, independent, sub_self, zero_div]

/-- **Eq. 23 for independent labels** is `(1 - 1/n) (1 - 2 p(x)) (1 - 2 p(y))` over the root of the
two variances. -/
theorem kendallEq23_of_independent (hn : 0 < n) (independent : xy * n = x * y) :
    kendallEq23 xy x y n = (1 - 1 / n) * (1 - 2 * (x / n)) * (1 - 2 * (y / n)) /
      √((x / n - (x / n) ^ 2) * (y / n - (y / n) ^ 2)) := by
  have joint : xy / n = x / n * (y / n) := by
    field_simp
    linarith
  have square : n ^ 2 ≠ 0 := (pow_pos hn 2).ne'
  rw [kendallEq23, joint, ← mul_div_mul_left _ (√_) square]
  congr 1
  field_simp
  ring

/-- **For independent labels Eq. 23 vanishes only in a special case**: one of the two labels covers
exactly half of the items. There are at least two items, and both labels cover some but not all of
them. -/
theorem kendallEq23_eq_zero_iff (hn : 1 < n) (x0 : 0 < x) (xn : x < n) (y0 : 0 < y) (yn : y < n)
    (independent : xy * n = x * y) : kendallEq23 xy x y n = 0 ↔ x = n / 2 ∨ y = n / 2 := by
  have total : 0 < n := zero_lt_one.trans hn
  have variance : ∀ {z : ℝ}, 0 < z → z < n → 0 < z / n - (z / n) ^ 2 := fun {z} h0 h1 => by
    have share := (div_lt_one total).2 h1
    have positive := div_pos h0 total
    nlinarith
  have root := (sqrt_pos.2 (mul_pos (variance x0 xn) (variance y0 yn))).ne'
  have size : 1 - 1 / n ≠ 0 := (sub_pos.2 ((div_lt_one total).2 hn)).ne'
  have half : ∀ z : ℝ, 1 - 2 * (z / n) = 0 ↔ z = n / 2 := fun z => by
    rw [sub_eq_zero, ← mul_div_assoc, eq_div_iff total.ne', one_mul, eq_div_iff two_ne_zero,
      mul_comm z, eq_comm]
  rw [kendallEq23_of_independent total independent, div_eq_zero_iff, or_iff_left root, mul_eq_zero,
    mul_eq_zero, or_iff_right size, half, half]

/-- **Counterexample.** There are `16` items, each label covers `4`, and one item has both, so the
labels are independent. The standard `τ_b` is `0`. Eq. 23 gives `5/4`, which is above the largest
value `1` of a correlation. -/
theorem kendallEq23_example :
    (1 : ℝ) * 16 = 4 * 4 ∧ kendall 1 4 4 16 = 0 ∧ kendallEq23 1 4 4 16 = 5 / 4 := by
  have independent : (1 : ℝ) * 16 = 4 * 4 := by norm_num
  refine ⟨independent, kendall_eq_zero_of_independent independent, ?_⟩
  rw [kendallEq23_of_independent (by norm_num) independent,
    show ((4 : ℝ) / 16 - (4 / 16) ^ 2) * (4 / 16 - (4 / 16) ^ 2) = (3 / 16) ^ 2 by norm_num,
    sqrt_sq (by norm_num)]
  norm_num

/-- **The gap of Eq. 23 for a group that answers like the rest.** With equal rates it is
`2 (1 - 1/n) (1 - 2 w) (1 - 2 p)` over the root of the two variances, where `w = x / n` is the
group's share and `p = y / n` the pooled rate. The standard `τ_b` has gap zero there. -/
theorem countGap_kendallEq23_of_equal_rates (hn : 0 < n) (equal : xy * n = x * y) :
    countGap kendallEq23 xy x y n = 2 * (1 - 1 / n) * (1 - 2 * (x / n)) * (1 - 2 * (y / n)) /
      √((x / n - (x / n) ^ 2) * (y / n - (y / n) ^ 2)) := by
  have rest : (y - xy) * n = (n - x) * y := by linarith
  have share : (n - x) / n = 1 - x / n := by field_simp
  rw [countGap, kendallEq23_of_independent hn equal, kendallEq23_of_independent hn rest, share,
    show 1 - x / n - (1 - x / n) ^ 2 = x / n - (x / n) ^ 2 by ring]
  ring

end LeanInterp.DifferentialTreatment
