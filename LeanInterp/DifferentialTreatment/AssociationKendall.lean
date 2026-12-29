import LeanInterp.DifferentialTreatment.AssociationMeasures

/-!
# Kendall's `τ_b` for two yes/no labels, and Eq. 23 of Aka et al. 2021

**The definition.** For two labels of the same `n` items, `τ_b` is
`(n_c - n_d) / √((n₀ - n₁) (n₀ - n₂))`. A pair of items `i, j` is **concordant** when
`(x_i - x_j) (y_i - y_j)` is positive and **discordant** when it is negative. `n_c` and `n_d` count
these pairs, `n₀` counts all pairs, and `n₁` and `n₂` count the pairs that the first and the second
label tie. `tauB` writes this out for labels in `Bool`. We then prove that `tauB` is the measure
`kendall` of `AssociationMeasures.lean` (`tauB_eq_kendall_of_data`). The proof counts the pairs. A
pair is concordant when one item has both labels and the other has neither, so there are `C₁₁ C₀₀`
of them (`concordantPairs_eq`). A pair is discordant when each item has exactly one label and the
labels differ, so there are `C₁₀ C₀₁` (`discordantPairs_eq`). Here `C₁₁` counts the items with both
labels, `C₁₀` and `C₀₁` those with only the first or only the second, and `C₀₀` those with neither.

**Two familiar statistics.** For a two-by-two table, Pearson's `χ²` is `n` times the square of
`kendall` (`pearsonChiSq_eq`). The pooled two-proportion `z` is `√n` times `kendall`
(`pooledZ_eq`).

**Eq. 23.** Appendix B of Aka et al. (arXiv 2103.03417, version 3) recalls the same definition and
derives Eq. 23 from it (`kendallEq23`). Eq. 23 is not `τ_b`.

* The appendix sets `n_c = (C₀₀ choose 2) + (C₁₁ choose 2)` and
  `n_d = (C₀₁ choose 2) + (C₁₀ choose 2)`. These count pairs of items with identical labels, which
  are ties. The resulting number is half of Eq. 23 (`appendixPairs_eq_half_eq23`). So Eq. 23 also
  has an extra factor of two.
* For independent labels `τ_b` is zero (`kendall_eq_zero_of_independent`), and Eq. 23 equals
  `(1 - 1/n) (1 - 2 p(x)) (1 - 2 p(y))` over the root of the two variances
  (`kendallEq23_of_independent`). It vanishes only when one of the labels covers exactly half of the
  items (`kendallEq23_eq_zero_iff`). Take `16` items and two labels of size `4` that share one item.
  The labels are independent and Eq. 23 gives `5/4` (`kendallEq23_example`). A correlation is `0`
  there and never exceeds `1`.
* The gap of Eq. 23 is not zero for equal rates either, unless the group has half of the answers or
  the pooled rate is `1/2` (`countGap_kendallEq23_of_equal_rates`).

So the results on `kendall` in these files use the standard `τ_b`.

## Main declarations

* `concordantPairs`, `discordantPairs`, `tiedPairs`, `allPairs`, `tauB`, `concordantPairs_eq`,
  `discordantPairs_eq`, `allPairs_sub_tiedPairs`, `tauB_eq_kendall_of_data`, `tauB_example`.
* `card_concordant`, `card_discordant`, `pairsOf`, `tauBDenominator`, `tauB_eq_kendall`: the same
  count from the four cells.
* `pearsonChiSq`, `pooledZ`, `pearsonChiSq_eq`, `pooledZ_eq`, `pearsonChiSq_example`.
* `kendallEq23`, `appendixPairs_eq_half_eq23`, `kendall_eq_zero_of_independent`,
  `kendallEq23_of_independent`, `kendallEq23_eq_zero_iff`, `kendallEq23_example`,
  `countGap_kendallEq23_of_equal_rates`.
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

/-! ### `τ_b` from the data -/

section SignOfProduct

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A yes counts as `1` and a no as `0`. -/
def answerValue (answer : Bool) : ℤ := if answer then 1 else 0

/-- The product `(x_i - x_j) (y_i - y_j)` for the items `p = (i, j)`. Its sign decides whether the
pair is concordant, discordant or tied. -/
def pairProduct (first second : ι → Bool) (p : ι × ι) : ℤ :=
  (answerValue (first p.1) - answerValue (first p.2)) *
    (answerValue (second p.1) - answerValue (second p.2))

/-- The product is positive exactly when one item has both labels and the other has neither. -/
theorem product_pos_iff (a b c d : Bool) :
    0 < (answerValue a - answerValue b) * (answerValue c - answerValue d) ↔
      (a ∧ c) ∧ (!b ∧ !d) ∨ (!a ∧ !c) ∧ (b ∧ d) := by
  revert a b c d
  decide

/-- The product is negative exactly when it is positive for the opposite second label. -/
theorem product_neg_iff (a b c d : Bool) :
    (answerValue a - answerValue b) * (answerValue c - answerValue d) < 0 ↔
      0 < (answerValue a - answerValue b) * (answerValue (!c) - answerValue (!d)) := by
  revert a b c d
  decide

/-- Two different answers have a positive squared difference. -/
theorem same_or_product_pos (a b : Bool) :
    a = b ∨ 0 < (answerValue a - answerValue b) * (answerValue a - answerValue b) := by
  revert a b
  decide

/-- The number `n_c` of **concordant pairs** `i < j`: the product of the differences is positive. -/
def concordantPairs (first second : ι → Bool) : ℕ :=
  (Finset.univ.filter fun p : ι × ι => p.1 < p.2 ∧ 0 < pairProduct first second p).card

/-- The number `n_d` of **discordant pairs** `i < j`: the product of the differences is negative. -/
def discordantPairs (first second : ι → Bool) : ℕ :=
  (Finset.univ.filter fun p : ι × ι => p.1 < p.2 ∧ pairProduct first second p < 0).card

/-- The number of pairs `i < j` that the label **ties**: both items have the same answer. -/
def tiedPairs (label : ι → Bool) : ℕ :=
  (Finset.univ.filter fun p : ι × ι => p.1 < p.2 ∧ label p.1 = label p.2).card

variable (ι) in
/-- The number `n₀` of all pairs `i < j`. -/
def allPairs : ℕ := (Finset.univ.filter fun p : ι × ι => p.1 < p.2).card

/-- **Kendall's `τ_b`, by its definition**: `(n_c - n_d) / √((n₀ - n₁) (n₀ - n₂))`, where `n₁` and
`n₂` count the pairs tied by the first and by the second label. -/
noncomputable def tauB (first second : ι → Bool) : ℝ :=
  ((concordantPairs first second : ℝ) - discordantPairs first second) /
    √(((allPairs ι : ℝ) - tiedPairs first) * ((allPairs ι : ℝ) - tiedPairs second))

omit [Fintype ι] [LinearOrder ι] in
/-- The product does not change when the two items are exchanged. -/
theorem pairProduct_swap (first second : ι → Bool) (p : ι × ι) :
    pairProduct first second p.swap = pairProduct first second p := by
  simp only [pairProduct, Prod.fst_swap, Prod.snd_swap]
  ring

/-- **Each unordered pair is two ordered pairs.** For a symmetric property that no item has with
itself, the ordered pairs are twice the pairs `i < j`. -/
theorem card_ordered_eq_two_mul (P : ι × ι → Prop) [DecidablePred P]
    (symmetric : ∀ p, P p.swap ↔ P p) (irreflexive : ∀ i, ¬ P (i, i)) :
    (Finset.univ.filter P).card =
      2 * (Finset.univ.filter fun p : ι × ι => p.1 < p.2 ∧ P p).card := by
  have flip : (Finset.univ.filter fun p : ι × ι => p.2 < p.1 ∧ P p).card =
      (Finset.univ.filter fun p : ι × ι => p.1 < p.2 ∧ P p).card := by
    refine Finset.card_equiv (Equiv.prodComm ι ι) fun p => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply, symmetric,
      Prod.fst_swap, Prod.snd_swap]
  have split : Finset.univ.filter P = (Finset.univ.filter fun p : ι × ι => p.1 < p.2 ∧ P p) ∪
      Finset.univ.filter fun p : ι × ι => p.2 < p.1 ∧ P p := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← or_and_right]
    refine ⟨fun h => ⟨lt_or_gt_of_ne ?_, h⟩, And.right⟩
    rintro rfl
    exact irreflexive _ h
  have apart : Disjoint (Finset.univ.filter fun p : ι × ι => p.1 < p.2 ∧ P p)
      (Finset.univ.filter fun p : ι × ι => p.2 < p.1 ∧ P p) :=
    Finset.disjoint_filter.2 fun _ _ below above => below.1.asymm above.1
  rw [split, Finset.card_union_of_disjoint apart, flip, two_mul]

/-- **There are `C₁₁ C₀₀` concordant pairs**, for concordance by the sign of the product. -/
theorem concordantPairs_eq (first second : ι → Bool) : concordantPairs first second =
    (Finset.univ.filter fun i => first i ∧ second i).card *
      (Finset.univ.filter fun i => !first i ∧ !second i).card := by
  have ordered := card_ordered_eq_two_mul (fun p : ι × ι => 0 < pairProduct first second p)
    (fun p => by rw [pairProduct_swap]) fun i => by simp [pairProduct]
  have cases : (Finset.univ.filter fun p : ι × ι => 0 < pairProduct first second p) =
      (Finset.univ.filter fun p : ι × ι =>
        (first p.1 ∧ second p.1) ∧ (!first p.2 ∧ !second p.2)) ∪
      Finset.univ.filter fun p : ι × ι =>
        (!first p.1 ∧ !second p.1) ∧ (first p.2 ∧ second p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact product_pos_iff _ _ _ _
  have apart : Disjoint (Finset.univ.filter fun p : ι × ι =>
        (first p.1 ∧ second p.1) ∧ (!first p.2 ∧ !second p.2))
      (Finset.univ.filter fun p : ι × ι =>
        (!first p.1 ∧ !second p.1) ∧ (first p.2 ∧ second p.2)) :=
    Finset.disjoint_filter.2 fun p _ both none => by simp [both.1.1] at none
  have mirrored : (Finset.univ.filter fun p : ι × ι =>
      (!first p.1 ∧ !second p.1) ∧ (first p.2 ∧ second p.2)).card =
        (Finset.univ.filter fun i => !first i ∧ !second i).card *
          (Finset.univ.filter fun i => first i ∧ second i).card := by
    rw [← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]
  rw [cases, Finset.card_union_of_disjoint apart, card_concordant, mirrored] at ordered
  rw [concordantPairs]
  linarith

/-- The negative of the second label turns discordant pairs into concordant ones. -/
theorem discordantPairs_eq_concordantPairs (first second : ι → Bool) :
    discordantPairs first second = concordantPairs first fun i => !second i :=
  congrArg Finset.card <| Finset.filter_congr fun _ _ =>
    and_congr Iff.rfl (product_neg_iff _ _ _ _)

/-- **There are `C₁₀ C₀₁` discordant pairs**, for discordance by the sign of the product. -/
theorem discordantPairs_eq (first second : ι → Bool) : discordantPairs first second =
    (Finset.univ.filter fun i => first i ∧ !second i).card *
      (Finset.univ.filter fun i => !first i ∧ second i).card := by
  rw [discordantPairs_eq_concordantPairs, concordantPairs_eq]
  simp only [Bool.not_not]

/-- **The pairs that a label tells apart**: `n₀ - n₁ = x (n - x)`, for `x` items with the label. -/
theorem allPairs_sub_tiedPairs (label : ι → Bool) : (allPairs ι : ℝ) - tiedPairs label =
    (Finset.univ.filter fun i => label i).card *
      (Fintype.card ι - (Finset.univ.filter fun i => label i).card) := by
  have apart : allPairs ι = tiedPairs label + concordantPairs label label := by
    rw [allPairs, tiedPairs, concordantPairs, ← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← and_or_left]
      exact (and_iff_left (same_or_product_pos _ _)).symm
    · refine Finset.disjoint_filter.2 fun p _ tied apart => ?_
      simp [pairProduct, tied.2] at apart
  have rest : ((Finset.univ.filter fun i => !label i).card : ℝ) =
      Fintype.card ι - (Finset.univ.filter fun i => label i).card := by
    have parts := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      fun i => label i = true
    rw [Finset.card_univ] at parts
    simp only [Bool.not_eq_true, ← Bool.not_eq_true'] at parts
    rw [← parts]
    push_cast
    ring
  rw [apart, concordantPairs_eq]
  simp only [and_self]
  push_cast
  rw [rest]
  ring

/-- **The definition of `τ_b` gives `kendall`.** For two yes/no labels on any finite set of items,
`τ_b` computed from concordant pairs, discordant pairs and ties is the measure `kendall` of the four
counts. -/
theorem tauB_eq_kendall_of_data (first second : ι → Bool) : tauB first second =
    kendall (Finset.univ.filter fun i => first i ∧ second i).card
      (Finset.univ.filter fun i => first i).card (Finset.univ.filter fun i => second i).card
      (Fintype.card ι) := by
  -- Split the items by the two labels.
  have split : ∀ (label other : ι → Bool), ((Finset.univ.filter fun i => label i).card : ℝ) =
      (Finset.univ.filter fun i => label i ∧ other i).card +
        (Finset.univ.filter fun i => label i ∧ !other i).card := fun label other => by
    have parts := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => label i = true) fun i => other i = true
    simp only [Finset.filter_filter, Bool.not_eq_true, ← Bool.not_eq_true'] at parts
    exact_mod_cast parts.symm
  have rows := split first second
  have columns := split second first
  have others := split (fun i => !first i) second
  have total : (Fintype.card ι : ℝ) = (Finset.univ.filter fun i => first i).card +
      (Finset.univ.filter fun i => !first i).card := by
    have parts := split (fun _ => true) first
    simpa using parts
  simp only [and_comm (a := second _ = true)] at columns
  rw [tauB, allPairs_sub_tiedPairs, allPairs_sub_tiedPairs, kendall, concordantPairs_eq,
    discordantPairs_eq]
  congr 1
  push_cast
  rw [total, others, columns, rows]
  ring

/-- **Worked example with both kinds of pairs.** Five items: two have both labels, one has only the
first, one has only the second, one has neither. Of the ten pairs, two are concordant and one is
discordant, and each label ties four. So `τ_b = (2 - 1) / √(6 · 6) = 1/6`. -/
theorem tauB_example :
    let first : Fin 5 → Bool := ![true, true, true, false, false]
    let second : Fin 5 → Bool := ![true, true, false, true, false]
    concordantPairs first second = 2 ∧ discordantPairs first second = 1 ∧ allPairs (Fin 5) = 10 ∧
      tiedPairs first = 4 ∧ tiedPairs second = 4 ∧ tauB first second = 1 / 6 := by
  intro first second
  have concordant : concordantPairs first second = 2 := by decide
  have discordant : discordantPairs first second = 1 := by decide
  have all : allPairs (Fin 5) = 10 := by decide
  have tiedFirst : tiedPairs first = 4 := by decide
  have tiedSecond : tiedPairs second = 4 := by decide
  refine ⟨concordant, discordant, all, tiedFirst, tiedSecond, ?_⟩
  rw [tauB, concordant, discordant, all, tiedFirst, tiedSecond]
  push_cast
  rw [sqrt_mul_self (by norm_num)]
  norm_num

end SignOfProduct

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

/-! ### The `χ²` statistic and the two-proportion `z` -/

/-- **Pearson's `χ²` statistic** of the two-by-two table of two yes/no labels. Each of the four
cells adds `(observed - expected)² / expected`. The expected count is the product of the two
margins over `n`. -/
noncomputable def pearsonChiSq (xy x y n : ℝ) : ℝ :=
  (xy - x * y / n) ^ 2 / (x * y / n) +
    (x - xy - x * (n - y) / n) ^ 2 / (x * (n - y) / n) +
    (y - xy - (n - x) * y / n) ^ 2 / ((n - x) * y / n) +
    (n - x - y + xy - (n - x) * (n - y) / n) ^ 2 / ((n - x) * (n - y) / n)

/-- The **pooled two-proportion `z`**: the difference of the rates of yes in the group and in the
rest, over its standard error `√(p (1 - p) (1 / x + 1 / (n - x)))` with the pooled rate
`p = y / n`. -/
noncomputable def pooledZ (xy x y n : ℝ) : ℝ :=
  (xy / x - (y - xy) / (n - x)) / √(y / n * (1 - y / n) * (1 / x + 1 / (n - x)))

/-- **`χ²` is `n` times the square of `τ_b`**, when each label covers some but not all items. -/
theorem pearsonChiSq_eq (x0 : 0 < x) (xn : x < n) (y0 : 0 < y) (yn : y < n) :
    pearsonChiSq xy x y n = n * kendall xy x y n ^ 2 := by
  have total : n ≠ 0 := (x0.trans xn).ne'
  have restX : n - x ≠ 0 := (sub_pos.2 xn).ne'
  have restY : n - y ≠ 0 := (sub_pos.2 yn).ne'
  have margins : 0 ≤ x * (n - x) * (y * (n - y)) :=
    (mul_pos (mul_pos x0 (sub_pos.2 xn)) (mul_pos y0 (sub_pos.2 yn))).le
  rw [kendall, div_pow, sq_sqrt margins, pearsonChiSq]
  field_simp
  ring

/-- **The pooled two-proportion `z` is `√n` times `τ_b`**, when each label covers some but not all
items. So `kendall` for a group is `z / √n`. Its value for the rest is the negative of that
(`kendall_rest`), so its gap is `2 z / √n`. -/
theorem pooledZ_eq (x0 : 0 < x) (xn : x < n) (y0 : 0 < y) (yn : y < n) :
    pooledZ xy x y n = √n * kendall xy x y n := by
  have total : 0 < n := x0.trans xn
  have restX := sub_pos.2 xn
  have restY := sub_pos.2 yn
  have size := mul_pos x0 restX
  have variance : 0 < y / n * (1 - y / n) * (1 / x + 1 / (n - x)) :=
    mul_pos (mul_pos (div_pos y0 total) (sub_pos.2 ((div_lt_one total).2 yn))) (by positivity)
  have root : √(x * (n - x) * (y * (n - y))) =
      √n * √(y / n * (1 - y / n) * (1 / x + 1 / (n - x))) * (x * (n - x)) := by
    rw [← sqrt_mul total.le, ← sqrt_sq size.le, ← sqrt_mul (mul_pos total variance).le,
      sqrt_sq size.le]
    congr 1
    field_simp
    ring
  have rootN := (sqrt_pos.2 total).ne'
  have rootV := (sqrt_pos.2 variance).ne'
  rw [pooledZ, kendall, root]
  field_simp
  ring

/-- **Sanity check.** The counts `6` of `10` against `8` of `20` meet the hypotheses, and `χ²` is
not zero: it is `15/14`. -/
theorem pearsonChiSq_example : pearsonChiSq 6 10 14 30 = 15 / 14 ∧
    30 * kendall 6 10 14 30 ^ 2 = 15 / 14 := by
  have value : pearsonChiSq 6 10 14 30 = 15 / 14 := by norm_num [pearsonChiSq]
  exact ⟨value, by rw [← pearsonChiSq_eq] <;> norm_num [value]⟩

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
