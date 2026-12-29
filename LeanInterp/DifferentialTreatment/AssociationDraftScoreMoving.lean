import LeanInterp.DifferentialTreatment.AssociationDraftScoreBand

/-!
# The overall rate moves with the group's own rate

`AssociationDraftScoreBand.lean` turns a cutoff `c` on the no-reference score into the two rates
`g p^c` and `g p^(-c)`. There the overall yes rate `p` is held at its value in the data. But the
group's own yes rate `a` is part of `p`. With equal numbers of answers for `N` groups,
`p = (a + S) / N`, where `S` is the sum of the yes rates of the other groups. This file lets `a`
vary, keeps the rates of the other groups fixed, and lets `p` follow `a`. The score is then a
function of `a` alone (`movingScore`, `noReferenceScore_eq_movingScore`).

**What we assume.** Every yes rate is positive, and `g < 1`. The second condition fails only when
all other groups always say yes.

**What stays true.** The score is strictly decreasing in `a` (`movingScore_strictAntiOn`). So a
cutoff `c > 0` on the absolute score still gives a lower rate `L` and an upper rate `H`, with
`L < g < H` (`moving_two_rates`).

**What fails.** `g` is no longer the geometric mean of the two rates. The product `L H` is strictly
below `g²` (`moving_edges_mul_lt`). The reason is that `p` is larger at `H` than at `L`, so `log p`
is closer to zero there and the same score needs a smaller step. On a logarithmic axis the lower
rate is farther from `g` than the upper rate. So `L` and `H` are not the two rates of
`AssociationDraftScoreBand.lean` for any fixed `p` (`moving_edges_not_band`).

**Example.** There are two groups. The other group has the rate `1/3`, and the cutoff is `1`. The
absolute score is at least `1` exactly for `a ≤ 1/15` and for `a ≥ 2/3` (`moving_example`). The
lower rate is a fifth of `1/3` and the upper rate is twice `1/3`.

**The upper rate can lie above `1`.** Then no group reaches it. With two groups, the rate `1/2` for
the other group and the cutoff `3`, no rate from `1/2` to `1` reaches the cutoff
(`moving_upper_above_one`).

In the draft's test the cutoff `c` also depends on the data. Here we hold it fixed.

## Main declarations

* `movingScore`, `noReferenceScore_eq_movingScore`, `movingScore_strictAntiOn`.
* `moving_region`, `moving_edges_around`, `moving_edges_mul_lt`, `moving_edges_not_band`,
  `exists_moving_lower`, `exists_moving_upper`, `moving_two_rates`.
* `moving_example`, `moving_example_not_band`, `moving_upper_above_one`.
-/

namespace LeanInterp.DifferentialTreatment

open Set
open Finset (univ mem_univ add_sum_erase)
open Real (log log_div log_neg log_pos log_one)

/-! ### The score as a function of the group's own rate -/

/-- The **no-reference score as a function of the group's own yes rate** `a`. There are `N` groups
with equal numbers of answers, the yes rates of the others have the sum `S` and the geometric mean
`g`, and the overall yes rate is `(a + S) / N`. -/
noncomputable def movingScore (N S g a : ℝ) : ℝ := log (a / g) / log ((a + S) / N)

/-- **With equal answer shares the no-reference score is `movingScore`** at the group's yes
rate. -/
theorem noReferenceScore_eq_movingScore {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I]
    (two : 2 ≤ Fintype.card G) {x : CountArr G I} (pos : ∀ C, 0 < groupRate x C) {A : ℝ}
    (equal : ∀ C, answersOf x C = A) (C : G) :
    noReferenceScore x C = movingScore (Fintype.card G) (∑ C' ∈ univ.erase C, groupRate x C')
      (othersGeoMean (groupRate x) C) (groupRate x C) := by
  rw [noReferenceScore_eq two pos, movingScore, overallRate_eq_mean equal,
    add_sum_erase _ _ (mem_univ C)]

section Moving

variable {N S g c a : ℝ}

/-- For a rate `a` between `0` and `N - S` the overall yes rate is between `0` and `1`. -/
theorem movingRate_mem (hS : 0 < S) (ha : a ∈ Ioo 0 (N - S)) :
    0 < (a + S) / N ∧ (a + S) / N < 1 := by
  have size : 0 < N := by linarith [ha.1, ha.2]
  exact ⟨div_pos (add_pos ha.1 hS) size, (div_lt_one size).2 (by linarith [ha.2])⟩

/-- The derivative of the score in the group's own rate. -/
theorem hasDerivAt_movingScore (hS : 0 < S) (hg : 0 < g) (ha : a ∈ Ioo 0 (N - S)) :
    HasDerivAt (movingScore N S g)
      ((a⁻¹ * log ((a + S) / N) - log (a / g) * (a + S)⁻¹) / log ((a + S) / N) ^ 2) a := by
  obtain ⟨rate, below⟩ := movingRate_mem hS ha
  have size : N ≠ 0 := by linarith [ha.1, ha.2]
  have sum : a + S ≠ 0 := (add_pos ha.1 hS).ne'
  have top : HasDerivAt (fun t => log (t / g)) a⁻¹ a := by
    have inner : HasDerivAt (fun t => t / g) (1 / g) a := (hasDerivAt_id a).div_const g
    convert inner.log (div_pos ha.1 hg).ne' using 1
    field_simp
  have bottom : HasDerivAt (fun t => log ((t + S) / N)) (a + S)⁻¹ a := by
    have inner : HasDerivAt (fun t => (t + S) / N) (1 / N) a :=
      ((hasDerivAt_id a).add_const S).div_const N
    convert inner.log rate.ne' using 1
    field_simp
  exact top.div bottom (log_neg rate below).ne

/-- **The score falls strictly as the group's own rate rises.** The other groups' yes rates have a
positive sum `S`, at most their number `N - 1`, and their geometric mean `g` is at most `1`. The
overall yes rate moves with the group's own rate `a`, and `a` ranges over the values that keep it
below `1`. -/
theorem movingScore_strictAntiOn (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g ≤ 1) :
    StrictAntiOn (movingScore N S g) (Ioo 0 (N - S)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun a ha => (hasDerivAt_movingScore hS hg ha).continuousAt.continuousWithinAt) fun a ha => ?_
  rw [interior_Ioo] at ha
  obtain ⟨rate, below⟩ := movingRate_mem hS ha
  rw [(hasDerivAt_movingScore hS hg ha).deriv]
  have size : 0 < N := by linarith [ha.1, ha.2]
  have sum : 0 < a + S := add_pos ha.1 hS
  set p := (a + S) / N with hp
  have total : N * p = a + S := by
    rw [hp]
    field_simp
  -- Two uses of `log t ≤ t - 1`, one of them strict because `p ≠ 1`.
  have own : a * (log p - log a) ≤ p - a := by
    have bound := Real.log_le_sub_one_of_pos (div_pos rate ha.1)
    rw [log_div rate.ne' ha.1.ne'] at bound
    calc a * (log p - log a) ≤ a * (p / a - 1) := mul_le_mul_of_nonneg_left bound ha.1.le
      _ = p - a := by
        have := ha.1.ne'
        field_simp
  have rest : S * log p < S * (p - 1) :=
    mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos rate below.ne) hS
  have center : a * log g ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.1.le (Real.log_nonpos hg.le hg1)
  have room : p * (1 + S - N) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos rate.le (by linarith)
  have numerator : (a + S) * log p - a * log (a / g) < 0 := by
    rw [log_div ha.1.ne' hg.ne']
    linarith
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_neg (log_neg rate below))
  have form : a⁻¹ * log p - log (a / g) * (a + S)⁻¹ =
      ((a + S) * log p - a * log (a / g)) / (a * (a + S)) := by
    have := ha.1.ne'
    field_simp
  rw [form]
  exact div_neg_of_neg_of_pos numerator (mul_pos ha.1 sum)

/-- At the geometric mean of the others the score is zero. -/
theorem movingScore_center (N S : ℝ) (hg : g ≠ 0) : movingScore N S g g = 0 := by
  rw [movingScore, div_self hg, log_one, zero_div]

/-! ### The two rates when the overall rate moves -/

/-- **A cutoff still gives a lower and an upper rate.** Let the score be `c` at the rate `L` and
`-c` at the rate `H`. Then the absolute score is at least `c` exactly for `a ≤ L` and for
`a ≥ H`. -/
theorem moving_region (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g ≤ 1) {L H : ℝ}
    (hL : L ∈ Ioo 0 (N - S)) (hH : H ∈ Ioo 0 (N - S)) (atL : movingScore N S g L = c)
    (atH : movingScore N S g H = -c) (ha : a ∈ Ioo 0 (N - S)) :
    c ≤ |movingScore N S g a| ↔ a ≤ L ∨ H ≤ a := by
  have falls := movingScore_strictAntiOn hS hSN hg hg1
  rw [le_abs, le_neg, ← atH, falls.le_iff_ge ha hH, ← atL, falls.le_iff_ge hL ha]

/-- For `g < 1` the two rates lie on the two sides of the geometric mean `g` of the others. -/
theorem moving_edges_around (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g < 1)
    (hc : 0 < c) {L H : ℝ} (hL : L ∈ Ioo 0 (N - S)) (hH : H ∈ Ioo 0 (N - S))
    (atL : movingScore N S g L = c) (atH : movingScore N S g H = -c) : L < g ∧ g < H := by
  have falls := movingScore_strictAntiOn hS hSN hg hg1.le
  have center : g ∈ Ioo 0 (N - S) := ⟨hg, by linarith⟩
  have zero := movingScore_center N S hg.ne'
  constructor
  · rw [← falls.lt_iff_gt center hL, zero, atL]
    exact hc
  · rw [← falls.lt_iff_gt hH center, zero, atH]
    exact neg_neg_of_pos hc

/-- **The geometric mean of the others is not the geometric mean of the two rates.** Let `g < 1`.
When the overall yes rate moves with the group's own rate, the product of the lower and the upper
rate is strictly below `g²`. -/
theorem moving_edges_mul_lt (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g < 1)
    (hc : 0 < c) {L H : ℝ} (hL : L ∈ Ioo 0 (N - S)) (hH : H ∈ Ioo 0 (N - S))
    (atL : movingScore N S g L = c) (atH : movingScore N S g H = -c) : L * H < g ^ 2 := by
  obtain ⟨below, above⟩ := moving_edges_around hS hSN hg hg1 hc hL hH atL atH
  obtain ⟨rateL, rateL1⟩ := movingRate_mem hS hL
  obtain ⟨rateH, rateH1⟩ := movingRate_mem hS hH
  have size : 0 < N := by linarith [hL.1, hL.2]
  have logL := (div_eq_iff (log_neg rateL rateL1).ne).1 atL
  have logH := (div_eq_iff (log_neg rateH rateH1).ne).1 atH
  rw [log_div hL.1.ne' hg.ne'] at logL
  rw [log_div hH.1.ne' hg.ne'] at logH
  have moved : log ((L + S) / N) < log ((H + S) / N) :=
    Real.log_lt_log rateL ((div_lt_div_iff_of_pos_right size).2 (by linarith))
  have step := mul_lt_mul_of_pos_left moved hc
  rw [← Real.log_lt_log_iff (mul_pos hL.1 hH.1) (pow_pos hg 2), Real.log_mul hL.1.ne' hH.1.ne',
    Real.log_pow]
  push_cast
  linarith

/-- **No fixed overall rate gives the two moving rates.** Let `g < 1`. For every fixed `p > 0` and
every cutoff `d`, the lower and the upper rate of `AssociationDraftScoreBand.lean` around `g` differ
from `L` or from `H`. -/
theorem moving_edges_not_band (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g < 1)
    (hc : 0 < c) {L H : ℝ} (hL : L ∈ Ioo 0 (N - S)) (hH : H ∈ Ioo 0 (N - S))
    (atL : movingScore N S g L = c) (atH : movingScore N S g H = -c) {p : ℝ} (hp : 0 < p)
    (d : ℝ) : ¬ (lowerRate g p d = L ∧ upperRate g p d = H) := by
  rintro ⟨rfl, rfl⟩
  have product := moving_edges_mul_lt hS hSN hg hg1 hc hL hH atL atH
  rw [lowerRate_mul_upperRate g hp d] at product
  exact lt_irrefl _ product

/-- **The lower rate exists for `g < 1`.** For every cutoff `c > 0` some rate between `0` and `g`
has the score `c`. The score grows without bound as the group's own rate falls to zero. -/
theorem exists_moving_lower (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g < 1)
    (hc : 0 < c) : ∃ L ∈ Ioo 0 g, movingScore N S g L = c := by
  have size : 0 < N := by linarith
  have base : 0 < S / N ∧ S / N < 1 := ⟨div_pos hS size, (div_lt_one size).2 (by linarith)⟩
  -- At the rate `g (S/N)^c` the score is already above `c`.
  set low := lowerRate g (S / N) c with hlow
  have lowPos : 0 < low := mul_pos hg (Real.rpow_pos_of_pos base.1 c)
  have lowLt : low < g := lowerRate_lt hg base.1 base.2 hc
  have member : ∀ {t}, 0 < t → t ≤ g → t ∈ Ioo 0 (N - S) := fun h h' => ⟨h, by linarith⟩
  obtain ⟨rate, rate1⟩ := movingRate_mem hS (member lowPos lowLt.le)
  have high : c < movingScore N S g low := by
    rw [movingScore, lt_div_iff_of_neg (log_neg rate rate1), log_div lowPos.ne' hg.ne', hlow,
      lowerRate, log_mul_rpow hg base.1, add_sub_cancel_left, ← lowerRate, ← hlow]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log base.1
      ((div_lt_div_iff_of_pos_right size).2 (by linarith))) hc
  have continuous : ContinuousOn (movingScore N S g) (Icc low g) := fun t ht =>
    (hasDerivAt_movingScore hS hg
      (member (lowPos.trans_le ht.1) ht.2)).continuousAt.continuousWithinAt
  obtain ⟨L, hL, value⟩ := intermediate_value_Icc' lowLt.le continuous
    ⟨(movingScore_center N S hg.ne').trans_le hc.le, high.le⟩
  refine ⟨L, ⟨lowPos.trans_le hL.1, lt_of_le_of_ne hL.2 fun same => ?_⟩, value⟩
  rw [same, movingScore_center N S hg.ne'] at value
  exact hc.ne value

/-- **The upper rate exists as a number for `g < 1`.** For every cutoff `c > 0` some number between
`g` and `N - S` has the score `-c`. It can be larger than `1` (`moving_upper_above_one`). -/
theorem exists_moving_upper (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g < 1)
    (hc : 0 < c) : ∃ H ∈ Ioo g (N - S), movingScore N S g H = -c := by
  have size : 0 < N := by linarith
  have room : g < N - S := by linarith
  -- The score is `-c` where `log (a / g) + c log p` is zero. This sum rises from below zero at `g`
  -- to above zero at `N - S`, where `p = 1`.
  set f := fun a => log (a / g) + c * log ((a + S) / N) with hf
  have continuous : ContinuousOn f (Icc g (N - S)) := fun t ht => by
    have positive : 0 < t := hg.trans_le ht.1
    have first : t / g ≠ 0 := (div_pos positive hg).ne'
    have second : (t + S) / N ≠ 0 := (div_pos (add_pos positive hS) size).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  obtain ⟨rate, rate1⟩ := movingRate_mem hS ⟨hg, room⟩
  have low : f g < 0 := by
    rw [hf]
    simp only [div_self hg.ne', log_one, zero_add]
    exact mul_neg_of_pos_of_neg hc (log_neg rate rate1)
  have high : 0 < f (N - S) := by
    rw [hf]
    simp only [sub_add_cancel, div_self size.ne', log_one, mul_zero, add_zero]
    exact log_pos ((one_lt_div hg).2 room)
  obtain ⟨H, hH, zero⟩ := intermediate_value_Icc room.le continuous ⟨low.le, high.le⟩
  have above : g < H := lt_of_le_of_ne hH.1 fun same => low.ne (same ▸ zero)
  have below : H < N - S := lt_of_le_of_ne hH.2 fun same => high.ne' (same ▸ zero)
  obtain ⟨rateH, rateH1⟩ := movingRate_mem hS ⟨hg.trans above, below⟩
  refine ⟨H, ⟨above, below⟩, ?_⟩
  rw [movingScore, div_eq_iff (log_neg rateH rateH1).ne]
  linarith

/-- **The two rates when the overall rate moves with the group's own rate.** Let `g < 1`. For every
cutoff `c > 0` there are a lower rate `L` and an upper rate `H` on the two sides of the geometric
mean `g` of the others. The absolute score is at least `c` exactly for `a ≤ L` and for `a ≥ H`. The
product of the two rates is strictly below `g²`. -/
theorem moving_two_rates (hS : 0 < S) (hSN : S ≤ N - 1) (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c) :
    ∃ L ∈ Ioo 0 g, ∃ H ∈ Ioo g (N - S), L * H < g ^ 2 ∧
      ∀ a ∈ Ioo 0 (N - S), c ≤ |movingScore N S g a| ↔ a ≤ L ∨ H ≤ a := by
  obtain ⟨L, hL, atL⟩ := exists_moving_lower hS hSN hg hg1 hc
  obtain ⟨H, hH, atH⟩ := exists_moving_upper hS hSN hg hg1 hc
  have memberL : L ∈ Ioo 0 (N - S) := ⟨hL.1, by linarith [hL.2]⟩
  have memberH : H ∈ Ioo 0 (N - S) := ⟨hg.trans hH.1, hH.2⟩
  exact ⟨L, hL, H, hH, moving_edges_mul_lt hS hSN hg hg1 hc memberL memberH atL atH,
    fun a ha => moving_region hS hSN hg hg1.le memberL memberH atL atH ha⟩

end Moving

/-! ### Examples with two groups -/

/-- **Example: a fifth on one side, twice on the other.** There are two groups. The other group has
the yes rate `1/3`. For every rate `a` in `(0, 1]` the absolute score is at least `1` exactly for
`a ≤ 1/15` and for `a ≥ 2/3`. The product of the two rates is `2/45`, and `(1/3)²` is `5/45`. -/
theorem moving_example {a : ℝ} (ha : a ∈ Ioc 0 1) :
    1 ≤ |movingScore 2 (1 / 3) (1 / 3) a| ↔ a ≤ 1 / 15 ∨ 2 / 3 ≤ a := by
  have low : movingScore 2 (1 / 3) (1 / 3) (1 / 15) = 1 := by
    rw [movingScore, show (1 / 15 / (1 / 3) : ℝ) = 1 / 5 by norm_num,
      show ((1 : ℝ) / 15 + 1 / 3) / 2 = 1 / 5 by norm_num]
    exact div_self (log_neg (by norm_num) (by norm_num)).ne
  have high : movingScore 2 (1 / 3) (1 / 3) (2 / 3) = -1 := by
    rw [movingScore, show (2 / 3 + 1 / 3 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv,
      show (2 / 3 / (1 / 3) : ℝ) = 2 by norm_num, div_neg, div_self (log_pos one_lt_two).ne']
  exact moving_region (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ low high ⟨ha.1, by linarith [ha.2]⟩

/-- The rates `1/15` and `2/3` of the example are not the two rates around `1/3` for any fixed
overall rate `p` and any cutoff `d`. -/
theorem moving_example_not_band {p : ℝ} (hp : 0 < p) (d : ℝ) :
    ¬ (lowerRate (1 / 3) p d = 1 / 15 ∧ upperRate (1 / 3) p d = 2 / 3) := fun ⟨low, high⟩ => by
  have product := lowerRate_mul_upperRate (1 / 3) hp d
  rw [low, high] at product
  norm_num at product

/-- **The upper rate can lie above `1`.** There are two groups. The other group has the yes rate
`1/2`. No rate from `1/2` to `1` has an absolute score of `3` or more. -/
theorem moving_upper_above_one {a : ℝ} (ha : a ∈ Icc (1 / 2) 1) :
    |movingScore 2 (1 / 2) (1 / 2) a| < 3 := by
  have falls := movingScore_strictAntiOn (N := 2) (S := 1 / 2) (g := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have member : a ∈ Ioo (0 : ℝ) (2 - 1 / 2) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have upper : movingScore 2 (1 / 2) (1 / 2) a ≤ 0 := by
    rw [← movingScore_center 2 (1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact (falls.le_iff_ge member ⟨by norm_num, by norm_num⟩).2 ha.1
  have lower : movingScore 2 (1 / 2) (1 / 2) 1 ≤ movingScore 2 (1 / 2) (1 / 2) a :=
    (falls.le_iff_ge ⟨by norm_num, by norm_num⟩ member).2 ha.2
  have last : -3 < movingScore 2 (1 / 2) (1 / 2) 1 := by
    have power : log 2 < 3 * log (4 / 3) := by
      have := Real.log_lt_log two_pos (show (2 : ℝ) < (4 / 3) ^ 3 by norm_num)
      rwa [Real.log_pow] at this
    rw [movingScore, show ((1 : ℝ) + 1 / 2) / 2 = (4 / 3)⁻¹ by norm_num, Real.log_inv,
      show (1 / (1 / 2) : ℝ) = 2 by norm_num, div_neg, neg_lt_neg_iff,
      div_lt_iff₀ (log_pos (by norm_num))]
    exact power
  rw [abs_lt]
  exact ⟨last.trans_le lower, by linarith⟩

end LeanInterp.DifferentialTreatment
