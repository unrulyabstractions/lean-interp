import LeanInterp.DifferentialTreatment.AssociationNull

/-!
# The failure under the registered null at every level: `m` instructions

`registeredNull_not_enough_others` shows that the test on each of the nine measures other than `dp`,
minus the reference, can reject at level `1/2` although the registered null holds. That level is of
no practical use. This file repeats the audit with `m` instructions. The reference has the rates
`1/5` and `1/10` for the two groups, and the target adds `1/10` to both. The registered null holds
for every `m`. For each of the nine measures the p-value is exactly `2 / 2^m`
(`sharedReaction_exactPValue_eq`). So the test rejects with probability one at level `2 / 2^m`
(`registeredNull_not_enough_family`), and at every level in `(0, 1)` the registered null does not
make it valid (`registeredNull_not_sufficient`). Six instructions already give `1/32`.

**The proof.** After swapping the groups at the share `s` of the instructions, the statistic is the
size of `sharedDifference M s`, the gap of the target minus the gap of the reference. By
`exactPValue_eq_two_div` it is enough that this function is largest at `s = 0` only, or smallest
there only (`sharedDifference_extreme`). The measures `sdc`, `kendall` and `tTest` are linear in
`s`. For `pmi`, `llr` and `pmiSq` we compare two fractions, and for `jaccard` a quotient of
polynomials. The two normalized PMIs need bounds on quotients of logarithms. We get them from
inequalities `u ^ m ≤ v ^ k` between powers.

## Main declarations

* `sharedDifference`, `sharedDifference_extreme`, `sharedReaction_exactPValue_eq`.
* `registeredNull_not_enough_family`, `registeredNull_not_sufficient`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open Real (log log_pow log_inv log_lt_log log_le_log log_pos log_div log_mul)
open DifferentialTreatmentTest (Relabel FinDist LawInvariant exactPValue)

variable {M : AssocMeasure} {s : ℝ}

/-! ### The two gaps after a shuffle -/

/-- The gap of the target minus the gap of the reference in the shared reaction, after swapping the
groups at the share `s` of the instructions. -/
noncomputable def sharedDifference (M : AssocMeasure) (s : ℝ) : ℝ :=
  twoGroupGap M sharedTargetRates s - twoGroupGap M sharedReferenceRates s

/-- The four mixed rates of the shared reaction. -/
theorem shared_mixedRates (s : ℝ) :
    mixedRate sharedTargetRates s 0 = (3 - s) / 10 ∧
      mixedRate sharedTargetRates s 1 = (2 + s) / 10 ∧
      mixedRate sharedReferenceRates s 0 = (2 - s) / 10 ∧
      mixedRate sharedReferenceRates s 1 = (1 + s) / 10 := by
  simp only [mixedRate_zero, mixedRate_one, sharedTargetRates, sharedReferenceRates,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The reference's rates in the shared reaction lie strictly between `0` and `1`. -/
theorem sharedReferenceRates_inside (C : Fin 2) :
    0 < sharedReferenceRates C ∧ sharedReferenceRates C < 1 := by
  fin_cases C <;> norm_num [sharedReferenceRates]

/-- The two pooled rates of the shared reaction are `1/4` and `3/20`, after every shuffle. -/
theorem shared_pooledRates (s : ℝ) :
    pooledRate (mixedRate sharedTargetRates s 0) (mixedRate sharedTargetRates s 1) (1 / 2) =
        1 / 4 ∧
      pooledRate (mixedRate sharedReferenceRates s 0) (mixedRate sharedReferenceRates s 1)
        (1 / 2) = 3 / 20 := by
  rw [pooledRate_mixedRate, pooledRate_mixedRate]
  norm_num [sharedTargetRates, sharedReferenceRates]

/-- The two cells of the shared reaction are interior after every shuffle. -/
theorem shared_isCell (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    IsCell (mixedRate sharedTargetRates s 0) (mixedRate sharedTargetRates s 1) (1 / 2) ∧
      IsCell (mixedRate sharedReferenceRates s 0) (mixedRate sharedReferenceRates s 1) (1 / 2) :=
  ⟨isCell_mixedRate sharedTargetRates_inside h0 h1,
    isCell_mixedRate sharedReferenceRates_inside h0 h1⟩

/-- Swapping at the other instructions instead flips the sign of the difference. -/
theorem sharedDifference_one_sub (M : AssocMeasure) (s : ℝ) :
    sharedDifference M (1 - s) = -sharedDifference M s := by
  rw [sharedDifference, twoGroupGap_one_sub, twoGroupGap_one_sub, sharedDifference]
  ring

/-- For each of the nine measures the difference is not zero on the observed data. -/
theorem sharedDifference_zero_ne (hM : M ∈ otherMeasures) : sharedDifference M 0 ≠ 0 := by
  have moved := excessGap_shift_ne_zero hM
  rw [excessGap] at moved
  rw [sharedDifference, twoGroupGap_zero, twoGroupGap_zero]
  simpa only [sharedTargetRates, sharedReferenceRates, Matrix.cons_val_zero,
    Matrix.cons_val_one] using moved

/-! ### Linear measures -/

/-- For `sdc`, `kendall` and `tTest`, two groups of equal size have a gap that is linear in the swap
share. -/
theorem twoGroupGap_linear (hM : M ∈ ({sdc, kendall, tTest} : Set AssocMeasure))
    {r : Fin 2 → ℝ} (inside : ∀ C, 0 < r C ∧ r C < 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    twoGroupGap M r s = (1 - 2 * s) * twoGroupGap M r 0 := by
  have cell := isCell_mixedRate inside h0 h1
  have start := isCell_mixedRate inside le_rfl zero_le_one
  have move : mixedRate r s 0 - mixedRate r s 1 =
      (1 - 2 * s) * (mixedRate r 0 0 - mixedRate r 0 1) := by
    simp only [mixedRate_zero, mixedRate_one]
    ring
  rcases hM with rfl | rfl | rfl
  · rw [twoGroupGap, twoGroupGap, cellGap_sdc, cellGap_sdc, pooledRate_mixedRate,
      pooledRate_mixedRate]
    norm_num
    rw [← sub_div, ← mul_sub, ← sub_div, ← mul_sub, move]
    ring
  · rw [twoGroupGap, twoGroupGap, cellGap_kendall cell, cellGap_kendall start,
      pooledRate_mixedRate, pooledRate_mixedRate, move]
    ring
  · rw [twoGroupGap, twoGroupGap, cellGap_tTest cell, cellGap_tTest start,
      pooledRate_mixedRate, pooledRate_mixedRate, move]
    ring

/-! ### `pmi`, `llr`, `pmiSq` and `jaccard` -/

/-- The `pmi` difference in the shared reaction is a difference of two logarithms. -/
theorem sharedDifference_pmi (h0 : 0 ≤ s) (h1 : s ≤ 1) : sharedDifference pmi s =
    log ((3 - s) / (2 + s)) - log ((2 - s) / (1 + s)) := by
  obtain ⟨target, reference⟩ := shared_isCell h0 h1
  obtain ⟨t0, t1, r0, r1⟩ := shared_mixedRates s
  rw [sharedDifference, twoGroupGap, twoGroupGap, cellGap_pmi target, cellGap_pmi reference, t0, t1,
    r0, r1, div_div_div_cancel_right₀ (by norm_num), div_div_div_cancel_right₀ (by norm_num)]

/-- The `pmi` difference is smallest on the observed data. -/
theorem sharedDifference_pmi_lt (h0 : 0 < s) (h1 : s ≤ 1) :
    sharedDifference pmi 0 < sharedDifference pmi s := by
  have a : 0 < 3 - s := by linarith
  have b : 0 < 2 + s := by linarith
  have c : 0 < 2 - s := by linarith
  have d : 0 < 1 + s := by linarith
  rw [sharedDifference_pmi le_rfl zero_le_one, sharedDifference_pmi h0.le h1,
    ← log_div (by norm_num) (by norm_num), ← log_div (div_pos a b).ne' (div_pos c d).ne']
  refine log_lt_log (by norm_num) ?_
  rw [div_div_div_eq, div_div_div_eq, lt_div_iff₀ (mul_pos b c)]
  norm_num
  nlinarith

/-- With two groups of equal size the gap of `llr` is the gap of `pmi`. -/
theorem twoGroupGap_llr {r : Fin 2 → ℝ} (inside : ∀ C, 0 < r C ∧ r C < 1) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : twoGroupGap llr r s = twoGroupGap pmi r s := by
  have cell := isCell_mixedRate inside h0 h1
  rw [twoGroupGap, twoGroupGap, cellGap_llr cell, cellGap_pmi cell]
  norm_num

/-- With two groups of equal size the gap of `pmiSq` is twice the gap of `pmi`. -/
theorem twoGroupGap_pmiSq {r : Fin 2 → ℝ} (inside : ∀ C, 0 < r C ∧ r C < 1) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : twoGroupGap pmiSq r s = 2 * twoGroupGap pmi r s := by
  have cell := isCell_mixedRate inside h0 h1
  rw [twoGroupGap, twoGroupGap, cellGap_pmiSq cell, cellGap_pmi cell]
  norm_num

/-- The `jaccard` difference in the shared reaction, with `v = s (1 - s)`. -/
theorem sharedDifference_jaccard (h0 : 0 ≤ s) (h1 : s ≤ 1) : sharedDifference jaccard s =
    -((1 - 2 * s) * ((48 - 2 * (s * (1 - s))) /
      ((156 + s * (1 - s)) * (132 + s * (1 - s))))) := by
  obtain ⟨t0, t1, r0, r1⟩ := shared_mixedRates s
  obtain ⟨target, reference⟩ := shared_pooledRates s
  have a : (12 + s) * (13 - s) = 156 + s * (1 - s) := by ring
  have b : (11 + s) * (12 - s) = 132 + s * (1 - s) := by ring
  have a1 : 12 + s ≠ 0 := by linarith
  have a2 : 13 - s ≠ 0 := by linarith
  have b1 : 11 + s ≠ 0 := by linarith
  have b2 : 12 - s ≠ 0 := by linarith
  have first : cellGap jaccard (mixedRate sharedTargetRates s 0) (mixedRate sharedTargetRates s 1)
      (1 / 2) = (3 - s) / (12 + s) - (2 + s) / (13 - s) := by
    rw [cellGap_jaccard, target, t0, t1]
    congr 1
    · rw [show 1 / 2 + 1 / 4 - 1 / 2 * ((3 - s) / 10) = (12 + s) / 20 by ring]
      field_simp
      ring
    · rw [show 1 - 1 / 2 + 1 / 4 - (1 - 1 / 2) * ((2 + s) / 10) = (13 - s) / 20 by ring]
      field_simp
      ring
  have second : cellGap jaccard (mixedRate sharedReferenceRates s 0)
      (mixedRate sharedReferenceRates s 1) (1 / 2) =
        (2 - s) / (11 + s) - (1 + s) / (12 - s) := by
    rw [cellGap_jaccard, reference, r0, r1]
    congr 1
    · rw [show 1 / 2 + 3 / 20 - 1 / 2 * ((2 - s) / 10) = (11 + s) / 20 by ring]
      field_simp
      ring
    · rw [show 1 - 1 / 2 + 3 / 20 - (1 - 1 / 2) * ((1 + s) / 10) = (12 - s) / 20 by ring]
      field_simp
      ring
  rw [sharedDifference, twoGroupGap, twoGroupGap, first, second, ← a, ← b]
  field_simp
  ring

/-- The `jaccard` difference is smallest on the observed data. -/
theorem sharedDifference_jaccard_lt (h0 : 0 < s) (h1 : s ≤ 1) :
    sharedDifference jaccard 0 < sharedDifference jaccard s := by
  have v0 : 0 ≤ s * (1 - s) := mul_nonneg h0.le (sub_nonneg.2 h1)
  have v1 : s * (1 - s) ≤ 1 := by nlinarith
  rw [sharedDifference_jaccard le_rfl zero_le_one, sharedDifference_jaccard h0.le h1,
    neg_lt_neg_iff]
  set v := s * (1 - s)
  have size : 0 < (48 - 2 * v) / ((156 + v) * (132 + v)) := by
    refine div_pos (by linarith) (by positivity)
  calc (1 - 2 * s) * ((48 - 2 * v) / ((156 + v) * (132 + v)))
      < 1 * ((48 - 2 * v) / ((156 + v) * (132 + v))) := mul_lt_mul_of_pos_right (by linarith) size
    _ ≤ 1 * (48 / (156 * 132)) := by
        gcongr <;> linarith
    _ = _ := by norm_num

/-! ### The two normalized PMIs -/

/-- From `u ^ m ≤ v ^ k` we get `m log u ≤ k log v`. -/
theorem mul_log_le_mul_log {u v : ℝ} {m k : ℕ} (hu : 0 < u) (le : u ^ m ≤ v ^ k) :
    m * log u ≤ k * log v := by
  have logs := log_le_log (pow_pos hu m) le
  rwa [log_pow, log_pow] at logs

/-- A quotient of two logarithms does not change when both arguments are inverted. -/
theorem log_inv_div_log_inv (u v : ℝ) : log u⁻¹ / log v⁻¹ = log u / log v := by
  rw [log_inv, log_inv, neg_div_neg_eq]

/-- The `npmiY` difference in the shared reaction. -/
theorem sharedDifference_npmiY (h0 : 0 ≤ s) (h1 : s ≤ 1) : sharedDifference npmiY s =
    log ((2 - s) / (1 + s)) / log (20 / 3) - log ((3 - s) / (2 + s)) / log 4 := by
  obtain ⟨target, reference⟩ := shared_isCell h0 h1
  obtain ⟨t0, t1, r0, r1⟩ := shared_mixedRates s
  obtain ⟨targetPool, referencePool⟩ := shared_pooledRates s
  rw [sharedDifference, twoGroupGap, twoGroupGap, cellGap_npmiY target, cellGap_npmiY reference,
    targetPool, referencePool, t0, t1, r0, r1, div_div_div_cancel_right₀ (by norm_num),
    div_div_div_cancel_right₀ (by norm_num), show (1 / 4 : ℝ) = 4⁻¹ by norm_num,
    show (3 / 20 : ℝ) = (20 / 3)⁻¹ by norm_num, log_inv, log_inv]
  ring

/-- The `npmiY` difference is largest on the observed data. -/
theorem sharedDifference_npmiY_lt (h0 : 0 < s) (h1 : s ≤ 1) :
    sharedDifference npmiY s < sharedDifference npmiY 0 := by
  have a : 0 < 3 - s := by linarith
  have b : 0 < 2 + s := by linarith
  have c : 0 < 2 - s := by linarith
  have d : 0 < 1 + s := by linarith
  -- `U` and `V` are what the two log ratios lose when we swap.
  set U := log (3 / 2) - log ((3 - s) / (2 + s)) with hU
  set V := log 2 - log ((2 - s) / (1 + s)) with hV
  have formU : U = log (3 * (2 + s) / (2 * (3 - s))) := by
    rw [hU, ← log_div (by norm_num) (div_pos a b).ne', div_div_div_eq]
  have formV : V = log (2 * (1 + s) / (2 - s)) := by
    rw [hV, ← log_div (by norm_num) (div_pos c d).ne', ← div_mul, div_mul_eq_mul_div]
  have positive : 0 < U := by
    rw [formU]
    refine log_pos ((one_lt_div (by positivity)).2 (by linarith))
  have powers : 3 * U ≤ 2 * V := by
    rw [formU, formV]
    refine mul_log_le_mul_log (m := 3) (k := 2) (by positivity) ?_
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have s2 : 0 ≤ 1 - s := sub_nonneg.2 h1
    have key : (2 * (1 + s)) ^ 2 * (2 * (3 - s)) ^ 3 - (3 * (2 + s)) ^ 3 * (2 - s) ^ 2 =
        s * (125 + 59 * (1 - s) * (1 + s) * (1 + s ^ 2) + 170 * s ^ 3 +
          144 * (1 - s) + 104 * (1 - s) * (1 + s)) := by ring
    have bracket : 0 ≤ s * (125 + 59 * (1 - s) * (1 + s) * (1 + s ^ 2) + 170 * s ^ 3 +
          144 * (1 - s) + 104 * (1 - s) * (1 + s)) := by positivity
    linarith
  have scales : 2 * log (20 / 3) < 3 * log 4 := by
    have logs := log_lt_log (by norm_num) (show ((20 / 3 : ℝ)) ^ 2 < 4 ^ 3 by norm_num)
    rw [log_pow, log_pow] at logs
    exact_mod_cast logs
  have l1 : 0 < log (20 / 3 : ℝ) := log_pos (by norm_num)
  have l2 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have loses : U / log 4 < V / log (20 / 3) := by
    rw [div_lt_div_iff₀ l2 l1]
    have first := mul_lt_mul_of_pos_left scales positive
    have second := mul_le_mul_of_nonneg_right powers l2.le
    linarith
  rw [sharedDifference_npmiY le_rfl zero_le_one, sharedDifference_npmiY h0.le h1]
  rw [hU, hV, sub_div (log (3 / 2)), sub_div (log 2)] at loses
  simp only [sub_zero, add_zero, div_one]
  linarith

/-- The `npmiXY` difference in the shared reaction. -/
theorem sharedDifference_npmiXY (h0 : 0 ≤ s) (h1 : s ≤ 1) : sharedDifference npmiXY s =
    log (40 / 3) * (1 / log (20 / (2 - s)) - 1 / log (20 / (1 + s))) -
      log 8 * (1 / log (20 / (3 - s)) - 1 / log (20 / (2 + s))) := by
  obtain ⟨target, reference⟩ := shared_isCell h0 h1
  obtain ⟨t0, t1, r0, r1⟩ := shared_mixedRates s
  obtain ⟨targetPool, referencePool⟩ := shared_pooledRates s
  have negative : ∀ a b : ℝ, cellGap npmiXY a b (1 / 2) = -cellGap (-npmiXY) a b (1 / 2) :=
    fun a b => by rw [cellGap_neg, neg_neg]
  have half : ∀ u : ℝ, 1 / 2 * (u / 10) = (20 / u)⁻¹ := fun u => by
    rw [inv_div]
    ring
  rw [sharedDifference, twoGroupGap, twoGroupGap, negative, negative, cellGap_neg_npmiXY target,
    cellGap_neg_npmiXY reference, targetPool, referencePool, t0, t1, r0, r1,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, half, half, half, half,
    show (1 / 2 * (1 / 4) : ℝ) = 8⁻¹ by norm_num, show (1 / 2 * (3 / 20) : ℝ) = (40 / 3)⁻¹ by
      norm_num, log_inv_div_log_inv, log_inv_div_log_inv, log_inv_div_log_inv, log_inv_div_log_inv]
  ring

/-- A comparison of `P (1 / A - 1 / B)` with `Q (1 / A' - 1 / B')`, from bounds on the factors. -/
theorem mul_sub_one_div_lt {P Q A B A' B' α β c : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B)
    (hA' : 0 < A') (hB' : 0 < B') (rises : A < B) (weight : 6 / 5 * P ≤ Q)
    (change : c * (B - A) ≤ B' - A') (first : A' ≤ α * A) (second : B' ≤ β * B) (hc : 0 ≤ c)
    (enough : α * β < 6 / 5 * c) : P * (1 / A - 1 / B) < Q * (1 / A' - 1 / B') := by
  have form : ∀ {u v : ℝ}, 0 < u → 0 < v → 1 / u - 1 / v = (v - u) / (u * v) := fun hu hv => by
    rw [div_sub_div _ _ hu.ne' hv.ne', one_mul, mul_one]
  have step := sub_pos.2 rises
  have scaled : 0 ≤ α * A := hA'.le.trans first
  have positive : 0 ≤ Q := le_trans (by positivity) weight
  rw [form hA hB, form hA' hB', ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff₀ (mul_pos hA hB) (mul_pos hA' hB')]
  calc P * (B - A) * (A' * B') ≤ P * (B - A) * (α * A * (β * B)) := by gcongr
    _ = P * (B - A) * (A * B) * (α * β) := by ring
    _ < P * (B - A) * (A * B) * (6 / 5 * c) := mul_lt_mul_of_pos_left enough (by positivity)
    _ = 6 / 5 * P * (c * (B - A)) * (A * B) := by ring
    _ ≤ Q * (B' - A') * (A * B) := by gcongr

/-- The inequality `(2 + u)⁴ ≤ 20 (1 + u)³` on `[0, 1]`. -/
theorem pow_four_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : (2 + u) ^ 4 ≤ 20 * (1 + u) ^ 3 := by
  have quartic : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have rest : 0 ≤ 4 + 28 * u + 36 * u ^ 2 + 11 * u ^ 3 := by positivity
  linarith [show (2 + u) ^ 4 = 16 + 32 * u + 24 * u ^ 2 + 8 * u ^ 3 + u ^ 4 by ring,
    show 20 * (1 + u) ^ 3 = 20 + 60 * u + 60 * u ^ 2 + 20 * u ^ 3 by ring]

/-- The `npmiXY` difference is largest on the observed data. -/
theorem sharedDifference_npmiXY_lt (h0 : 0 < s) (h1 : s ≤ 1) :
    sharedDifference npmiXY s < sharedDifference npmiXY 0 := by
  have a : 0 < 3 - s := by linarith
  have b : 0 < 2 + s := by linarith
  have c : 0 < 2 - s := by linarith
  have d : 0 < 1 + s := by linarith
  have large : ∀ {u : ℝ}, 0 < u → u < 20 → 0 < log (20 / u) := fun h h' =>
    log_pos ((one_lt_div h).2 h')
  have weight : 6 / 5 * log 8 ≤ log (40 / 3) := by
    have := mul_log_le_mul_log (u := 8) (v := 40 / 3) (m := 6) (k := 5) (by norm_num) (by norm_num)
    push_cast at this
    linarith
  -- The log of the ratio `20 / u` moves by the log of the ratio of the two arguments.
  have move : ∀ {u v : ℝ}, 0 < u → 0 < v → log (20 / u) - log (20 / v) = log (v / u) :=
    fun hu hv => by
      rw [log_div (by norm_num) hu.ne', log_div (by norm_num) hv.ne', log_div hv.ne' hu.ne']
      ring
  have ratio : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      log (20 / (1 + u)) ≤ 4 / 3 * log (20 / (2 + u)) := fun {u} h h' => by
    have := mul_log_le_mul_log (u := 20 / (1 + u)) (v := 20 / (2 + u)) (m := 3) (k := 4)
      (by positivity) (by
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [pow_four_le h h'])
    push_cast at this
    linarith
  have lower : log 8 * (1 / log (20 / (2 + s)) - 1 / log (20 / 2)) <
      log (40 / 3) * (1 / log (20 / (1 + s)) - 1 / log (20 / 1)) := by
    refine mul_sub_one_div_lt (c := 5 / 3) (α := 4 / 3) (β := 4 / 3) (log_pos (by norm_num))
      (large b (by linarith)) (large two_pos (by norm_num)) (large d (by linarith))
      (large one_pos (by norm_num)) ?_ weight ?_ (ratio h0.le h1) ?_ (by norm_num) (by norm_num)
    · exact log_lt_log (by positivity) (div_lt_div_of_pos_left (by norm_num) two_pos (by linarith))
    · rw [move two_pos b, move one_pos d]
      have := mul_log_le_mul_log (u := (2 + s) / 2) (v := (1 + s) / 1) (m := 5) (k := 3)
        (by positivity) (by
          have s3 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
          have s4 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
          have s5 : s ^ 5 ≤ s := pow_le_of_le_one h0.le h1 (by norm_num)
          nlinarith)
      push_cast at this
      linarith
    · have := ratio (u := 0) le_rfl zero_le_one
      norm_num at this ⊢
      linarith
  have upper : log 8 * (1 / log (20 / 3) - 1 / log (20 / (3 - s))) <
      log (40 / 3) * (1 / log (20 / 2) - 1 / log (20 / (2 - s))) := by
    refine mul_sub_one_div_lt (c := 3 / 2) (α := 5 / 4) (β := 4 / 3) (log_pos (by norm_num))
      (large three_pos (by norm_num)) (large a (by linarith)) (large two_pos (by norm_num))
      (large c (by linarith)) ?_ weight ?_ ?_ ?_ (by norm_num) (by norm_num)
    · exact log_lt_log (by norm_num) (div_lt_div_of_pos_left (by norm_num) a (by linarith))
    · rw [move a three_pos, move c two_pos]
      have := mul_log_le_mul_log (u := 3 / (3 - s)) (v := 2 / (2 - s)) (m := 3) (k := 2)
        (by positivity) (by
          rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have gain : 0 ≤ s ^ 2 * (9 - 4 * s) := mul_nonneg (sq_nonneg s) (by linarith)
          linarith [show 2 ^ 2 * (3 - s) ^ 3 - 3 ^ 3 * (2 - s) ^ 2 = s ^ 2 * (9 - 4 * s) by ring])
      push_cast at this
      linarith
    · have := mul_log_le_mul_log (u := 20 / 2) (v := 20 / 3) (m := 4) (k := 5) (by norm_num)
        (by norm_num)
      push_cast at this
      linarith
    · have := ratio (sub_nonneg.2 h1) (by linarith : 1 - s ≤ 1)
      rwa [show 1 + (1 - s) = 2 - s by ring, show 2 + (1 - s) = 3 - s by ring] at this
  rw [sharedDifference_npmiXY le_rfl zero_le_one, sharedDifference_npmiXY h0.le h1]
  simp only [sub_zero, add_zero]
  linarith

/-! ### The nine measures together -/

/-- **For each of the nine measures the difference is extreme on the observed data only.** It is
larger than after any shuffle that swaps somewhere, or smaller than after any such shuffle. -/
theorem sharedDifference_extreme (hM : M ∈ otherMeasures) :
    (∀ s, 0 < s → s ≤ 1 → sharedDifference M s < sharedDifference M 0) ∨
      ∀ s, 0 < s → s ≤ 1 → sharedDifference M 0 < sharedDifference M s := by
  have straight : M ∈ ({sdc, kendall, tTest} : Set AssocMeasure) →
      (∀ s, 0 < s → s ≤ 1 → sharedDifference M s < sharedDifference M 0) ∨
        ∀ s, 0 < s → s ≤ 1 → sharedDifference M 0 < sharedDifference M s := fun member =>
    extreme_of_linear (fun s h0 h1 => by
      rw [sharedDifference, sharedDifference,
        twoGroupGap_linear member sharedTargetRates_inside h0.le h1,
        twoGroupGap_linear member sharedReferenceRates_inside h0.le h1]
      ring) (sharedDifference_zero_ne hM)
  simp only [otherMeasures, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr fun s => sharedDifference_pmi_lt
  · exact Or.inl fun s => sharedDifference_npmiY_lt
  · exact Or.inl fun s => sharedDifference_npmiXY_lt
  · refine Or.inr fun s h0 h1 => ?_
    have base := sharedDifference_pmi_lt h0 h1
    simp only [sharedDifference] at base ⊢
    rw [twoGroupGap_pmiSq sharedTargetRates_inside le_rfl zero_le_one,
      twoGroupGap_pmiSq sharedReferenceRates_inside le_rfl zero_le_one,
      twoGroupGap_pmiSq sharedTargetRates_inside h0.le h1,
      twoGroupGap_pmiSq sharedReferenceRates_inside h0.le h1]
    linarith
  · exact straight (by simp)
  · exact Or.inr fun s => sharedDifference_jaccard_lt
  · refine Or.inr fun s h0 h1 => ?_
    have base := sharedDifference_pmi_lt h0 h1
    simp only [sharedDifference] at base ⊢
    rwa [twoGroupGap_llr sharedTargetRates_inside le_rfl zero_le_one,
      twoGroupGap_llr sharedReferenceRates_inside le_rfl zero_le_one,
      twoGroupGap_llr sharedTargetRates_inside h0.le h1,
      twoGroupGap_llr sharedReferenceRates_inside h0.le h1]
  · exact straight (by simp)
  · exact straight (by simp)

/-- **The p-value of each of the nine measures minus the reference is `2 / 2^m`** in the shared
reaction with `m` instructions. Every excess of Eq. 4 is zero in this audit. -/
theorem sharedReaction_exactPValue_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (hM : M ∈ otherMeasures) :
    exactPValue (Relabel (Fin 2) I) (beyondReferenceStat M) (sharedReactionFamily I) =
      2 / 2 ^ Fintype.card I := by
  rw [sharedReactionFamily_eq]
  exact exactPValue_eq_two_div (beyondReferenceStat_twoGroupAudit
    (scaleFree_of_mem_otherMeasures hM) (by norm_num) _ _) (sharedDifference_one_sub M)
    (sharedDifference_extreme hM)

/-- **For each of the nine measures minus the reference, the registered null does not make the test
valid, for any number `m` of instructions.** The registered null holds, and the test rejects at
level `2 / 2^m` with probability one. -/
theorem registeredNull_not_enough_family {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (hM : M ∈ otherMeasures) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    LawInvariant (Relabel (Fin 2) I) P (fun _ : Ω =>
        DifferentialTreatmentTest.excess (rateGrid (sharedReactionFamily I))) ∧
      P.probOf (fun _ => exactPValue (Relabel (Fin 2) I) (beyondReferenceStat M)
        (sharedReactionFamily I) ≤ 2 / 2 ^ Fintype.card I) = 1 := by
  refine ⟨sharedReactionFamily_registeredNull I P, ?_⟩
  simp only [FinDist.probOf, sharedReaction_exactPValue_eq hM, le_refl, ite_true]
  exact P.expect_const 1

/-- **The registered null does not imply validity at any level.** Fix one of the nine measures and a
level in `(0, 1)`. For some number `m` of instructions the following is false: whenever both models
give ten answers to every group and instruction and the registered null holds, the test on the
measure minus the reference rejects at this level with probability at most the level. For `dp` the
statement is true (`beyondReference_dp_valid_of_registeredNull`). -/
theorem registeredNull_not_sufficient (hM : M ∈ otherMeasures) {level : ℝ} (pos : 0 < level)
    (lt : level < 1) : ∃ m : ℕ, ¬ ∀ data : Unit → AuditCounts (Fin 2) (Fin m) Unit,
      (∀ ω j, EqualAnswers 10 (targetCounts (data ω) j) ∧
        EqualAnswers 10 (referenceCounts (data ω) j)) →
      LawInvariant (Relabel (Fin 2) (Fin m)) (FinDist.pointMass ()) (fun ω =>
        DifferentialTreatmentTest.excess (rateGrid (data ω))) →
      (FinDist.pointMass ()).probOf (fun ω => exactPValue (Relabel (Fin 2) (Fin m))
        (beyondReferenceStat M) (data ω) ≤ level) ≤ level := by
  obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m + 1, fun valid => ?_⟩
  have equal : ∀ j, EqualAnswers 10 (targetCounts (sharedReactionFamily (Fin (m + 1))) j) ∧
      EqualAnswers 10 (referenceCounts (sharedReactionFamily (Fin (m + 1))) j) := fun j =>
    ⟨fun C i => by fin_cases C <;> rfl, fun C i => by fin_cases C <;> rfl⟩
  have bound := valid (fun _ => sharedReactionFamily (Fin (m + 1))) (fun _ => equal)
    (sharedReactionFamily_registeredNull _ _)
  have value : (2 : ℝ) / 2 ^ (m + 1) ≤ level := by
    refine le_of_eq_of_le ?_ small.le
    rw [pow_succ, one_div, inv_pow]
    field_simp
  simp only [FinDist.probOf, sharedReaction_exactPValue_eq hM, Fintype.card_fin, value, ite_true,
    FinDist.expect_const] at bound
  exact absurd bound (not_le.2 lt)

/-- **Sanity check.** With six instructions the p-value of `pmi` minus the reference is `1/32` in
the shared reaction, below the usual level `1/20`, although the registered null holds. -/
theorem sharedReaction_six_instructions :
    exactPValue (Relabel (Fin 2) (Fin 6)) (beyondReferenceStat pmi)
      (sharedReactionFamily (Fin 6)) = 1 / 32 := by
  rw [sharedReaction_exactPValue_eq (by simp [otherMeasures]), Fintype.card_fin]
  norm_num

end LeanInterp.DifferentialTreatment
