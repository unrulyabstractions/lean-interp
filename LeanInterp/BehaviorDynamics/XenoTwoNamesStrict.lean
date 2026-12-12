import LeanInterp.BehaviorDynamics.XenoTwoNames

/-!
# Two names, five or more samples: no xeno strength attains `2^{m-1}`

On two names the expected time to collapse is at most `2^{m-1}`. From the uniform start a refit
map attains it if it sends every refit that is not collapsed back to `(1/2, 1/2)`
(`XenoTwoNames.lean`). The xeno tilt has one parameter, the strength `β`. It sends the refit
`(c/m, 1 - c/m)` to `(1/2, 1/2)` exactly when `c e^{β (m-c)/m} = (m-c) e^{β c/m}`. Write
`x = 2c/m - 1`. For `x ≠ 0` this reads `β = 2 artanh(x) / x`, a strictly increasing function of
`|x|`. So one strength recenters at most one pair of counts besides the even split. From `m = 5`
on there are two such pairs, and no strength recenters every refit
(`exists_count_not_recentered`). We avoid calculus: two neighboring counts give two polynomial
equations in `s = e^{β/m}`, and they contradict each other.

A refit that is neither collapsed nor recentered leaves the next model away from `(1/2, 1/2)`.
From there a round collapses with probability strictly above `2^{1-m}`
(`inv_two_pow_lt_sum_pow`). So from the uniform model the run survives two rounds with
probability strictly below `(1 - 2^{1-m})^2` (`xenoTwo_survival_two_lt`), and the expected time
to collapse stays strictly below `2^{m-1}` (`xenoTwo_expectedTime_lt`), for every strength.

## Numerics and a conjecture

`scripts/xeno_collapse_delay.py` computes the best strength `β*` in `[1, 4]` and the expected
time `E[T]*` exactly on sample counts, in floating point. Its elimination adds only nonnegative
numbers, and it matches 80-digit arithmetic. None of these numbers is proved in Lean.

| `m` | 4 | 5 | 8 | 20 | 40 | 80 | 160 | 320 | 640 | 1000 |
|---|---|---|---|---|---|---|---|---|---|---|
| `β*` | 2.197 | 2.259 | 2.286 | 2.169 | 2.090 | 2.050 | 2.033 | 2.025 | 2.021 | 2.020 |
| ratio | 1 | .9959 | .9627 | .9253 | .9340 | .9245 | .8857 | .8065 | .6667 | .5376 |

Here the ratio is `E[T]* / 2^{m-1}`.

The numerics suggest that the ratio does not stay above a positive constant. For `m ≥ 80` it
falls steadily, by a factor of about `e^{-6 · 10^{-4}}` per extra sample between `m = 320` and
`m = 1000`. The cause is the edge counts. A refit with one stray sample, `(1 - 1/m, 1/m)`, is
tilted to about `(1 - e^β/m, e^β/m)`. That model collapses in the next round with probability
about `e^{-e^β}`, a constant. Such refits are `m` times likelier than a collapse, so they raise
the collapse rate by a factor of about `1 + m e^{-e^β}`. A larger `β` makes them rarer to
collapse but overshoots the central counts, which then collapse faster. A heuristic balances
the two: from the uniform model, take the most likely way to collapse within two rounds, and
compare its exponential rate in `m` with that of `2^{1-m}`. It predicts the rate
`κ ≈ 4.1 · 10^{-4}`, at `β ≈ 2.06`. The measured slope `6 · 10^{-4}` is larger because
`m ≤ 1000` is not yet in the asymptotic regime: there the best `β` is still near `2.02`, and the
prefactors of the two effects still matter. We conjecture that
`sup_β E[T] = 2^{m-1} e^{-κ m + o(m)}` for some `κ > 0`; this is not proved here.

## Main declarations

* `countModel_isProbabilityVector`, `countSample`, `sampledMessage_countSample`.
* `xenoRefit_countModel_balance`: recentering a count implies a polynomial equation in
  `e^{β/m}`.
* `exists_count_not_recentered`: for `m ≥ 5` and every `β`, some refit that is not collapsed is
  not recentered.
* `inv_two_pow_lt_sum_pow`: the strict power-mean inequality on two names.
* `xenoTwo_survival_two_lt`, `xenoTwo_expectedTime_lt`: the bound `2^{m-1}` is not attained.
* `exists_count_not_recentered_five`: sanity check at `m = 5` with the strength
  `recenterStrength = 2 ln 3` that attains the bound at `m = 4`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.Bridges

variable {m : ℕ}

/-! ### Counts -/

/-- The refit of a count `c ≤ m` is a probability vector. -/
theorem countModel_isProbabilityVector (hm : 0 < m) {c : ℕ} (hc : c ≤ m) :
    IsProbabilityVector (countModel m c) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcm : (c : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hc
  refine ⟨fun i => ?_, by simp [countModel, Fin.sum_univ_two]⟩
  fin_cases i
  · simp only [countModel, Fin.zero_eta, Matrix.cons_val_zero]; positivity
  · simp only [countModel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith

/-- The refit of a count strictly between `0` and `m` is not collapsed. -/
theorem countModel_not_isPointMass {c : ℕ} (hc1 : 1 ≤ c) (hcm : c < m) :
    ¬ IsPointMass (countModel m c) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlt : (c : ℝ) / m < 1 := by rw [div_lt_one hmR]; exact_mod_cast hcm
  have hpos : (0 : ℝ) < c / m := div_pos (by exact_mod_cast hc1) hmR
  rintro ⟨i, hi⟩
  fin_cases i
  · simp only [countModel, Fin.zero_eta, Matrix.cons_val_zero] at hi; linarith
  · simp only [countModel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hi
    linarith

/-- **A sample with count `c`**: name `0` in the first `c` draws, name `1` after. -/
def countSample (m c : ℕ) : Fin m → Fin 2 := fun j => if (j : ℕ) < c then 0 else 1

/-- The refit of the sample with count `c` is the model of the count `c`. -/
theorem sampledMessage_countSample (hm : 0 < m) {c : ℕ} (hc : c ≤ m) :
    sampledMessage (countSample m c) = countModel m c := by
  have hfirst : sampledMessage (countSample m c) 0 = c / m := by
    have hiff : ∀ j : Fin m, countSample m c j = 0 ↔ (j : ℕ) < c := fun j => by
      unfold countSample; split_ifs with h <;> simp [h]
    simp only [sampledMessage, hiff, sum_boole, Fin.card_filter_val_lt, min_eq_right hc]
  rw [eq_of_first_share (sampledMessage_isProbabilityVector hm _), hfirst, countModel]

/-! ### No strength recenters every count -/

/-- **Recentering a count implies a polynomial equation in `s = e^{β/m}`.** If the xeno tilt sends
the refit `(c/m, d/m)`, with `c + d = m`, to `(1/2, 1/2)`, then `c s^d = d s^c`. -/
theorem xenoRefit_countModel_balance {c d : ℕ} (hm : 0 < m) (hcd : c + d = m) (β : ℝ)
    (h : xenoRefit twoNames β (countModel m c) = halfModel) :
    (c : ℝ) * exp (β / m) ^ d = d * exp (β / m) ^ c := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℝ) = c + d := by exact_mod_cast hcd.symm
  have e := (xenoRefit_eq_half_iff (countModel_isProbabilityVector hm (by omega)) β).1 h
  simp only [countModel, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  have h1 : 1 - (c : ℝ) / m = d / m := by field_simp; linarith
  have ed : exp (β * (d / m)) = exp (β / m) ^ d := by
    rw [← exp_natCast_mul]; congr 1; ring
  have ec : exp (β * (c / m)) = exp (β / m) ^ c := by
    rw [← exp_natCast_mul]; congr 1; ring
  rw [h1, ed, ec] at e
  field_simp at e
  exact e

/-- Cancel a positive power: from `a s^{k} = b s^{k+j}` get `a = b s^j`. -/
theorem eq_mul_pow_of_mul_pow {a b s : ℝ} (hs : 0 < s) {k j : ℕ}
    (h : a * s ^ k = b * s ^ (k + j)) : a = b * s ^ j := by
  have hk : 0 < s ^ k := pow_pos hs k
  refine mul_right_cancel₀ hk.ne' ?_
  rw [pow_add] at h
  linear_combination h

/-- **No strength recenters every refit from `m = 5` on.** For every strength `β` some count
`1 ≤ c < m` has a refit `(c/m, 1 - c/m)` that the xeno tilt does not send to `(1/2, 1/2)`. Odd
`m = 2b + 3` uses the counts `b + 2` and `b + 3`; even `m = 2b + 4` uses `b + 3` and `b + 4`. -/
theorem exists_count_not_recentered (hm5 : 5 ≤ m) (β : ℝ) :
    ∃ c, 1 ≤ c ∧ c < m ∧ xenoRefit twoNames β (countModel m c) ≠ halfModel := by
  by_contra H
  push Not at H
  set s := exp (β / m)
  have hs : 0 < s := exp_pos _
  obtain ⟨b, hb, hodd | heven⟩ : ∃ b, 1 ≤ b ∧ (m = 2 * b + 3 ∨ m = 2 * b + 4) :=
    ⟨(m - 3) / 2, by omega, by omega⟩
  · have e1 := xenoRefit_countModel_balance (c := b + 2) (d := b + 1) (by omega) (by omega) β
      (H _ (by omega) (by omega))
    have e2 := xenoRefit_countModel_balance (c := b + 3) (d := b) (by omega) (by omega) β
      (H _ (by omega) (by omega))
    push_cast at e1 e2
    have h1 : (b : ℝ) + 2 = (b + 1) * s ^ 1 := eq_mul_pow_of_mul_pow hs e1
    have h2 : (b : ℝ) + 3 = b * s ^ 3 := eq_mul_pow_of_mul_pow hs e2
    rw [pow_one] at h1
    -- Cube `h1` and substitute `s³` from `h2`; the two sides then differ by `-2b - 3`.
    have key : (b : ℝ) * (b + 2) ^ 3 = (b + 1) ^ 3 * (b + 3) := by
      linear_combination (b * ((b + 2) ^ 2 + (b + 2) * ((b + 1) * s) + ((b + 1) * s) ^ 2)) * h1
        - (b + 1) ^ 3 * h2
    have hid : (b : ℝ) * (b + 2) ^ 3 - (b + 1) ^ 3 * (b + 3) = -2 * b - 3 := by ring
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  · have e1 := xenoRefit_countModel_balance (c := b + 3) (d := b + 1) (by omega) (by omega) β
      (H _ (by omega) (by omega))
    have e2 := xenoRefit_countModel_balance (c := b + 4) (d := b) (by omega) (by omega) β
      (H _ (by omega) (by omega))
    push_cast at e1 e2
    have h1 : (b : ℝ) + 3 = (b + 1) * s ^ 2 := eq_mul_pow_of_mul_pow hs e1
    have h2 : (b : ℝ) + 4 = b * s ^ 4 := eq_mul_pow_of_mul_pow hs e2
    -- Square `h1` and substitute `s⁴` from `h2`; the two sides then differ by `-4`.
    have key : (b : ℝ) * (b + 3) ^ 2 = (b + 1) ^ 2 * (b + 4) := by
      linear_combination (b * ((b + 3) + (b + 1) * s ^ 2)) * h1 - (b + 1) ^ 2 * h2
    have hid : (b : ℝ) * (b + 3) ^ 2 - (b + 1) ^ 2 * (b + 4) = -4 := by ring
    linarith

/-! ### The bound is not attained -/

/-- **The strict power-mean inequality on two names**: a model other than `(1/2, 1/2)` has
`q₀^m + q₁^m > 2^{1-m}`, for `m ≥ 2`. -/
theorem inv_two_pow_lt_sum_pow {q : Fin 2 → ℝ} (hq : IsProbabilityVector q)
    (hne : q ≠ halfModel) (hm2 : 2 ≤ m) : 1 / (2 : ℝ) ^ (m - 1) < q 0 ^ m + q 1 ^ m := by
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have hdiff : q 0 ≠ q 1 := fun h => hne (by
    funext i; fin_cases i <;> simp [halfModel] <;> linarith)
  have hconv := (strictConvexOn_pow hm2).2 (Set.mem_Ici.2 (hq.1 0)) (Set.mem_Ici.2 (hq.1 1))
    hdiff (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show 1 / 2 * q 0 + 1 / 2 * q 1 = (1 : ℝ) / 2 by linarith] at hconv
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 : (1 / 2 : ℝ) ^ (l + 1) = 1 / 2 ^ l / 2 := by rw [div_pow, one_pow, pow_succ]; ring
  linarith

/-- **From `m = 5` on, the run survives two rounds with probability strictly below
`(1 - 2^{1-m})^2`**, from the uniform model, at every strength `β`. -/
theorem xenoTwo_survival_two_lt (hm5 : 5 ≤ m) (β : ℝ) :
    refitExpect (xenoRefit twoNames β) m 2 notFixed halfModel <
      (1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1)) ^ 2 := by
  set F := xenoRefit twoNames β
  set r := 1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1) with hr
  have hm0 : 0 < m := by omega
  have hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q) := fun _ hq =>
    tiltRefit_isProbabilityVector _ _ hq
  have hcol : ∀ q, IsProbabilityVector q → (IsPointMass (F q) ↔ IsPointMass q) := fun q hq =>
    tilt_isPointMass_iff hq _ _
  have hone : ∀ q, IsProbabilityVector q → refitExpect F m 1 notFixed q = 1 - ∑ i, q i ^ m :=
    fun q hq => tiltRefit_collapse_one_round hm0 _ _ hq
  have hterm : ∀ z : Fin m → Fin 2,
      refitExpect F m 1 notFixed (F (sampledMessage z)) ≤ r * notFixed (sampledMessage z) :=
    fun z => by
      have hq := sampledMessage_isProbabilityVector hm0 z
      rw [hone _ (hF _ hq)]
      by_cases h : IsPointMass (sampledMessage z)
      · rw [sum_pow_of_isPointMass (hF _ hq) ((hcol _ hq).2 h) hm0, notFixed_of_isPointMass h]
        norm_num
      · rw [notFixed_of_not_isPointMass h, mul_one]
        linarith [inv_pow_le_sum_pow (hF _ hq) hm0, hr]
  obtain ⟨c, hc1, hcm, hne⟩ := exists_count_not_recentered hm5 β
  set z₀ := countSample m c
  have hz₀ : sampledMessage z₀ = countModel m c := sampledMessage_countSample hm0 hcm.le
  have hstrict : refitExpect F m 1 notFixed (F (sampledMessage z₀)) <
      r * notFixed (sampledMessage z₀) := by
    have hq := countModel_isProbabilityVector hm0 hcm.le
    rw [hz₀, hone _ (hF _ hq), notFixed_of_not_isPointMass (countModel_not_isPointMass hc1 hcm),
      mul_one, Fin.sum_univ_two]
    have := inv_two_pow_lt_sum_pow (m := m) (hF _ hq) hne (by omega)
    rw [hr, Nat.cast_ofNat]
    linarith
  have hhalf_val : ∀ i, halfModel i = 1 / 2 := fun i => by fin_cases i <;> rfl
  have hw₀ : 0 < sampleWeight halfModel z₀ :=
    prod_pos fun j _ => by rw [hhalf_val]; norm_num
  have hsurvOne : 1 - ∑ i, halfModel i ^ m = r := by
    rw [← refitStep_notFixed_eq hm0 hcol halfModel_isProbabilityVector,
      refitStep_notFixed_halfModel hm0 hcol]
  rw [refitExpect_succ]
  calc ∑ z : Fin m → Fin 2, sampleWeight halfModel z * refitExpect F m 1 notFixed
        (F (sampledMessage z))
      < ∑ z : Fin m → Fin 2, sampleWeight halfModel z * (r * notFixed (sampledMessage z)) :=
        sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (hterm z)
          (sampleWeight_nonneg halfModel_isProbabilityVector.1 z))
          ⟨z₀, mem_univ _, mul_lt_mul_of_pos_left hstrict hw₀⟩
    _ = r * ∑ z : Fin m → Fin 2, sampleWeight halfModel z * notFixed (sampledMessage z) := by
        rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ = r ^ 2 := by
        rw [sampleWeight_notFixed hm0 halfModel_isProbabilityVector.2, hsurvOne, sq]

/-- **From `m = 5` on, the expected time to collapse is strictly below `2^{m-1}`**, at every
strength: the partial sums of the survival probabilities stay below a constant `C < 2^{m-1}`.
With `r = 1 - 2^{1-m}` and `P₂` the survival probability after two rounds, the constant is
`C = 1 + r + 2^{m-1} P₂`. -/
theorem xenoTwo_expectedTime_lt (hm5 : 5 ≤ m) (β : ℝ) :
    ∃ C < (2 : ℝ) ^ (m - 1), ∀ K, ∑ k ∈ range K,
      refitExpect (xenoRefit twoNames β) m k notFixed halfModel ≤ C := by
  set F := xenoRefit twoNames β
  set r := 1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1) with hr
  set P₂ := refitExpect F m 2 notFixed halfModel
  have hm0 : 0 < m := by omega
  have hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q) := fun _ hq =>
    tiltRefit_isProbabilityVector _ _ hq
  have hcol : ∀ q, IsProbabilityVector q → (IsPointMass (F q) ↔ IsPointMass q) := fun q hq =>
    tilt_isPointMass_iff hq _ _
  have hfix : ∀ q, IsProbabilityVector q → IsPointMass q → IsPointMass (F q) := fun q hq =>
    (hcol q hq).2
  have hN : (0 : ℝ) < 2 ^ (m - 1) := by positivity
  have hrN : r = 1 - 1 / (2 : ℝ) ^ (m - 1) := by simp [r]
  have hr0 : 0 ≤ r := (survivalRate_mem halfModel_isProbabilityVector m).1
  have hr1 : r < 1 := (survivalRate_mem halfModel_isProbabilityVector m).2
  have hP₂ : P₂ < r ^ 2 := xenoTwo_survival_two_lt hm5 β
  have hP₂0 : 0 ≤ P₂ := refitExpect_nonneg hF hm0 2 (fun q _ => (notFixed_mem_Icc q).1)
    halfModel halfModel_isProbabilityVector
  refine ⟨1 + r + P₂ * 2 ^ (m - 1), ?_, fun K => ?_⟩
  · have hsq : r ^ 2 * 2 ^ (m - 1) = 2 ^ (m - 1) - 2 + 1 / 2 ^ (m - 1) := by
      rw [hrN]; field_simp; ring
    have hlt : P₂ * 2 ^ (m - 1) < r ^ 2 * 2 ^ (m - 1) := mul_lt_mul_of_pos_right hP₂ hN
    have hsum : r + 1 / 2 ^ (m - 1) = 1 := by rw [hrN]; ring
    linarith
  · have hnonneg : ∀ k, 0 ≤ refitExpect F m k notFixed halfModel := fun k =>
      refitExpect_nonneg hF hm0 k (fun q _ => (notFixed_mem_Icc q).1) halfModel
        halfModel_isProbabilityVector
    have htail : ∀ j, refitExpect F m (j + 2) notFixed halfModel ≤ r ^ j * P₂ := fun j => by
      have hsplit : refitExpect F m (j + 2) notFixed halfModel =
          refitExpect F m 2 (refitExpect F m j notFixed) halfModel := by
        rw [refitExpect, refitExpect, add_comm, Function.iterate_add_apply]
        rfl
      rw [hsplit]
      calc refitExpect F m 2 (refitExpect F m j notFixed) halfModel
          ≤ refitExpect F m 2 (fun q => r ^ j * notFixed q) halfModel :=
            refitExpect_mono hF hm0 2 (fun q hq => refit_notFixed_le hm0 hF hfix j hq)
              halfModel halfModel_isProbabilityVector
        _ = r ^ j * P₂ := by rw [refitExpect_const_mul]
    have hgeom : ∑ j ∈ range K, r ^ j ≤ 2 ^ (m - 1) := by
      have hc : 0 < 1 - r := by linarith
      have hinv : 1 / (1 - r) = 2 ^ (m - 1) := by rw [hrN]; field_simp; ring
      rw [← hinv, le_div_iff₀ hc]
      have := geom_sum_mul r K
      nlinarith [pow_nonneg hr0 K]
    have h0 : refitExpect F m 0 notFixed halfModel = 1 := notFixed_halfModel
    have h1 : refitExpect F m 1 notFixed halfModel = r :=
      refitStep_notFixed_halfModel hm0 hcol
    calc ∑ k ∈ range K, refitExpect F m k notFixed halfModel
        ≤ ∑ k ∈ range (K + 2), refitExpect F m k notFixed halfModel :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => hnonneg k
      _ = ∑ j ∈ range K, refitExpect F m (j + 2) notFixed halfModel + r + 1 := by
          rw [sum_range_succ', sum_range_succ', h0, h1]
      _ ≤ ∑ j ∈ range K, r ^ j * P₂ + r + 1 := by
          gcongr with j _
          exact htail j
      _ ≤ 1 + r + P₂ * 2 ^ (m - 1) := by
          rw [← sum_mul]
          nlinarith [mul_le_mul_of_nonneg_left hgeom hP₂0]

/-- **Sanity check at `m = 5`.** The hypothesis `m ≥ 5` holds at `m = 5`, where the strength
`2 ln 3` that recenters every refit at `m = 4` (`xenoRefit_sample_cases`) misses some count
`1 ≤ c ≤ 4`. In fact it misses all four: recentering needs `β ≈ 2.027` for `c = 2, 3` and
`β ≈ 2.310` for `c = 1, 4` (`scripts/xeno_collapse_delay.py`, Part B). -/
theorem exists_count_not_recentered_five :
    ∃ c, 1 ≤ c ∧ c < 5 ∧ xenoRefit twoNames recenterStrength (countModel 5 c) ≠ halfModel :=
  exists_count_not_recentered le_rfl recenterStrength

end LeanInterp.BehaviorDynamics
