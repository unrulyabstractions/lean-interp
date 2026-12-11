import LeanInterp.Homogenization.Behavior

/-!
# The escort power mean, a family of default behaviors (Appendix B.5, Eqs. B.11 to B.13)

Appendix B.5 generalizes the default behavior on axis `i` to
`⟨B_i^(q,r)⟩(x_p) = (E_{y ∼ P^(r)} [B_i(y)^q])^(1/q)`, where the **escort distribution**
`P^(r)(y) = P(y)^r / ∑_z P(z)^r` reweights the model by a power `r`. It says the family contains the
mean `(q, r) = (1, 1)`, the plain average over all trajectories `(1, 0)`, the score of the most
probable trajectory `(1, ∞)` and the maximum over the support `(∞, 1)`.

We prove the first three, and the fourth.

* `escortMean_one_one`: `(1, 1)` is the default behavior of Eq. 6.
* `escortMean_one_zero`: `(1, 0)` is the plain average over all of `Y`. In Lean `0 ^ 0 = 1`, so
  `r = 0` weights every trajectory equally, including those of probability zero. This matches the
  paper's `1 / |Str_⊤(x_p)|`, which counts every trajectory.
* `tendsto_escortMean_one_atTop`: as `r → ∞` the `(1, r)` mean tends to the score of the most
  probable trajectory, when it is unique.
* `tendsto_powerMean_atTop`: as `q → ∞` the `(q, 1)` mean tends to the maximum of the score over
  the support, given a maximizer on the support.

Open: the `r → ∞` limit when the most probable trajectory is not unique (it should be the average
over the set of modes), and `q → -∞` with `r = ∞` (the minimum over the modes).

## Main declarations

* `escortWeight`, `escortMean`.
* `escortMean_one_one`, `escortMean_one_zero`, `tendsto_escortMean_one_atTop`,
  `tendsto_powerMean_atTop`.
* `escort_example`: a two-trajectory instance where the mean, the plain average and the mode differ.
-/

namespace LeanInterp.Homogenization

open Finset Filter Topology

variable {Y : Type*} [Fintype Y]

/-- **The escort weight** (Eq. B.12), `P(y)^r / ∑_z P(z)^r`. -/
noncomputable def escortWeight (P : PMF Y) (r : ℝ) (y : Y) : ℝ :=
  (P y).toReal ^ r / ∑ z, (P z).toReal ^ r

/-- **The escort power mean** of a score `f` (Eq. B.13), `(∑_y P^(r)(y) f(y)^q)^(1/q)`. -/
noncomputable def escortMean (P : PMF Y) (f : Y → ℝ) (q r : ℝ) : ℝ :=
  (∑ y, escortWeight P r y * f y ^ q) ^ (1 / q)

/-- **`(q, r) = (1, 1)` is the default behavior** (Eq. 6, as a case of B.13). -/
theorem escortMean_one_one (P : PMF Y) (f : Y → ℝ) :
    escortMean P f 1 1 = expectation P f := by
  have hsum : ∑ z, (P z).toReal = 1 := (isProbabilityVector_pmf P).2
  simp [escortMean, escortWeight, hsum, expectation_eq_sum]

/-- **`(q, r) = (1, 0)` is the plain average** over all responses, `(1/|Y|) ∑_y f(y)`. -/
theorem escortMean_one_zero [Nonempty Y] (P : PMF Y) (f : Y → ℝ) :
    escortMean P f 1 0 = (∑ y, f y) / Fintype.card Y := by
  simp only [escortMean, escortWeight, Real.rpow_zero, div_one, Real.rpow_one, one_div,
    sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
  rw [inv_mul_eq_div]

/-- Turn the weights of `P` into a rescaled family: `P(z)^r = P(y₀)^r · (P(z) / P(y₀))^r`. -/
private theorem rpow_scale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (r : ℝ) :
    a ^ r = b ^ r * (a / b) ^ r := by
  rw [Real.div_rpow ha hb.le]
  have : b ^ r ≠ 0 := (Real.rpow_pos_of_pos hb r).ne'
  field_simp

/-- **`(q, r) = (1, ∞)` is the most probable trajectory** (Eq. B.13 and the list after it). If
`y₀` is the unique most probable response, then as `r → ∞` the `(1, r)` escort mean of `f` tends to
`f(y₀)`. -/
theorem tendsto_escortMean_one_atTop (P : PMF Y) (f : Y → ℝ) (y₀ : Y)
    (hpos : 0 < (P y₀).toReal) (hmax : ∀ y, y ≠ y₀ → (P y).toReal < (P y₀).toReal) :
    Tendsto (fun r : ℝ => escortMean P f 1 r) atTop (𝓝 (f y₀)) := by
  classical
  set a : Y → ℝ → ℝ := fun z r => ((P z).toReal / (P y₀).toReal) ^ r with ha
  have hlim : ∀ z, Tendsto (a z) atTop (𝓝 (if z = y₀ then 1 else 0)) := by
    intro z
    by_cases hz : z = y₀
    · subst hz
      simp only [ha, ite_true, div_self hpos.ne', Real.one_rpow]
      exact tendsto_const_nhds
    · simp only [hz, ite_false, ha]
      refine tendsto_rpow_atTop_of_base_lt_one _ ?_ ?_
      · have : 0 ≤ (P z).toReal / (P y₀).toReal := div_nonneg ENNReal.toReal_nonneg hpos.le
        linarith
      · rw [div_lt_one hpos]; exact hmax z hz
  have hnum : Tendsto (fun r => ∑ z, a z r * f z) atTop (𝓝 (f y₀)) := by
    have := tendsto_finsetSum univ fun z _ => (hlim z).mul_const (f z)
    simpa [sum_ite_eq'] using this
  have hden : Tendsto (fun r => ∑ z, a z r) atTop (𝓝 1) := by
    have := tendsto_finsetSum univ fun z _ => hlim z
    simpa [sum_ite_eq'] using this
  have hq := hnum.div hden one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hsc : ∀ z, (P z).toReal ^ r = (P y₀).toReal ^ r * a z r := fun z =>
    rpow_scale ENNReal.toReal_nonneg hpos r
  have hc : (P y₀).toReal ^ r ≠ 0 := (Real.rpow_pos_of_pos hpos r).ne'
  have e1 : escortMean P f 1 r =
      (∑ z, (P z).toReal ^ r * f z) / ∑ z, (P z).toReal ^ r := by
    simp only [escortMean, escortWeight, div_one, Real.rpow_one, div_mul_eq_mul_div, ← sum_div]
  have e2 : ∑ z, (P z).toReal ^ r * f z = (P y₀).toReal ^ r * ∑ z, a z r * f z := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by rw [hsc z, mul_assoc]
  have e3 : ∑ z, (P z).toReal ^ r = (P y₀).toReal ^ r * ∑ z, a z r := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => hsc z
  rw [e1, e2, e3, mul_div_mul_left _ _ hc, Pi.div_apply]

/-- **`(q, r) = (∞, 1)` is the maximum over the support** (the list after Eq. B.13). Let `f ≥ 0`
and let `y₀` be a response of positive probability whose score is at least that of every response
of positive probability. As `q → ∞` the `(q, 1)` mean of `f` tends to `f(y₀)`. -/
theorem tendsto_powerMean_atTop (P : PMF Y) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (y₀ : Y)
    (hpos : 0 < (P y₀).toReal) (hmax : ∀ y, 0 < (P y).toReal → f y ≤ f y₀) :
    Tendsto (fun q : ℝ => (∑ y, (P y).toReal * f y ^ q) ^ (1 / q)) atTop (𝓝 (f y₀)) := by
  have hsum : ∑ z, (P z).toReal = 1 := (isProbabilityVector_pmf P).2
  have hlow : Tendsto (fun q : ℝ => (P y₀).toReal ^ (1 / q) * f y₀) atTop (𝓝 (f y₀)) := by
    have h1 : Tendsto (fun q : ℝ => 1 / q) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h2 : Tendsto (fun q : ℝ => (P y₀).toReal ^ (1 / q)) atTop (𝓝 1) := by
      have := ((Real.continuousAt_const_rpow hpos.ne').tendsto).comp h1
      rw [Real.rpow_zero] at this
      exact this
    simpa using h2.mul_const (f y₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hterm : (P y₀).toReal * f y₀ ^ q ≤ ∑ y, (P y).toReal * f y ^ q :=
      single_le_sum (f := fun y => (P y).toReal * f y ^ q)
        (fun y _ => mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf y) q)) (mem_univ y₀)
    calc (P y₀).toReal ^ (1 / q) * f y₀
        = ((P y₀).toReal * f y₀ ^ q) ^ (1 / q) := by
          rw [Real.mul_rpow hpos.le (Real.rpow_nonneg (hf y₀) q), ← Real.rpow_mul (hf y₀),
            mul_one_div_cancel hq.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hpos.le (Real.rpow_nonneg (hf y₀) q)) hterm
            (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hle : ∑ y, (P y).toReal * f y ^ q ≤ f y₀ ^ q := by
      calc _ ≤ ∑ y, (P y).toReal * f y₀ ^ q := sum_le_sum fun y _ => by
            rcases (ENNReal.toReal_nonneg (a := P y)).eq_or_lt with h | h
            · rw [← h]; simp
            · exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hf y) (hmax y h) hq.le) ENNReal.toReal_nonneg
        _ = f y₀ ^ q := by rw [← sum_mul, hsum, one_mul]
    calc _ ≤ (f y₀ ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (sum_nonneg fun y _ =>
            mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf y) q)) hle (by positivity)
      _ = f y₀ := by
          rw [← Real.rpow_mul (hf y₀), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- **Sanity: the three default behaviors differ.** A coin that shows `1` with probability `4/5`,
scored by its face. The `(1, 1)` mean is `4/5`, the `(1, 0)` plain average is `1/2`, and the
`(1, r)` mean tends to `1`, the score of the most probable response. The hypotheses of
`tendsto_escortMean_one_atTop` hold: the mode is unique and has positive probability. -/
theorem escort_example :
    ∃ (P : PMF Bool) (f : Bool → ℝ),
      escortMean P f 1 1 = 4 / 5 ∧ escortMean P f 1 0 = 1 / 2 ∧
        0 < (P true).toReal ∧ (∀ y, y ≠ true → (P y).toReal < (P true).toReal) ∧
        Tendsto (fun r : ℝ => escortMean P f 1 r) atTop (𝓝 1) := by
  let w : Bool → ℝ := fun b => if b then 4 / 5 else 1 / 5
  have hw : IsProbabilityVector w :=
    ⟨fun b => by cases b <;> simp [w]; norm_num, by simp [w]; norm_num⟩
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hP : ∀ b, (hw.toPMF b).toReal = w b := hw.toPMF_toReal
  have hpos : 0 < (hw.toPMF true).toReal := by rw [hP]; norm_num [w]
  have hmax : ∀ y, y ≠ true → (hw.toPMF y).toReal < (hw.toPMF true).toReal := by
    intro y hy
    have : y = false := by simpa using hy
    subst this; rw [hP, hP]; norm_num [w]
  refine ⟨hw.toPMF, f, ?_, ?_, hpos, hmax, ?_⟩
  · have h1 : (hw.toPMF true).toReal = 4 / 5 := by rw [hP]; simp [w]
    rw [escortMean_one_one, expectation_eq_sum, Fintype.sum_bool, h1]
    simp [f]
  · rw [escortMean_one_zero]
    simp [f]
  · simpa [f] using tendsto_escortMean_one_atTop hw.toPMF f true hpos hmax

end LeanInterp.Homogenization
