import LeanInterp.SpectralHomogenization.TwoNameTiltMap

/-!
# The normative two-name tilt: diversity dies at the rate `e^{-|β| t}`

We continue `TwoNameTiltMap.lean`. On two names one round of the paper's deviance tilt moves the
log-odds `l = ln(q₀/q₁)` by `f_β(l) = l - β tanh(l/2)`. Here we take the normative sign `β < 0`.
The tilt then rewards the more common name.

From any unbalanced start the log-odds run off to infinity. Each round adds `|β| tanh(l_t/2)`, and
this increment tends to `|β|` (`tendsto_normativeIncrement`). The Gini-Simpson index of a two-name
model is `GS = 2 e^l / (1 + e^l)^2 = sech²(l/2) / 2` (`giniSimpson_eq_twoNameGiniSimpson`,
`twoNameGiniSimpson_eq_sech`). So it decays like `e^{-|β| t}`, with constants on both sides
(`normativeTilt_giniSimpson_rate`). The model becomes peaky at an exact exponential rate.

The upper bound needs care. The increments approach `|β|` from below, and the shortfall
`|β| (1 - tanh(l_t/2))` is at most `2|β| e^{-l_t}`. The log-odds grow at least linearly, so the
shortfalls form a convergent geometric series. Hence `l_t ≥ l₀ + |β| t - K` for a constant `K`.

## Main declarations

* `twoNameGiniSimpson`, `giniSimpson_eq_twoNameGiniSimpson`, `twoNameGiniSimpson_eq_sech`.
* `tendsto_normativeIncrement`: target S10(d), the increments tend to `|β|`.
* `normativeTilt_logOdds_rate`, `normativeTilt_giniSimpson_rate`: target S10(d), the two-sided
  rate, first in log-odds and then on the iterated tilt of a model.
-/

namespace LeanInterp.SpectralHomogenization

open Finset Real Filter Topology Set LeanInterp LeanInterp.Homogenization
  LeanInterp.BehaviorDynamics LeanInterp.Bridges

/-! ### Diversity in log-odds -/

/-- **The Gini-Simpson index of a two-name model, in log-odds**: `2 e^l / (1 + e^l)^2`. -/
noncomputable def twoNameGiniSimpson (l : ℝ) : ℝ := 2 * exp l / (1 + exp l) ^ 2

/-- **The Gini-Simpson index in log-odds** (target S10(d)): for a model with positive shares,
`GS(q) = 2 e^l / (1 + e^l)^2` with `l = ln(q₀/q₁)`. -/
theorem giniSimpson_eq_twoNameGiniSimpson {q : Fin 2 → ℝ} (hq : IsProbabilityVector q)
    (h0 : 0 < q 0) (h1 : 0 < q 1) :
    giniSimpson q = twoNameGiniSimpson (log (q 0 / q 1)) := by
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  rw [twoNameGiniSimpson, exp_log (div_pos h0 h1), giniSimpson, Fin.sum_univ_two]
  have hq1 : q 1 = 1 - q 0 := by linarith
  rw [hq1] at h1 ⊢
  field_simp
  ring

/-- **The same index as a hyperbolic secant**: `2 e^l / (1 + e^l)^2 = sech²(l/2) / 2`. -/
theorem twoNameGiniSimpson_eq_sech (l : ℝ) :
    twoNameGiniSimpson l = 1 / (2 * cosh (l / 2) ^ 2) := by
  have hhalf : exp (l / 2) ^ 2 = exp l := by rw [← exp_natCast_mul]; ring_nf
  have hneg : exp (-(l / 2)) = (exp (l / 2))⁻¹ := exp_neg _
  have hpos : 0 < exp (l / 2) := exp_pos _
  rw [twoNameGiniSimpson, cosh_eq, hneg, ← hhalf]
  field_simp
  ring

/-- The index is even in the log-odds: swapping the names keeps it. -/
theorem twoNameGiniSimpson_neg (l : ℝ) : twoNameGiniSimpson (-l) = twoNameGiniSimpson l := by
  rw [twoNameGiniSimpson_eq_sech, twoNameGiniSimpson_eq_sech, neg_div, cosh_neg]

/-- **The index is `e^{-l}` up to a factor `2`** for `l ≥ 0`:
`e^{-l}/2 ≤ GS ≤ 2 e^{-l}`. -/
theorem twoNameGiniSimpson_bounds {l : ℝ} (hl : 0 ≤ l) :
    exp (-l) / 2 ≤ twoNameGiniSimpson l ∧ twoNameGiniSimpson l ≤ 2 * exp (-l) := by
  have hE : 1 ≤ exp l := one_le_exp hl
  have hpos : 0 < exp l := exp_pos l
  rw [twoNameGiniSimpson, exp_neg]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith

/-! ### The normative orbit -/

/-- `tanh` is monotone. -/
theorem tanh_le_tanh {x y : ℝ} (h : x ≤ y) : tanh x ≤ tanh y := by
  rw [tanh_eq_exp_two_mul, tanh_eq_exp_two_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have : exp (2 * x) ≤ exp (2 * y) := exp_le_exp.2 (by linarith)
  nlinarith

/-- **The log-odds grow at least linearly**: for `β < 0` and `l₀ > 0`,
`l_t ≥ l₀ + t |β| tanh(l₀/2)`. Each round adds `|β| tanh(l_t/2)`, and `l_t ≥ l₀`. -/
theorem normativeIterate_ge {β l₀ : ℝ} (hβ : β < 0) (hl₀ : 0 < l₀) (t : ℕ) :
    l₀ + t * (-β * tanh (l₀ / 2)) ≤ (twoNameTiltMap β)^[t] l₀ := by
  have hc : 0 ≤ -β * tanh (l₀ / 2) := mul_nonneg (by linarith) (tanh_pos_of_pos (by linarith)).le
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', twoNameTiltMap]
    have hge : l₀ ≤ (twoNameTiltMap β)^[t] l₀ := by
      have : 0 ≤ (t : ℝ) * (-β * tanh (l₀ / 2)) := by positivity
      linarith
    have htanh := tanh_le_tanh (div_le_div_of_nonneg_right hge (by norm_num : (0 : ℝ) ≤ 2))
    push_cast
    nlinarith

/-- **The log-odds grow at most linearly**: `l_t ≤ l₀ + t |β|`, since `tanh < 1`. -/
theorem normativeIterate_le {β l₀ : ℝ} (hβ : β < 0) (t : ℕ) :
    (twoNameTiltMap β)^[t] l₀ ≤ l₀ + t * -β := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', twoNameTiltMap]
    have := tanh_lt_one ((twoNameTiltMap β)^[t] l₀ / 2)
    push_cast
    nlinarith

/-- **The increments tend to `|β|`** (target S10(d)): for `β < 0` and `l₀ > 0`,
`l_{t+1} - l_t → -β`. -/
theorem tendsto_normativeIncrement {β l₀ : ℝ} (hβ : β < 0) (hl₀ : 0 < l₀) :
    Tendsto (fun t => (twoNameTiltMap β)^[t + 1] l₀ - (twoNameTiltMap β)^[t] l₀) atTop
      (𝓝 (-β)) := by
  set c := -β * tanh (l₀ / 2) with hc_def
  have hc : 0 < c := mul_pos (by linarith) (tanh_pos_of_pos (by linarith))
  have hinc : ∀ t, (twoNameTiltMap β)^[t + 1] l₀ - (twoNameTiltMap β)^[t] l₀ =
      -β * tanh ((twoNameTiltMap β)^[t] l₀ / 2) := fun t => by
    rw [Function.iterate_succ_apply', twoNameTiltMap]
    ring
  -- The gap to `-β` is at most `2|β| e^{-l_t} ≤ 2|β| e^{-l₀} e^{-c t}`.
  have hgap : ∀ t : ℕ, |(twoNameTiltMap β)^[t + 1] l₀ - (twoNameTiltMap β)^[t] l₀ - -β| ≤
      2 * -β * exp (-l₀) * exp (-c) ^ t := fun t => by
    rw [hinc]
    set l := (twoNameTiltMap β)^[t] l₀
    have hlow := normativeIterate_ge hβ hl₀ t
    have h1 := one_sub_tanh_le (l / 2)
    have h2 := (tanh_lt_one (l / 2)).le
    have hexp : exp (-(2 * (l / 2))) ≤ exp (-l₀) * exp (-c) ^ t := by
      rw [← exp_natCast_mul, ← exp_add]
      exact exp_le_exp.2 (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  have hr0 : 0 ≤ exp (-c) := (exp_pos _).le
  have hr1 : exp (-c) < 1 := exp_lt_one_iff.2 (by linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 * -β * exp (-l₀))
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun t => norm_nonneg _) hgap hlim

/-- **The log-odds trail `l₀ + |β| t` by a bounded amount**: for `β < 0` and `l₀ > 0` there is a
constant `K` with `l₀ + |β| t - K ≤ l_t ≤ l₀ + |β| t`. -/
theorem normativeTilt_logOdds_rate {β l₀ : ℝ} (hβ : β < 0) (hl₀ : 0 < l₀) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℕ, l₀ + t * -β - K ≤ (twoNameTiltMap β)^[t] l₀ ∧
      (twoNameTiltMap β)^[t] l₀ ≤ l₀ + t * -β := by
  set c := -β * tanh (l₀ / 2) with hc_def
  have hc : 0 < c := mul_pos (by linarith) (tanh_pos_of_pos (by linarith))
  set r := exp (-c) with hr_def
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.2 (by linarith)
  set A := 2 * -β * exp (-l₀) with hA_def
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (exp_pos _).le
  -- The shortfalls add up to at most `A ∑_{s<t} r^s`.
  have hstep : ∀ t : ℕ, l₀ + t * -β - A * ∑ s ∈ range t, r ^ s ≤ (twoNameTiltMap β)^[t] l₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', twoNameTiltMap, sum_range_succ]
      set l := (twoNameTiltMap β)^[t] l₀
      have hlow := normativeIterate_ge hβ hl₀ t
      have h1 := one_sub_tanh_le (l / 2)
      have hexp : exp (-(2 * (l / 2))) ≤ exp (-l₀) * r ^ t := by
        rw [hr_def, ← exp_natCast_mul, ← exp_add]
        exact exp_le_exp.2 (by linarith)
      push_cast
      nlinarith
  have hgeom : ∀ t, ∑ s ∈ range t, r ^ s ≤ (1 - r)⁻¹ := fun t => by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun s _ => pow_nonneg hr0 s
  refine ⟨A * (1 - r)⁻¹, mul_nonneg hA (inv_nonneg.2 (by linarith)), fun t => ⟨?_,
    normativeIterate_le hβ t⟩⟩
  have := mul_le_mul_of_nonneg_left (hgeom t) hA
  linarith [hstep t]

/-- **The normative tilt kills diversity at the rate `e^{-|β| t}`** in log-odds: for `β < 0` and
`l₀ > 0` there are `c, C > 0` with `c e^{β t} ≤ GS(l_t) ≤ C e^{β t}`. -/
theorem twoNameGiniSimpson_normative_rate {β l₀ : ℝ} (hβ : β < 0) (hl₀ : 0 < l₀) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ t : ℕ,
      c * exp (β * t) ≤ twoNameGiniSimpson ((twoNameTiltMap β)^[t] l₀) ∧
      twoNameGiniSimpson ((twoNameTiltMap β)^[t] l₀) ≤ C * exp (β * t) := by
  obtain ⟨K, hK, hrate⟩ := normativeTilt_logOdds_rate hβ hl₀
  refine ⟨exp (-l₀) / 2, 2 * exp (K - l₀), by positivity, by positivity, fun t => ?_⟩
  obtain ⟨hlo, hhi⟩ := hrate t
  have hc0 : 0 ≤ (t : ℝ) * (-β * tanh (l₀ / 2)) :=
    mul_nonneg (Nat.cast_nonneg t) (mul_nonneg (by linarith) (tanh_pos_of_pos (by linarith)).le)
  have hnn : 0 ≤ (twoNameTiltMap β)^[t] l₀ := by linarith [normativeIterate_ge hβ hl₀ t]
  obtain ⟨hb1, hb2⟩ := twoNameGiniSimpson_bounds hnn
  constructor
  · refine le_trans ?_ hb1
    rw [div_mul_eq_mul_div, ← exp_add]
    exact div_le_div_of_nonneg_right (exp_le_exp.2 (by linarith)) (by norm_num)
  · refine hb2.trans ?_
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by norm_num)

/-- **The normative tilt of a model kills its diversity at the rate `e^{-|β| t}`** (target
S10(d)). Let `q` have positive shares with `q₀ > q₁`, and let `β < 0`. Then the Gini-Simpson index
of the `t`-th iterated tilt lies between `c e^{β t}` and `C e^{β t}` for fixed `c, C > 0`. -/
theorem normativeTilt_giniSimpson_rate {q : Fin 2 → ℝ} (hq : IsProbabilityVector q)
    (h1 : 0 < q 1) (h01 : q 1 < q 0) {β : ℝ} (hβ : β < 0) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ t : ℕ,
      c * exp (β * t) ≤ giniSimpson ((xenoRefit twoNames β)^[t] q) ∧
      giniSimpson ((xenoRefit twoNames β)^[t] q) ≤ C * exp (β * t) := by
  have h0 : 0 < q 0 := h1.trans h01
  have hl₀ : 0 < log (q 0 / q 1) := log_pos ((one_lt_div h1).2 h01)
  obtain ⟨c, C, hc, hC, hrate⟩ := twoNameGiniSimpson_normative_rate hβ hl₀
  refine ⟨c, C, hc, hC, fun t => ?_⟩
  obtain ⟨hqt, h0t, h1t, hlt⟩ := xenoRefit_iterate_logOdds hq h0 h1 β t
  rw [giniSimpson_eq_twoNameGiniSimpson hqt h0t h1t, hlt]
  exact hrate t

/-! ### Sanity check -/

/-- **Sanity check for the hypotheses**: the model `(3/4, 1/4)` is a probability vector with
positive shares and `q₀ > q₁`, and `β = -1 < 0`. So `normativeTilt_giniSimpson_rate` applies. -/
theorem twoNameTiltNormative_hypotheses :
    IsProbabilityVector threeQuarterModel ∧ 0 < threeQuarterModel 1 ∧
      threeQuarterModel 1 < threeQuarterModel 0 ∧ (-1 : ℝ) < 0 := by
  refine ⟨twoNameTiltMap_hypotheses.1, twoNameTiltMap_hypotheses.2.2.1, ?_, by norm_num⟩
  norm_num [threeQuarterModel]

end LeanInterp.SpectralHomogenization
