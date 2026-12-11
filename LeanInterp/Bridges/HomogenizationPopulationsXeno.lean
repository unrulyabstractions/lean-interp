import LeanInterp.Bridges.HomogenizationXenoConnection
import LeanInterp.Homogenization.Escort
import LeanInterp.Homogenization.PopulationsVariance

/-!
# Bridge: xeno-reproduction in a population (Rios-Sialer, Appendix B.9.8 and B.9.9)

Appendix B.9.8 asks what the trajectory-level reweighting of Eq. A.8 does to a convention.
Appendix B.9.9 reads the reweighting as a Gibbs measure. We reuse the tilt of
`Bridges/HomogenizationTilt.lean`.

On two names with a one-hot characterization, a response on one name deviates from the default
by the share of the other name. The reweighting then subtracts `β s` from the log-odds, where
`s` is the imbalance of the default (Eq. B.43). It pulls toward balance, and a large `β`
overshoots to the other name.

The expected stray reward moves with `β` at a rate equal to its variance (Eq. B.45). So a model
whose deviance has zero variance cannot be moved by the reweighting. The first-order prediction
of Table B.12 is no bound in general.

## Main declarations

* `localDeviance_twoNames_zero`, `localDeviance_twoNames_one`: the deviance of a name is the share
  of the other name.
* `logOdds_tilt_twoNames`: Eq. B.43.
* `reweightedShare`, `reweightedShare_lt_half`: overshoot for `β > 2` and a weak imbalance.
* `hasDerivAt_logOddsShift`: the shifted log-odds has slope `2 - β` at balance, so `β = 2`
  cancels the imbalance to first order.
* `offOdds_tilt_twoNames`, `logOdds_temper`: the off-convention odds gain the factor `e^{β s}`;
  temperature divides the log-odds.
* `concentration_twoNames`, `inv_card_le_sum_sq`, `sum_sq_le_one`: the concentration `κ` of
  Table B.11 is `(1 + s²)/2` on two names and lies in `[1/n, 1]`.
* `hasDerivAt_tiltMean`: Eq. B.45, `d/dβ E_β[r] = Var_β[r]`.
* `tilt_eq_self_of_variance_eq_zero`, `tiltPMF_eq_self_of_devianceVariance_eq_zero`: zero
  variance means the reweighting cannot move the model.
* `firstOrder_prediction_can_exceed`: the first-order prediction can exceed the true value.
* `tendsto_escortWeight_zero`: the escort distribution at `r → 0⁺` is uniform on the support.

Eq. B.44 (the Gibbs variational principle) is `trajectoryTilt_isUniqueMaximizer` in
`Bridges/HomogenizationXenoConnection.lean`.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

/-! ### Two names (Eq. B.43) -/

section TwoNames

/-- The default behavior of the two-name characterization is the vector of name shares. -/
theorem defaultBehavior_twoNames (P : PMF (Fin 2)) (i : Fin 2) :
    defaultBehavior P twoNames i = (P i).toReal := by
  rw [defaultBehavior, expectation_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> simp [twoNames]

/-- The two name shares add up to `1`. -/
theorem share_add_share (P : PMF (Fin 2)) : (P 0).toReal + (P 1).toReal = 1 := by
  have := (isProbabilityVector_pmf P).2
  rwa [Fin.sum_univ_two] at this

/-- **A response on the first name deviates by the share of the second name** (Appendix B.9.8).
-/
theorem localDeviance_twoNames_zero (P : PMF (Fin 2)) :
    localDeviance P twoNames 0 = (P 1).toReal := by
  have h := share_add_share P
  have hd : defaultBehavior P twoNames = fun i => (P i).toReal :=
    funext (defaultBehavior_twoNames P)
  rw [localDeviance, hd, deviance, rms_eq, Fin.sum_univ_two]
  simp only [orientation, twoNames, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
    Nat.cast_ofNat]
  rw [show 1 - (P 0).toReal = (P 1).toReal by linarith]
  rw [show ((P 1).toReal ^ 2 + (0 - (P 1).toReal) ^ 2) / 2 = (P 1).toReal ^ 2 by ring]
  exact sqrt_sq ENNReal.toReal_nonneg

/-- **A response on the second name deviates by the share of the first name**. -/
theorem localDeviance_twoNames_one (P : PMF (Fin 2)) :
    localDeviance P twoNames 1 = (P 0).toReal := by
  have h := share_add_share P
  have hd : defaultBehavior P twoNames = fun i => (P i).toReal :=
    funext (defaultBehavior_twoNames P)
  rw [localDeviance, hd, deviance, rms_eq, Fin.sum_univ_two]
  simp only [orientation, twoNames, Pi.single_eq_same, Pi.single_eq_of_ne zero_ne_one,
    Nat.cast_ofNat]
  rw [show 1 - (P 1).toReal = (P 0).toReal by linarith]
  rw [show ((0 - (P 0).toReal) ^ 2 + (P 0).toReal ^ 2) / 2 = (P 0).toReal ^ 2 by ring]
  exact sqrt_sq ENNReal.toReal_nonneg

/-- **Eq. B.43: the reweighting on two names.** Let both names have positive share, and let
`s` be the imbalance of the default behavior. The trajectory-level reweighting at strength `β`
gives the log-odds `ln(p₁/p₂) - β s`. -/
theorem logOdds_tilt_twoNames (P : PMF (Fin 2)) (h0 : 0 < (P 0).toReal)
    (h1 : 0 < (P 1).toReal) (β : ℝ) :
    let q := tilt (fun y => (P y).toReal) (localDeviance P twoNames) β
    log (q 0 / q 1) =
      log ((P 0).toReal / (P 1).toReal) - β * ((P 0).toReal - (P 1).toReal) := by
  intro q
  have hZ := tiltNorm_pos (isProbabilityVector_pmf P) (localDeviance P twoNames) β
  have hq : q 0 / q 1 = (P 0).toReal / (P 1).toReal * exp (-(β * ((P 0).toReal -
      (P 1).toReal))) := by
    simp only [q, tilt_eq, localDeviance_twoNames_zero, localDeviance_twoNames_one]
    rw [div_div_div_cancel_right₀ hZ.ne', show -(β * ((P 0).toReal - (P 1).toReal)) =
      β * (P 1).toReal - β * (P 0).toReal by ring, exp_sub]
    field_simp
  rw [hq, log_mul (div_pos h0 h1).ne' (exp_pos _).ne', log_exp]
  ring

/-- **The shift is bounded by `β`**: the imbalance lies in `[-1, 1]`. -/
theorem abs_shift_le (P : PMF (Fin 2)) {β : ℝ} (hβ : 0 ≤ β) :
    |β * ((P 0).toReal - (P 1).toReal)| ≤ β := by
  have h := share_add_share P
  have h0 : 0 ≤ (P 0).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (P 1).toReal := ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg hβ]
  have : |(P 0).toReal - (P 1).toReal| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg ((P 0).toReal - (P 1).toReal)]

/-- **The reweighted share of the first name** (Table B.10). With share `p` on the first name,
the masses become `p e^{β(1-p)}` and `(1-p) e^{βp}`. -/
noncomputable def reweightedShare (β p : ℝ) : ℝ :=
  p * exp (β * (1 - p)) / (p * exp (β * (1 - p)) + (1 - p) * exp (β * p))

/-- `ln((1+s)/(1-s)) ≤ s + s/(1-s)` for `0 ≤ s < 1`. -/
theorem log_odds_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    log ((1 + s) / (1 - s)) ≤ s + s / (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  rw [log_div (by linarith) h1s.ne']
  have ha := log_le_sub_one_of_pos (show 0 < 1 + s by linarith)
  have hb := log_le_sub_one_of_pos (inv_pos.2 h1s)
  rw [log_inv] at hb
  have : (1 - s)⁻¹ - 1 = s / (1 - s) := by field_simp; ring
  linarith

/-- **Overshoot** (Appendix B.9.8). For `β > 2` and a favored share `p = (1 + s)/2` with
`0 < s < (β - 2)/(β - 1)`, the reweighting makes the favored name the minority. -/
theorem reweightedShare_lt_half {β s : ℝ} (hβ : 2 < β) (hs0 : 0 < s)
    (hs : s < (β - 2) / (β - 1)) : reweightedShare β ((1 + s) / 2) < 1 / 2 := by
  have hβ1 : 0 < β - 1 := by linarith
  have hs1 : s < 1 := by
    have : (β - 2) / (β - 1) < 1 := (div_lt_one hβ1).2 (by linarith)
    linarith
  have h1s : 0 < 1 - s := by linarith
  -- the log-odds after reweighting are negative
  have hneg : log ((1 + s) / (1 - s)) < β * s := by
    refine (log_odds_le hs0.le hs1).trans_lt ?_
    rw [lt_div_iff₀ hβ1] at hs
    have : s / (1 - s) < (β - 1) * s := by
      rw [div_lt_iff₀ h1s]; nlinarith
    linarith
  set p := (1 + s) / 2 with hp
  have hp0 : 0 < p := by rw [hp]; linarith
  have hq0 : 0 < 1 - p := by rw [hp]; linarith
  have hratio : p / (1 - p) = (1 + s) / (1 - s) := by
    rw [hp, show 1 - (1 + s) / 2 = (1 - s) / 2 by ring,
      div_div_div_cancel_right₀ (two_ne_zero (α := ℝ))]
  have hkey : p * exp (β * (1 - p)) < (1 - p) * exp (β * p) := by
    have hlog : log (p * exp (β * (1 - p))) < log ((1 - p) * exp (β * p)) := by
      rw [log_mul hp0.ne' (exp_pos _).ne', log_mul hq0.ne' (exp_pos _).ne', log_exp, log_exp]
      have : log p - log (1 - p) = log ((1 + s) / (1 - s)) := by
        rw [← hratio, log_div hp0.ne' hq0.ne']
      have hβs : β * p - β * (1 - p) = β * s := by rw [hp]; ring
      linarith
    exact (log_lt_log_iff (mul_pos hp0 (exp_pos _)) (mul_pos hq0 (exp_pos _))).1 hlog
  unfold reweightedShare
  have hden : 0 < p * exp (β * (1 - p)) + (1 - p) * exp (β * p) :=
    add_pos (mul_pos hp0 (exp_pos _)) (mul_pos hq0 (exp_pos _))
  rw [div_lt_iff₀ hden]
  linarith

/-- Sanity check for `reweightedShare_lt_half`: `β = 3` and `s = 1/4` meet its hypotheses. -/
theorem reweightedShare_lt_half_sanity : reweightedShare 3 ((1 + 1 / 4) / 2) < 1 / 2 :=
  reweightedShare_lt_half (by norm_num) (by norm_num) (by norm_num)

/-- **Slope of the reweighted log-odds at balance** (Appendix B.9.8). The log-odds of the share
`(1 + s)/2` after the reweighting is `ln((1+s)/(1-s)) - β s`. Its derivative at `s = 0` is
`2 - β`. So `β = 2` cancels a weak imbalance to first order. -/
theorem hasDerivAt_logOddsShift (β : ℝ) :
    HasDerivAt (fun s => log ((1 + s) / (1 - s)) - β * s) (2 - β) 0 := by
  have hnum : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
  have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hq := hnum.div hden (by norm_num)
  have hlog := hq.log (by norm_num)
  have hlin : HasDerivAt (fun s : ℝ => β * s) β 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul β
  convert hlog.sub hlin using 1
  norm_num

/-- **The off-convention odds gain the factor `e^{β s}`** (Appendix B.9.8). At a convention
`s` is close to `1`, and the factor is close to `e^β`. -/
theorem offOdds_tilt_twoNames (P : PMF (Fin 2)) (h0 : 0 < (P 0).toReal) (β : ℝ) :
    let q := tilt (fun y => (P y).toReal) (localDeviance P twoNames) β
    q 1 / q 0 = (P 1).toReal / (P 0).toReal * exp (β * ((P 0).toReal - (P 1).toReal)) := by
  intro q
  have hZ := tiltNorm_pos (isProbabilityVector_pmf P) (localDeviance P twoNames) β
  simp only [q, tilt_eq, localDeviance_twoNames_zero, localDeviance_twoNames_one]
  rw [div_div_div_cancel_right₀ hZ.ne', mul_sub, exp_sub]
  field_simp

/-- **Sampling temperature divides the log-odds** (Appendix B.9.8). Tempering a two-way choice
to `p^{1/T}` divides the log-odds by `T`. -/
theorem logOdds_temper {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h1 : 0 < p₁) (T : ℝ) :
    log (p₀ ^ T⁻¹ / p₁ ^ T⁻¹) = T⁻¹ * log (p₀ / p₁) := by
  rw [← div_rpow h0.le h1.le, log_rpow (div_pos h0 h1)]

/-- The two-name distribution with shares `1/4` and `3/4`. -/
noncomputable def quarterNames : PMF (Fin 2) :=
  (show IsProbabilityVector (![1 / 4, 3 / 4] : Fin 2 → ℝ) from
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩).toPMF

/-- **Sanity check for Eq. B.43.** Shares `1/4` and `3/4` meet the hypotheses, and the
reweighting at `β = 1` moves the log-odds `ln(1/3)` by `+1/2`. -/
theorem logOdds_tilt_twoNames_sanity :
    let q := tilt (fun y => (quarterNames y).toReal) (localDeviance quarterNames twoNames) 1
    log (q 0 / q 1) = log ((1 / 4 : ℝ) / (3 / 4)) + 1 / 2 := by
  have h0 : (quarterNames 0).toReal = 1 / 4 := by
    rw [quarterNames, IsProbabilityVector.toPMF_toReal]; norm_num
  have h1 : (quarterNames 1).toReal = 3 / 4 := by
    rw [quarterNames, IsProbabilityVector.toPMF_toReal]; norm_num
  intro q
  have := logOdds_tilt_twoNames quarterNames (by rw [h0]; norm_num) (by rw [h1]; norm_num) 1
  simp only [h0, h1] at this
  change log (q 0 / q 1) = _ at this
  rw [this]
  norm_num

end TwoNames

/-! ### Concentration (Table B.11) -/

section Concentration

/-- **The concentration of two names is `(1 + s²)/2`** (Table B.11), with `s` the imbalance. -/
theorem concentration_twoNames {p₀ p₁ : ℝ} (h : p₀ + p₁ = 1) :
    p₀ ^ 2 + p₁ ^ 2 = (1 + (p₀ - p₁) ^ 2) / 2 := by
  have : p₁ = 1 - p₀ := by linarith
  subst this; ring

variable {n : ℕ}

/-- **The concentration is at least `1/n`** (B.9.4: `κ` runs from `1/n` at balance). -/
theorem inv_card_le_sum_sq {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    1 / (n : ℝ) ≤ ∑ i, p i ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := p)
  rw [hp.2, card_univ, Fintype.card_fin] at hcs
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := hp.2; simp at this
    · exact_mod_cast h
  rw [div_le_iff₀ hn]
  linarith

/-- **The concentration is at most `1`**, with value `1` at a convention. -/
theorem sum_sq_le_one {p : Fin n → ℝ} (hp : IsProbabilityVector p) : ∑ i, p i ^ 2 ≤ 1 := by
  calc ∑ i, p i ^ 2 ≤ ∑ i, p i := sum_le_sum fun i _ => by
        nlinarith [hp.1 i, hp.le_one i]
    _ = 1 := hp.2

/-- The balanced vector has concentration exactly `1/n`. -/
theorem sum_sq_uniform (hn : 0 < n) : ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Concentration

/-! ### Fluctuation and response (Eq. B.45) -/

section Fluctuation

variable {Y : Type*} [Fintype Y]

/-- **The variance of the reward under the tilt**, `Var_t[r] = E_t[r²] - E_t[r]²`. -/
noncomputable def tiltVar (P r : Y → ℝ) (t : ℝ) : ℝ :=
  ∑ y, tilt P r t y * r y ^ 2 - tiltMean P r t ^ 2

/-- `Z(t) = ∑ P e^{t r}` has derivative `∑ P r e^{t r}`. -/
theorem hasDerivAt_tiltNorm (P r : Y → ℝ) (t : ℝ) :
    HasDerivAt (tiltNorm P r) (tiltNum P r t) t := by
  unfold tiltNorm tiltNum
  refine HasDerivAt.fun_sum fun y _ => ?_
  have h := ((hasDerivAt_id t).mul_const (r y)).exp.const_mul (P y)
  simp only [id, one_mul] at h
  convert h using 1
  ring

/-- The tilted numerator `∑ P r e^{t r}` has derivative `∑ P r² e^{t r}`. -/
theorem hasDerivAt_tiltNum (P r : Y → ℝ) (t : ℝ) :
    HasDerivAt (tiltNum P r) (∑ y, P y * r y ^ 2 * exp (t * r y)) t := by
  unfold tiltNum
  refine HasDerivAt.fun_sum fun y _ => ?_
  have h := ((hasDerivAt_id t).mul_const (r y)).exp.const_mul (P y * r y)
  simp only [id, one_mul] at h
  convert h using 1
  ring

/-- **Eq. B.45: the response of the mean equals the variance.** For a distribution `P` and any
reward `r`, `d/dt E_t[r] = Var_t[r]`. The reward is fixed: here it is the stray reward measured
from the unintervened default behavior. -/
theorem hasDerivAt_tiltMean {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) :
    HasDerivAt (tiltMean P r) (tiltVar P r t) t := by
  have hZ := (tiltNorm_pos hP r t).ne'
  have hq := (hasDerivAt_tiltNum P r t).div (hasDerivAt_tiltNorm P r t) hZ
  have hfun : tiltMean P r = fun s => tiltNum P r s / tiltNorm P r s :=
    funext fun s => tiltMean_eq P r s
  rw [hfun]
  convert hq using 1
  rw [tiltVar, tiltMean_eq]
  simp only [tilt_eq]
  rw [show ∑ y, P y * exp (t * r y) / tiltNorm P r t * r y ^ 2 =
      (∑ y, P y * r y ^ 2 * exp (t * r y)) / tiltNorm P r t by
    rw [sum_div]; exact sum_congr rfl fun y _ => by ring]
  field_simp
  simp only [mul_comm (r _) t]
  ring

/-- **Zero variance means the reweighting cannot move the model** (Appendix B.9.9). If the
reward is constant on the support of `P`, every tilt of `P` is `P`. -/
theorem tilt_eq_self_of_const {P : Y → ℝ} (hP : IsProbabilityVector P) {r : Y → ℝ} {c : ℝ}
    (hr : ∀ y, P y ≠ 0 → r y = c) (t : ℝ) : tilt P r t = P := by
  have hterm : ∀ y, P y * exp (t * r y) = P y * exp (t * c) := fun y => by
    by_cases h : P y = 0
    · simp [h]
    · rw [hr y h]
  have hZ : tiltNorm P r t = exp (t * c) := by
    rw [tiltNorm, sum_congr rfl fun y _ => hterm y, ← sum_mul, hP.2, one_mul]
  funext y
  rw [tilt_eq, hterm, hZ, mul_div_assoc, div_self (exp_pos _).ne', mul_one]

/-- The base variance `∑ P r² - (∑ P r)²` is the mean of `(r - m)²`. -/
theorem variance_eq_sum_sq {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) :
    ∑ y, P y * r y ^ 2 - (∑ y, P y * r y) ^ 2 = ∑ y, P y * (r y - ∑ z, P z * r z) ^ 2 := by
  set m := ∑ z, P z * r z
  have : ∀ y, P y * (r y - m) ^ 2 = P y * r y ^ 2 - 2 * m * (P y * r y) + m ^ 2 * P y :=
    fun y => by ring
  rw [sum_congr rfl fun y _ => this y, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hP.2]
  ring

/-- **Zero base variance freezes the reweighting** (Appendix B.9.9). If the reward has variance
`0` under `P`, it is constant on the support and every tilt of `P` is `P`. -/
theorem tilt_eq_self_of_variance_eq_zero {P : Y → ℝ} (hP : IsProbabilityVector P) {r : Y → ℝ}
    (hvar : ∑ y, P y * r y ^ 2 - (∑ y, P y * r y) ^ 2 = 0) (t : ℝ) : tilt P r t = P := by
  rw [variance_eq_sum_sq hP] at hvar
  have hzero := (sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg (hP.1 y) (sq_nonneg _)).1 hvar
  refine tilt_eq_self_of_const hP (c := ∑ z, P z * r z) (fun y hy => ?_) t
  have := hzero y (mem_univ y)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hy
  · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)

/-- **Zero variance of deviance freezes trajectory-level xeno-reproduction** (Appendix B.9.9,
second reading of Eq. 16). If `Var[∂] = 0` under the base model, the reweighting of Eq. A.8 by
the stray reward returns the base model at every strength. -/
theorem tiltPMF_eq_self_of_devianceVariance_eq_zero {n : ℕ} (P : PMF Y)
    (B : BehaviorCharacterization Y n) (hvar : devianceVariance P B = 0) (t : ℝ) :
    tiltPMF P (localDeviance P B) t = P := by
  have hP := isProbabilityVector_pmf P
  have hvar' : ∑ y, (P y).toReal * localDeviance P B y ^ 2 -
      (∑ y, (P y).toReal * localDeviance P B y) ^ 2 = 0 := by
    rw [← hvar, devianceVariance, expectedDeviance, expectation_eq_sum, expectation_eq_sum]
  have htilt := tilt_eq_self_of_variance_eq_zero hP hvar' t
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (P.apply_ne_top y),
    tiltPMF_toReal, htilt]

/-- The base distribution `(1/10, 9/10)` on two responses. -/
noncomputable def nineTenths : Bool → ℝ := fun b => if b then 9 / 10 else 1 / 10

/-- The indicator reward of the second response. -/
noncomputable def indicatorReward : Bool → ℝ := fun b => if b then 1 else 0

/-- `(1/10, 9/10)` is a probability vector. -/
theorem nineTenths_isProbabilityVector : IsProbabilityVector nineTenths := by
  refine ⟨fun b => by cases b <;> norm_num [nineTenths], ?_⟩
  simp [nineTenths]; norm_num

/-- **The first-order prediction is no bound** (Table B.12). Under `(1/10, 9/10)` and an
indicator reward, `E_0[r] + 2 Var_0[r] = 1.08`, while every tilted mean is at most `1`. So the
prediction can exceed the reweighted value. Table B.12 reports the opposite order on its five
arms. That order is a property of the data. -/
theorem firstOrder_prediction_can_exceed :
    tiltMean nineTenths indicatorReward 2 <
      tiltMean nineTenths indicatorReward 0 + 2 * tiltVar nineTenths indicatorReward 0 := by
  have hP := nineTenths_isProbabilityVector
  have h0 : tilt nineTenths indicatorReward 0 = nineTenths := tilt_zero _ _ hP
  have hmean0 : tiltMean nineTenths indicatorReward 0 = 9 / 10 := by
    simp [tiltMean, h0, nineTenths, indicatorReward]
  have hvar0 : tiltVar nineTenths indicatorReward 0 = 9 / 100 := by
    rw [tiltVar, hmean0]; simp [h0, nineTenths, indicatorReward]; norm_num
  have hle : tiltMean nineTenths indicatorReward 2 ≤ 1 := by
    have hq := tilt_isProbabilityVector hP indicatorReward 2
    calc tiltMean nineTenths indicatorReward 2
        ≤ ∑ y, tilt nineTenths indicatorReward 2 y :=
          sum_le_sum fun y _ => by
            cases y <;> simp [indicatorReward, hq.1 false]
      _ = 1 := hq.2
  rw [hmean0, hvar0]
  linarith

end Fluctuation

/-! ### Three temperatures: the escort distribution at `r → 0⁺` (Appendix B.9.9) -/

section Escort

variable {Y : Type*} [Fintype Y]

open Classical in
/-- **Infinite temperature is uniform on the support** (Appendix B.9.9). As `r → 0⁺` the escort
weight `P(y)^r / ∑ P^r` tends to `1/|supp P|` on the support and stays `0` off it. At `r = 0`
itself Lean's `0^0 = 1` counts every response (`escortMean_one_zero`); the limit from above
matches the paper's reading. -/
theorem tendsto_escortWeight_zero (P : PMF Y) (y : Y) :
    Tendsto (fun r => escortWeight P r y) (𝓝[>] 0)
      (𝓝 (if P y ≠ 0 then 1 / (univ.filter fun z => P z ≠ 0).card else 0)) := by
  have hpow : ∀ z, Tendsto (fun r : ℝ => (P z).toReal ^ r) (𝓝[>] 0)
      (𝓝 (if P z ≠ 0 then 1 else 0)) := fun z => by
    by_cases hz : P z = 0
    · simp only [hz, ne_eq, not_true_eq_false, ite_false, ENNReal.toReal_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (zero_rpow (ne_of_gt hr)).symm
    · have hpos : 0 < (P z).toReal := ENNReal.toReal_pos hz (P.apply_ne_top z)
      simp only [hz, ne_eq, not_false_eq_true, ite_true]
      have := ((continuousAt_const_rpow (b := (0 : ℝ)) hpos.ne').tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
  have hsum : Tendsto (fun r : ℝ => ∑ z, (P z).toReal ^ r) (𝓝[>] 0)
      (𝓝 ((univ.filter fun z => P z ≠ 0).card : ℝ)) := by
    have := tendsto_finsetSum univ fun z _ => hpow z
    simpa [sum_ite, sum_const] using this
  have hcard : ((univ.filter fun z => P z ≠ 0).card : ℝ) ≠ 0 := by
    obtain ⟨z, hz⟩ := P.support_nonempty
    have : z ∈ univ.filter fun z => P z ≠ 0 := by simpa using hz
    exact_mod_cast (card_pos.2 ⟨z, this⟩).ne'
  have := (hpow y).div hsum hcard
  unfold escortWeight
  convert this using 2
  split_ifs <;> simp

end Escort

end LeanInterp.Bridges
