import LeanInterp.Bridges.HomogenizationXenoConnection

/-!
# Bridge: when xeno-reproduction overshoots on a binary axis (Rios-Sialer, Appendix A)

Appendix A reweights a base model `P₀` by `exp(β r)` (Eq. A.8), where the stray reward `r`
(Eq. A.7) is the deviance of a response from the base default behavior. The mean stray reward
rises with `β` (`strayReward_mean_mono`). The expected deviance from the moving default, the
`E[∂]` column of Table A.1, can fall (`reoriented_deviance_not_mono`). We call a fall of a
deviance statistic measured from the moving default an **overshoot**. This file says exactly
when the expected deviance overshoots on one binary axis.

## Notation

These names are shared by the three `HomogenizationOvershoot*` files.

* `P` is the base model `P₀` and `B` the behavior characterization.
* The stray reward `r` is `localDeviance P B`: the deviance of a response from the default of `P`.
* The reweighted model `P_β` is `tiltPMF P (localDeviance P B) β`. The paper calls `β` a
  temperature. It multiplies the reward, so we call it a strength.
* The deviance from the moving default, `∂_β`, is `localDeviance (tiltPMF P r β) B`. Its mean is
  `expectedDeviance (tiltPMF P r β) B` and its mean square is
  `meanSqDeviance (tiltPMF P r β) B`.
* The disruption `ρ_s(P_β)` is `disruptionScore P (tiltPMF P r β) B`: the distance between the
  reweighted default and the base default (Eq. A.2).

## The binary axis

Take one axis whose score is `0` or `1`. Its base share `μ₀ = defaultBehavior P B 0` is the base
probability of the score `1`. Let `μ₀ ∈ (0, 1/2)`. A
response scoring `1` has stray reward `1 − μ₀`. A response scoring `0` has stray reward `μ₀`. So
the reweighting multiplies the odds of a `1` by `e^{β (1 − 2 μ₀)}`, and the reweighted share is

  `s_β = μ₀ e^{β (1 − 2μ₀)} / (μ₀ e^{β (1 − 2μ₀)} + 1 − μ₀)`.

The share rises from `μ₀` to `1`. It crosses `1/2` at the **overshoot threshold**
`β* = log((1 − μ₀)/μ₀) / (1 − 2μ₀)` and reaches the mirror share `1 − μ₀` at `2β*`. The expected
deviance `E_β[∂] = 2 s_β (1 − s_β)` (the Gini-Simpson index) therefore rises up to `β*`, falls
after it, returns to its base value at `2β*`, stays below it after `2β*`, and tends to `0`.

## Main declarations

* `binaryShare`, `overshootThreshold`, `binaryDeviance`: the closed forms as real functions.
* `defaultBehavior_tilt_binary`, `expectedDeviance_tilt_binary`, `meanStray_tilt_binary`: the
  reweighted model has share `s_β`, expected deviance `2 s_β (1 − s_β)` and mean stray reward
  `μ₀ + (1 − 2μ₀) s_β`.
* `binary_overshoot`: the threshold theorem on the reweighted model.
* `tenth_overshoot_table`: the instance `μ₀ = 1/10`, with `β* = (5/2) log 3` and `2β* = 5 log 3`.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

/-! ### The closed forms as real functions -/

section Share

/-- **The reweighted share of a binary axis.** A base share `μ` of the score `1`, reweighted by
`exp(β r)` with the stray reward `r`, becomes `μ e^{β (1 − 2μ)} / (μ e^{β (1 − 2μ)} + 1 − μ)`. -/
noncomputable def binaryShare (μ β : ℝ) : ℝ :=
  μ * exp (β * (1 - 2 * μ)) / (μ * exp (β * (1 - 2 * μ)) + (1 - μ))

/-- **The overshoot threshold** `β* = log((1 − μ)/μ) / (1 − 2μ)`: the strength at which the
reweighted share of a binary axis reaches `1/2`. -/
noncomputable def overshootThreshold (μ : ℝ) : ℝ := log ((1 - μ) / μ) / (1 - 2 * μ)

/-- **The expected deviance after reweighting**, `2 s_β (1 − s_β)` with `s_β = binaryShare μ β`.
It is the Gini-Simpson index of the reweighted share. -/
noncomputable def binaryDeviance (μ β : ℝ) : ℝ := 2 * binaryShare μ β * (1 - binaryShare μ β)

/-- Without reweighting the share is the base share. -/
theorem binaryShare_zero (μ : ℝ) : binaryShare μ 0 = μ := by
  simp [binaryShare]

variable {μ : ℝ}

/-- The denominator of the share is positive for a share in `(0, 1)`. -/
theorem binaryShare_den_pos (hμ0 : 0 < μ) (hμ1 : μ < 1) (β : ℝ) :
    0 < μ * exp (β * (1 - 2 * μ)) + (1 - μ) := by
  have := exp_pos (β * (1 - 2 * μ))
  have : 0 < 1 - μ := by linarith
  positivity

/-- **The share rises strictly with `β`** when `μ ∈ (0, 1/2)`: the odds factor `e^{β (1 − 2μ)}`
grows. -/
theorem binaryShare_strictMono (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) : StrictMono (binaryShare μ) := by
  intro a b hab
  have hc : 0 < 1 - 2 * μ := by linarith
  have hE : exp (a * (1 - 2 * μ)) < exp (b * (1 - 2 * μ)) :=
    exp_lt_exp.2 (mul_lt_mul_of_pos_right hab hc)
  have hk : 0 < μ * (1 - μ) := mul_pos hμ0 (by linarith)
  unfold binaryShare
  rw [div_lt_div_iff₀ (binaryShare_den_pos hμ0 (by linarith) a)
    (binaryShare_den_pos hμ0 (by linarith) b)]
  nlinarith [mul_lt_mul_of_pos_left hE hk]

/-- At the threshold the odds factor `e^{β* (1 − 2μ)}` is `(1 − μ)/μ`, the inverse of the base
odds. -/
theorem exp_overshootThreshold (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    exp (overshootThreshold μ * (1 - 2 * μ)) = (1 - μ) / μ := by
  have hc : 1 - 2 * μ ≠ 0 := by linarith
  rw [overshootThreshold, div_mul_cancel₀ _ hc, exp_log (div_pos (by linarith) hμ0)]

/-- The threshold is positive: the base odds favor the score `0`. -/
theorem overshootThreshold_pos (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) : 0 < overshootThreshold μ := by
  have h1 : 1 < (1 - μ) / μ := by rw [one_lt_div hμ0]; linarith
  exact div_pos (log_pos h1) (by linarith)

/-- **At the threshold the share is `1/2`.** -/
theorem binaryShare_threshold (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    binaryShare μ (overshootThreshold μ) = 1 / 2 := by
  have h1 : 0 < 1 - μ := by linarith
  rw [binaryShare, exp_overshootThreshold hμ0 hμ1]
  field_simp
  ring

/-- **At twice the threshold the share is the mirror share `1 − μ`.** -/
theorem binaryShare_two_threshold (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    binaryShare μ (2 * overshootThreshold μ) = 1 - μ := by
  have h1 : 0 < 1 - μ := by linarith
  have hsplit : 2 * overshootThreshold μ * (1 - 2 * μ) =
      overshootThreshold μ * (1 - 2 * μ) + overshootThreshold μ * (1 - 2 * μ) := by ring
  rw [binaryShare, hsplit, exp_add, exp_overshootThreshold hμ0 hμ1]
  field_simp
  ring

/-- **The share is below `1/2` exactly before the threshold.** -/
theorem binaryShare_lt_half_iff (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) (β : ℝ) :
    binaryShare μ β < 1 / 2 ↔ β < overshootThreshold μ := by
  rw [← binaryShare_threshold hμ0 hμ1]
  exact (binaryShare_strictMono hμ0 hμ1).lt_iff_lt

/-- **The share is above `1/2` exactly after the threshold**: the reweighting has overshot. -/
theorem half_lt_binaryShare_iff (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) (β : ℝ) :
    1 / 2 < binaryShare μ β ↔ overshootThreshold μ < β := by
  rw [← binaryShare_threshold hμ0 hμ1]
  exact (binaryShare_strictMono hμ0 hμ1).lt_iff_lt

/-- **The share tends to `1`** as `β → ∞`. -/
theorem tendsto_binaryShare_atTop (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    Tendsto (binaryShare μ) atTop (𝓝 1) := by
  have hc : 0 < 1 - 2 * μ := by linarith
  have hE : Tendsto (fun β : ℝ => μ * exp (β * (1 - 2 * μ)) + (1 - μ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hc)).const_mul_atTop hμ0)
  have hfrac := (tendsto_const_nhds (x := 1 - μ)).div_atTop hE
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hfrac
  rw [sub_zero] at hlim
  refine hlim.congr fun β => ?_
  have hd := binaryShare_den_pos hμ0 (by linarith) β
  rw [binaryShare, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
  ring

/-- The Gini-Simpson index `2 s (1 − s)` rises strictly: `a < b ≤ 1/2` gives a smaller value
at `a`. -/
theorem gini_lt_of_lt_of_le_half {a b : ℝ} (hab : a < b) (hb : b ≤ 1 / 2) :
    2 * a * (1 - a) < 2 * b * (1 - b) := by
  nlinarith

/-- The Gini-Simpson index `2 s (1 − s)` falls strictly: `1/2 ≤ a < b` gives a smaller value
at `b`. -/
theorem gini_lt_of_half_le_of_lt {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) :
    2 * b * (1 - b) < 2 * a * (1 - a) := by
  nlinarith

/-- **The expected deviance rises strictly up to the threshold.** -/
theorem binaryDeviance_strictMonoOn (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    StrictMonoOn (binaryDeviance μ) (Set.Iic (overshootThreshold μ)) := by
  intro a _ b hb hab
  have hs := binaryShare_strictMono hμ0 hμ1 hab
  have hb' : binaryShare μ b ≤ 1 / 2 := by
    rw [← binaryShare_threshold hμ0 hμ1]
    exact (binaryShare_strictMono hμ0 hμ1).monotone hb
  exact gini_lt_of_lt_of_le_half hs hb'

/-- **The expected deviance falls strictly after the threshold.** -/
theorem binaryDeviance_strictAntiOn (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    StrictAntiOn (binaryDeviance μ) (Set.Ici (overshootThreshold μ)) := by
  intro a ha b _ hab
  have hs := binaryShare_strictMono hμ0 hμ1 hab
  have ha' : 1 / 2 ≤ binaryShare μ a := by
    rw [← binaryShare_threshold hμ0 hμ1]
    exact (binaryShare_strictMono hμ0 hμ1).monotone ha
  exact gini_lt_of_half_le_of_lt ha' hs

/-- **At twice the threshold the expected deviance is back at its base value**: the share is the
mirror share `1 − μ`, and the Gini-Simpson index is symmetric. -/
theorem binaryDeviance_two_threshold (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    binaryDeviance μ (2 * overshootThreshold μ) = binaryDeviance μ 0 := by
  rw [binaryDeviance, binaryDeviance, binaryShare_two_threshold hμ0 hμ1, binaryShare_zero]
  ring

/-- **Past twice the threshold the expected deviance is below its base value.** -/
theorem binaryDeviance_lt_base_of_gt (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) {β : ℝ}
    (hβ : 2 * overshootThreshold μ < β) : binaryDeviance μ β < binaryDeviance μ 0 := by
  have hpos := overshootThreshold_pos hμ0 hμ1
  rw [← binaryDeviance_two_threshold hμ0 hμ1]
  refine binaryDeviance_strictAntiOn hμ0 hμ1 (Set.mem_Ici.2 ?_) (Set.mem_Ici.2 ?_) hβ <;> linarith

/-- **The expected deviance tends to `0`** as `β → ∞`. -/
theorem tendsto_binaryDeviance_atTop (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    Tendsto (binaryDeviance μ) atTop (𝓝 0) := by
  have hs := tendsto_binaryShare_atTop hμ0 hμ1
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hs).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hs)
  rw [show (2 : ℝ) * 1 * (1 - 1) = 0 by norm_num] at h
  exact h

end Share

/-! ### The reweighted model on a binary axis -/

section Model

/-- On a binary axis the tilt factor is affine in the score:
`e^{β r(y)} = e^{β μ} (1 + (e^{β (1 − 2μ)} − 1) z)`, with `z` the score of `y` and
`μ = defaultBehavior P B 0`. -/
theorem exp_stray_binary {Y : Type*} [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (β : ℝ) (y : Y) :
    exp (β * localDeviance P B y) = exp (β * defaultBehavior P B 0) *
      (1 + (exp (β * (1 - 2 * defaultBehavior P B 0)) - 1) * B.score y 0) := by
  rw [localDeviance_binary P B hB y]
  rcases hB y with h | h <;> rw [h]
  · simp
  · simp only [mul_one]
    rw [add_sub_cancel, ← exp_add]
    congr 1
    ring

variable {Y : Type*} [Fintype Y]

/-- **The reweighted share of a binary axis** (Eqs. A.7 and A.8). The default behavior of the
reweighted model is `binaryShare μ₀ β`, where `μ₀` is the base default. -/
theorem defaultBehavior_tilt_binary (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (β : ℝ) :
    defaultBehavior (tiltPMF P (localDeviance P B) β) B 0 =
      binaryShare (defaultBehavior P B 0) β := by
  have hdef : defaultBehavior (tiltPMF P (localDeviance P B) β) B 0 =
      ∑ y, tilt (fun y => (P y).toReal) (localDeviance P B) β y * B.score y 0 :=
    expectation_tiltPMF _ _ _ _
  rw [hdef]
  set μ := defaultBehavior P B 0 with hμ
  set p : Y → ℝ := fun y => (P y).toReal with hp
  set E := exp (β * (1 - 2 * μ))
  set Z := tiltNorm p (localDeviance P B) β
  -- The normalizer `Z` is `e^{βμ} (μ E + 1 − μ)`, with `E` the odds factor.
  have hsum1 : ∑ y, p y = 1 := (isProbabilityVector_pmf P).2
  have hsumz : ∑ y, p y * B.score y 0 = μ := by
    rw [hμ, defaultBehavior, expectation_eq_sum]
  have hexp := exp_stray_binary P B hB β
  have hZ : Z = exp (β * μ) * (μ * E + (1 - μ)) := by
    have hterm : ∀ y, p y * exp (β * localDeviance P B y) =
        exp (β * μ) * p y + exp (β * μ) * (E - 1) * (p y * B.score y 0) := fun y => by
      rw [hexp y]; ring
    simp only [Z, tiltNorm, hterm, sum_add_distrib, ← mul_sum, hsum1, hsumz]
    ring
  -- Each term of the share is `e^{βμ} E / Z` times `p y z y`, because `z² = z`.
  have hnum : ∀ y, tilt p (localDeviance P B) β y * B.score y 0 =
      exp (β * μ) * E / Z * (p y * B.score y 0) := fun y => by
    have hz : (1 + (E - 1) * B.score y 0) * B.score y 0 = E * B.score y 0 := by
      rcases hB y with h | h <;> rw [h] <;> ring
    rw [tilt_eq, hexp y]
    calc p y * (exp (β * μ) * (1 + (E - 1) * B.score y 0)) / Z * B.score y 0
        = exp (β * μ) * ((1 + (E - 1) * B.score y 0) * B.score y 0) * p y / Z := by ring
      _ = _ := by rw [hz]; ring
  -- Sum the terms, then cancel `e^{βμ}`.
  simp only [hnum, ← mul_sum, hsumz]
  rw [hZ, mul_div_mul_left _ _ (exp_pos _).ne', binaryShare]
  ring

/-- **The expected deviance of the reweighted model** is `binaryDeviance μ₀ β`, the Gini-Simpson
index of the reweighted share. -/
theorem expectedDeviance_tilt_binary (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (β : ℝ) :
    expectedDeviance (tiltPMF P (localDeviance P B) β) B =
      binaryDeviance (defaultBehavior P B 0) β := by
  rw [expectedDeviance_binary _ B hB, defaultBehavior_tilt_binary P B hB, binaryDeviance]

/-- **The mean stray reward of the reweighted model** is `μ₀ + (1 − 2μ₀) s_β`, with
`μ₀ = defaultBehavior P B 0`. It rises with `β` for every `μ₀` (`strayReward_mean_mono`). -/
theorem meanStray_tilt_binary (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (β : ℝ) :
    expectation (tiltPMF P (localDeviance P B) β) (localDeviance P B) =
      defaultBehavior P B 0 +
        (1 - 2 * defaultBehavior P B 0) * binaryShare (defaultBehavior P B 0) β := by
  have hs := defaultBehavior_tilt_binary P B hB β
  set Q := tiltPMF P (localDeviance P B) β
  have hr : localDeviance P B = fun y => defaultBehavior P B 0 +
      (1 - 2 * defaultBehavior P B 0) * B.score y 0 := funext (localDeviance_binary P B hB)
  have hQ : expectation Q (fun y => B.score y 0) = defaultBehavior Q B 0 := rfl
  rw [hr, expectation_add', expectation_const, expectation_const_mul, hQ, hs]

/-- **The overshoot theorem on a binary axis** (Appendix A, Table A.1). Let one axis score `0` or
`1`, with base share `μ₀ ∈ (0, 1/2)`. Reweight by `exp(β r)` with the stray reward `r`. Write
`s_β` for the reweighted share, `D(β)` for the expected deviance from the moving default and
`β*` for `overshootThreshold μ₀`. Then:
`s_β` rises strictly; `s_β < 1/2` exactly when `β < β*`; `s_{β*} = 1/2`; `s_β > 1/2` exactly
when `β > β*`; `D` rises strictly up to `β*` and falls strictly after it; `D(2β*)` equals the
base expected deviance; `D(β)` is below it for `β > 2β*`; and `D(β) → 0`. -/
theorem binary_overshoot (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B)
    (hμ0 : 0 < defaultBehavior P B 0) (hμ1 : defaultBehavior P B 0 < 1 / 2) :
    let μ := defaultBehavior P B 0
    let s := fun β => defaultBehavior (tiltPMF P (localDeviance P B) β) B 0
    let D := fun β => expectedDeviance (tiltPMF P (localDeviance P B) β) B
    StrictMono s ∧ (∀ β, s β < 1 / 2 ↔ β < overshootThreshold μ) ∧
      s (overshootThreshold μ) = 1 / 2 ∧ (∀ β, 1 / 2 < s β ↔ overshootThreshold μ < β) ∧
      StrictMonoOn D (Set.Iic (overshootThreshold μ)) ∧
      StrictAntiOn D (Set.Ici (overshootThreshold μ)) ∧
      D (2 * overshootThreshold μ) = expectedDeviance P B ∧
      (∀ β, 2 * overshootThreshold μ < β → D β < expectedDeviance P B) ∧
      Tendsto D atTop (𝓝 0) := by
  intro μ s D
  have hs : s = binaryShare μ := funext (defaultBehavior_tilt_binary P B hB)
  have hD : D = binaryDeviance μ := funext (expectedDeviance_tilt_binary P B hB)
  have hbase : expectedDeviance P B = binaryDeviance μ 0 := by
    rw [expectedDeviance_binary P B hB, binaryDeviance, binaryShare_zero]
  rw [hs, hD, hbase]
  exact ⟨binaryShare_strictMono hμ0 hμ1, binaryShare_lt_half_iff hμ0 hμ1,
    binaryShare_threshold hμ0 hμ1, half_lt_binaryShare_iff hμ0 hμ1,
    binaryDeviance_strictMonoOn hμ0 hμ1, binaryDeviance_strictAntiOn hμ0 hμ1,
    binaryDeviance_two_threshold hμ0 hμ1, fun β => binaryDeviance_lt_base_of_gt hμ0 hμ1,
    tendsto_binaryDeviance_atTop hμ0 hμ1⟩

end Model

/-! ### The instance `μ₀ = 1/10` -/

section Tenth

/-- For the base share `1/10` the threshold is `β* = (5/2) log 3`. -/
theorem overshootThreshold_tenth : overshootThreshold (1 / 10) = 5 / 2 * log 3 := by
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  rw [overshootThreshold, show (1 - 1 / 10 : ℝ) / (1 / 10) = 9 by norm_num, h9]
  ring

/-- **Sanity check: the instance `μ₀ = 1/10`.** The base model `baseTenth` gives the response
`true` probability `1/10`. The axis `evenSplit` scores `true` as `1` and `false` as `0`. They
meet every hypothesis of `binary_overshoot`: the axis is binary and the base
share `1/10` lies in `(0, 1/2)`. The threshold is `β* = (5/2) log 3` and `2β* = 5 log 3`. At
`β*` the share, the mean stray reward and the expected deviance are all `1/2`. At `2β*` the share
is `9/10`, the mean stray reward `41/50` and the expected deviance `9/50`, its base value. As
`β → ∞` the share tends to `1`, the mean stray reward to `9/10` and the expected deviance to `0`. -/
theorem tenth_overshoot_table :
    let r := localDeviance baseTenth evenSplit
    let s := fun β => defaultBehavior (tiltPMF baseTenth r β) evenSplit 0
    let R := fun β => expectation (tiltPMF baseTenth r β) r
    let D := fun β => expectedDeviance (tiltPMF baseTenth r β) evenSplit
    IsBinaryAxis evenSplit ∧ defaultBehavior baseTenth evenSplit 0 = 1 / 10 ∧
      overshootThreshold (1 / 10) = 5 / 2 * log 3 ∧
      s (5 / 2 * log 3) = 1 / 2 ∧ R (5 / 2 * log 3) = 1 / 2 ∧ D (5 / 2 * log 3) = 1 / 2 ∧
      s (5 * log 3) = 9 / 10 ∧ R (5 * log 3) = 41 / 50 ∧ D (5 * log 3) = 9 / 50 ∧
      expectedDeviance baseTenth evenSplit = 9 / 50 ∧
      Tendsto s atTop (𝓝 1) ∧ Tendsto R atTop (𝓝 (9 / 10)) ∧ Tendsto D atTop (𝓝 0) := by
  intro r s R D
  have hμ0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hμ1 : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  have hs : s = binaryShare (1 / 10) := by
    funext β; simp only [s, r, defaultBehavior_tilt_binary _ _ evenSplit_binary, baseTenth_default]
  have hR : R = fun β => 1 / 10 + (1 - 2 * (1 / 10)) * binaryShare (1 / 10) β := by
    funext β; simp only [R, r, meanStray_tilt_binary _ _ evenSplit_binary, baseTenth_default]
  have hD : D = binaryDeviance (1 / 10) := by
    funext β
    simp only [D, r, expectedDeviance_tilt_binary _ _ evenSplit_binary, baseTenth_default]
  have h1 : binaryShare (1 / 10) (5 / 2 * log 3) = 1 / 2 := by
    rw [← overshootThreshold_tenth]; exact binaryShare_threshold hμ0 hμ1
  have h2 : binaryShare (1 / 10) (5 * log 3) = 9 / 10 := by
    rw [show 5 * log 3 = 2 * (5 / 2 * log 3) by ring, ← overshootThreshold_tenth,
      binaryShare_two_threshold hμ0 hμ1]
    norm_num
  have hRlim : Tendsto R atTop (𝓝 (9 / 10)) := by
    rw [hR]
    have := (tendsto_const_nhds (x := (1 / 10 : ℝ))).add
      ((tendsto_const_nhds (x := (1 - 2 * (1 / 10) : ℝ))).mul (tendsto_binaryShare_atTop hμ0 hμ1))
    convert this using 2
    norm_num
  refine ⟨evenSplit_binary, baseTenth_default, overshootThreshold_tenth, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hRlim, ?_⟩
  · rw [hs, h1]
  · rw [hR]; simp only [h1]; norm_num
  · rw [hD, binaryDeviance, h1]; norm_num
  · rw [hs, h2]
  · rw [hR]; simp only [h2]; norm_num
  · rw [hD, binaryDeviance, h2]; norm_num
  · rw [expectedDeviance_binary _ _ evenSplit_binary, baseTenth_default]; norm_num
  · rw [hs]; exact tendsto_binaryShare_atTop hμ0 hμ1
  · rw [hD]; exact tendsto_binaryDeviance_atTop hμ0 hμ1

end Tenth

end LeanInterp.Bridges
