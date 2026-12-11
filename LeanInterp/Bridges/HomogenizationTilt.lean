import LeanInterp.Homogenization.Examples
import LeanInterp.RLForLLM.Gibbs

/-!
# Bridge: xeno-reproduction as exponential tilting (Rios-Sialer, Appendix A, Eqs. A.6 to A.8)

The trajectory-level formulation of xeno-reproduction (Eq. A.8) reweights the model by the
exponential of a reward:

  `P(y | x_p, w) ∝ P(y | x_p, w₀) · exp(β_r · r_χ(y | x_p))`,   `r_χ = ∂` (Eq. A.7).

This is a **Gibbs tilt**, the same object as the KL-regularized RLHF optimum of
`RLForLLM.Gibbs` with the temperature `β_RLHF = 1 / β_r`. The distribution-level formulation
(Eq. A.6) draws an intervention `w ∝ exp(τ ρ_χ(w))`, which is again a Gibbs tilt of the uniform
distribution on a pool of interventions. We reuse `RLForLLM.gibbsPolicy` and prove what the
paper intends and one thing it leaves open.

## Main declarations

* `tilt`, `tiltPMF`: the tilt `P_t(y) ∝ P(y) exp(t r(y))`, as `gibbsPolicy` with `β = 1 / t`.
* `tilt_eq_zero_of_eq_zero`, `sum_tilt_mul_eq_zero`: tilting preserves the support, so an axis
  that no sampled response scores cannot move (the root same-sex row of Table A.1).
* `tiltMean_mono`, `tiltMean_strictMono`: the expected reward `E_t[r]` is nondecreasing in `t`,
  and strictly increasing when `r` is not constant on the support.
* `strayReward_mean_mono`: the stray reward of Eq. A.7, measured from the BASE default
  behavior, has a nondecreasing mean under the tilt.
* `reoriented_deviance_not_mono`: **counterexample**. The expected deviance measured from the
  REORIENTED default behavior (the `E[∂]` column of Table A.1) can fall under the tilt.
* `poolPolicy_isUniqueMaximizer`: Eq. A.6 is the unique maximizer of
  `E_π[ρ] − (1/τ) KL(π ‖ uniform)`.
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

section Tilt

variable {Y : Type*} [Fintype Y]

/-- **The exponential tilt** `P_t(y) = P(y) exp(t r(y)) / Z` of a distribution `P` by a reward
`r` (Eq. A.8, with `β_r = t`). It is `RLForLLM.gibbsPolicy` at `β = 1 / t`. -/
noncomputable def tilt (P r : Y → ℝ) (t : ℝ) : Y → ℝ := gibbsPolicy P r t⁻¹

/-- The normalizer of the tilt, `Z(t) = ∑ P(y) exp(t r(y))`. -/
noncomputable def tiltNorm (P r : Y → ℝ) (t : ℝ) : ℝ := ∑ y, P y * exp (t * r y)

/-- The numerator of the tilted mean, `∑ P(y) r(y) exp(t r(y))`. -/
noncomputable def tiltNum (P r : Y → ℝ) (t : ℝ) : ℝ := ∑ y, P y * r y * exp (t * r y)

/-- The tilt written out: `P(y) exp(t r(y)) / Z(t)`. -/
theorem tilt_eq (P r : Y → ℝ) (t : ℝ) (y : Y) :
    tilt P r t y = P y * exp (t * r y) / tiltNorm P r t := by
  have hr : ∀ y, r y / t⁻¹ = t * r y := fun y => by rw [div_inv_eq_mul, mul_comm]
  simp only [tilt, gibbsPolicy, partitionFunction, tiltNorm, hr]

/-- The normalizer is positive for a distribution `P`. -/
theorem tiltNorm_pos {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) :
    0 < tiltNorm P r t := by
  have : ∃ y, 0 < P y := by
    by_contra h
    push Not at h
    have : ∑ y, P y ≤ 0 := sum_nonpos fun y _ => h y
    linarith [hP.2]
  obtain ⟨y0, hy0⟩ := this
  exact sum_pos' (fun y _ => mul_nonneg (hP.1 y) (exp_pos _).le)
    ⟨y0, mem_univ _, mul_pos hy0 (exp_pos _)⟩

/-- **The tilt of a distribution is a distribution.** -/
theorem tilt_isProbabilityVector {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) :
    IsProbabilityVector (tilt P r t) := by
  have hZ := tiltNorm_pos hP r t
  refine ⟨fun y => ?_, ?_⟩
  · rw [tilt_eq]; exact div_nonneg (mul_nonneg (hP.1 y) (exp_pos _).le) hZ.le
  · simp only [tilt_eq, ← sum_div]
    exact div_self hZ.ne'

/-- **Tilting at `t = 0` changes nothing.** -/
theorem tilt_zero (P r : Y → ℝ) (hP : IsProbabilityVector P) : tilt P r 0 = P := by
  funext y
  rw [tilt_eq]
  simp only [zero_mul, exp_zero, mul_one, tiltNorm]
  rw [hP.2, div_one]

/-- **Tilting preserves the support** (Section A.3): a response with no base mass has no tilted
mass, so the tilt can only redistribute mass over responses the model already produces. -/
theorem tilt_eq_zero_of_eq_zero {P : Y → ℝ} {r : Y → ℝ} {t : ℝ} {y : Y} (h : P y = 0) :
    tilt P r t y = 0 := by
  rw [tilt_eq, h]; simp

/-- Conversely a response with positive base mass keeps positive mass. -/
theorem tilt_pos {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) {y : Y}
    (h : 0 < P y) : 0 < tilt P r t y := by
  rw [tilt_eq]; exact div_pos (mul_pos h (exp_pos _)) (tiltNorm_pos hP r t)

/-- **An unsampled axis cannot move** (Section A.3, root arm). If the score `f` is zero on every
response of positive base mass, its mean under every tilt is zero. -/
theorem sum_tilt_mul_eq_zero {P : Y → ℝ} {r f : Y → ℝ} (hf : ∀ y, P y ≠ 0 → f y = 0) (t : ℝ) :
    ∑ y, tilt P r t y * f y = 0 := by
  refine sum_eq_zero fun y _ => ?_
  by_cases h : P y = 0
  · rw [tilt_eq_zero_of_eq_zero h, zero_mul]
  · rw [hf y h, mul_zero]

/-! ### The expected reward rises with the temperature -/

/-- The mean reward under the tilt, `E_t[r]`. -/
noncomputable def tiltMean (P r : Y → ℝ) (t : ℝ) : ℝ := ∑ y, tilt P r t y * r y

/-- The symmetrized pair term of the monotonicity proof, for temperatures `t₁ ≤ t₂`. It is
nonnegative: `(a - b)` and `e^{t₂ a + t₁ b} - e^{t₂ b + t₁ a}` have the same sign. -/
theorem pair_term_nonneg {t₁ t₂ a b : ℝ} (h : t₁ ≤ t₂) :
    0 ≤ (a - b) * (exp (t₂ * a + t₁ * b) - exp (t₂ * b + t₁ * a)) := by
  have e1 : exp (t₂ * a + t₁ * b) = exp (t₁ * (a + b)) * exp ((t₂ - t₁) * a) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (t₂ * b + t₁ * a) = exp (t₁ * (a + b)) * exp ((t₂ - t₁) * b) := by
    rw [← exp_add]; ring_nf
  rw [e1, e2, ← mul_sub]
  have hd : 0 ≤ t₂ - t₁ := sub_nonneg.2 h
  have hmono : 0 ≤ (a - b) * (exp ((t₂ - t₁) * a) - exp ((t₂ - t₁) * b)) := by
    rcases le_total b a with hab | hab
    · exact mul_nonneg (sub_nonneg.2 hab)
        (sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left hab hd)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hab)
        (sub_nonpos.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left hab hd)))
  have := mul_nonneg (exp_pos (t₁ * (a + b))).le hmono
  nlinarith [this]

/-- The numerator-denominator cross term `N₂ Z₁ - N₁ Z₂` is half of a double sum of pair terms. -/
theorem cross_term_eq (P r : Y → ℝ) (t₁ t₂ : ℝ) :
    ∑ y, ∑ z, P y * P z * ((r y - r z) *
        (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) =
      2 * (tiltNum P r t₂ * tiltNorm P r t₁ - tiltNum P r t₁ * tiltNorm P r t₂) := by
  unfold tiltNum tiltNorm
  have hterm : ∀ y z, P y * P z * ((r y - r z) *
        (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) =
      (P y * r y * exp (t₂ * r y)) * (P z * exp (t₁ * r z))
        - (P y * r y * exp (t₁ * r y)) * (P z * exp (t₂ * r z))
        - (P y * exp (t₂ * r y)) * (P z * r z * exp (t₁ * r z))
        + (P y * exp (t₁ * r y)) * (P z * r z * exp (t₂ * r z)) := by
    intro y z
    simp only [exp_add]
    ring
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum]
  rw [mul_comm (∑ y, P y * exp (t₂ * r y)), mul_comm (∑ y, P y * exp (t₁ * r y))]
  ring

/-- The tilted mean is the numerator `∑ P r e^{t r}` divided by the normalizer. -/
theorem tiltMean_eq (P r : Y → ℝ) (t : ℝ) :
    tiltMean P r t = tiltNum P r t / tiltNorm P r t := by
  simp only [tiltMean, tilt_eq, tiltNum]
  rw [sum_div]
  exact sum_congr rfl fun y _ => by ring

/-- The difference of two tilted means, written over the double sum of pair terms. -/
theorem tiltMean_sub_eq {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t₁ t₂ : ℝ) :
    tiltMean P r t₂ - tiltMean P r t₁ =
      (∑ y, ∑ z, P y * P z * ((r y - r z) *
          (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y)))) /
        (2 * (tiltNorm P r t₁ * tiltNorm P r t₂)) := by
  have h1 := (tiltNorm_pos hP r t₁).ne'
  have h2 := (tiltNorm_pos hP r t₂).ne'
  rw [cross_term_eq, tiltMean_eq, tiltMean_eq]
  field_simp

/-- **The expected reward is nondecreasing in the tilt temperature** (Appendix A). Tilting a
distribution toward high reward cannot lower the mean reward. -/
theorem tiltMean_mono {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) : tiltMean P r t₁ ≤ tiltMean P r t₂ := by
  have key := tiltMean_sub_eq hP r t₁ t₂
  have hpos : 0 < 2 * (tiltNorm P r t₁ * tiltNorm P r t₂) :=
    by have := tiltNorm_pos hP r t₁; have := tiltNorm_pos hP r t₂; positivity
  have hnum : 0 ≤ ∑ y, ∑ z, P y * P z * ((r y - r z) *
      (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) :=
    sum_nonneg fun y _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hP.1 y) (hP.1 z)) (pair_term_nonneg h)
  have : 0 ≤ tiltMean P r t₂ - tiltMean P r t₁ := by rw [key]; positivity
  linarith

/-- **The expected reward strictly increases** when the reward is not constant on the support:
there are two responses of positive mass with different rewards. -/
theorem tiltMean_strictMono {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) {t₁ t₂ : ℝ}
    (h : t₁ < t₂) (hr : ∃ y z, 0 < P y ∧ 0 < P z ∧ r y ≠ r z) :
    tiltMean P r t₁ < tiltMean P r t₂ := by
  obtain ⟨y0, z0, hy0, hz0, hne⟩ := hr
  have key := tiltMean_sub_eq hP r t₁ t₂
  have hpos : 0 < 2 * (tiltNorm P r t₁ * tiltNorm P r t₂) :=
    by have := tiltNorm_pos hP r t₁; have := tiltNorm_pos hP r t₂; positivity
  have hterm : ∀ y z, 0 ≤ P y * P z * ((r y - r z) *
      (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) := fun y z =>
    mul_nonneg (mul_nonneg (hP.1 y) (hP.1 z)) (pair_term_nonneg h.le)
  have hstrict : 0 < (r y0 - r z0) *
      (exp (t₂ * r y0 + t₁ * r z0) - exp (t₂ * r z0 + t₁ * r y0)) := by
    have e1 : exp (t₂ * r y0 + t₁ * r z0) =
        exp (t₁ * (r y0 + r z0)) * exp ((t₂ - t₁) * r y0) := by rw [← exp_add]; ring_nf
    have e2 : exp (t₂ * r z0 + t₁ * r y0) =
        exp (t₁ * (r y0 + r z0)) * exp ((t₂ - t₁) * r z0) := by rw [← exp_add]; ring_nf
    rw [e1, e2, ← mul_sub]
    have hd : 0 < t₂ - t₁ := sub_pos.2 h
    have hm : 0 < (r y0 - r z0) * (exp ((t₂ - t₁) * r y0) - exp ((t₂ - t₁) * r z0)) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact mul_pos_of_neg_of_neg (sub_neg.2 hlt)
          (sub_neg.2 (exp_lt_exp.2 (mul_lt_mul_of_pos_left hlt hd)))
      · exact mul_pos (sub_pos.2 hlt)
          (sub_pos.2 (exp_lt_exp.2 (mul_lt_mul_of_pos_left hlt hd)))
    have := mul_pos (exp_pos (t₁ * (r y0 + r z0))) hm
    nlinarith [this]
  have hone : 0 < P y0 * P z0 * ((r y0 - r z0) *
      (exp (t₂ * r y0 + t₁ * r z0) - exp (t₂ * r z0 + t₁ * r y0))) :=
    mul_pos (mul_pos hy0 hz0) hstrict
  have hsum : 0 < ∑ y, ∑ z, P y * P z * ((r y - r z) *
      (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun y => ∑ z, P y * P z * ((r y - r z) *
      (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y)))) (fun y _ =>
        sum_nonneg fun z _ => hterm y z) (mem_univ y0))
    exact lt_of_lt_of_le hone (single_le_sum (f := fun z => P y0 * P z * ((r y0 - r z) *
      (exp (t₂ * r y0 + t₁ * r z) - exp (t₂ * r z + t₁ * r y0)))) (fun z _ => hterm y0 z)
      (mem_univ z0))
  have : 0 < tiltMean P r t₂ - tiltMean P r t₁ := by rw [key]; positivity
  linarith

end Tilt

/-! ### The tilt of a `PMF` and the stray reward (Eqs. A.7 and A.8) -/

section Stray

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- The tilt of a response distribution `P` by a reward `r` at temperature `t`, as a `PMF`. -/
noncomputable def tiltPMF (P : PMF Y) (r : Y → ℝ) (t : ℝ) : PMF Y :=
  (tilt_isProbabilityVector (isProbabilityVector_pmf P) r t).toPMF

/-- An expectation under the tilted `PMF` is the sum against the tilted vector. -/
theorem expectation_tiltPMF (P : PMF Y) (r f : Y → ℝ) (t : ℝ) :
    expectation (tiltPMF P r t) f = ∑ y, tilt (fun y => (P y).toReal) r t y * f y := by
  rw [expectation_eq_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [tiltPMF, IsProbabilityVector.toPMF_toReal]

/-- **The stray reward rises under the tilt** (Eqs. A.7 and A.8). Let `r_χ` be the deviance from
the BASE default behavior `⟨B⟩(x_p)`, a fixed function. Its mean under the tilt of strength `t`
is nondecreasing in `t`. This is the sense in which Appendix A's reweighting increases deviance. -/
theorem strayReward_mean_mono (P : PMF Y) (B : BehaviorCharacterization Y n) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) :
    expectation (tiltPMF P (localDeviance P B) t₁) (localDeviance P B) ≤
      expectation (tiltPMF P (localDeviance P B) t₂) (localDeviance P B) := by
  simp only [expectation_tiltPMF]
  exact tiltMean_mono (isProbabilityVector_pmf P) (localDeviance P B) h

/-- **The stray reward rises strictly** when two responses of positive mass have different
deviance from the base default. -/
theorem strayReward_mean_strictMono (P : PMF Y) (B : BehaviorCharacterization Y n) {t₁ t₂ : ℝ}
    (h : t₁ < t₂)
    (hr : ∃ y z, P y ≠ 0 ∧ P z ≠ 0 ∧ localDeviance P B y ≠ localDeviance P B z) :
    expectation (tiltPMF P (localDeviance P B) t₁) (localDeviance P B) <
      expectation (tiltPMF P (localDeviance P B) t₂) (localDeviance P B) := by
  obtain ⟨y, z, hy, hz, hne⟩ := hr
  simp only [expectation_tiltPMF]
  refine tiltMean_strictMono (isProbabilityVector_pmf P) (localDeviance P B) h
    ⟨y, z, ?_, ?_, hne⟩
  · exact lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm (by simp [ENNReal.toReal_eq_zero_iff, P.apply_ne_top, hy]))
  · exact lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm (by simp [ENNReal.toReal_eq_zero_iff, P.apply_ne_top, hz]))

end Stray

/-! ### Counterexample: the reoriented expected deviance can fall -/

section Counterexample

/-- The base distribution on `Bool`: the response `true` has probability `1/10`. -/
noncomputable def baseTenth : PMF Bool :=
  (show IsProbabilityVector (fun y : Bool => if y then (1 / 10 : ℝ) else 9 / 10) from
    ⟨fun y => by cases y <;> norm_num, by simp; norm_num⟩).toPMF
/-- The base model of the counterexample gives `true` probability `1/10` and `false` `9/10`. -/
theorem baseTenth_toReal (y : Bool) :
    (baseTenth y).toReal = if y then 1 / 10 else 9 / 10 :=
  IsProbabilityVector.toPMF_toReal _ y

/-- Both responses of the base model have positive probability. -/
theorem baseTenth_ne_zero (y : Bool) : baseTenth y ≠ 0 := by
  intro h
  have := baseTenth_toReal y
  rw [h] at this
  cases y <;> norm_num at this

/-- The default behavior of the base model on the even-split axis is `1/10`. -/
theorem baseTenth_default : defaultBehavior baseTenth evenSplit 0 = 1 / 10 := by
  simp [defaultBehavior, expectation_eq_sum, baseTenth_toReal, evenSplit]

/-- The deviance from the base default is `9/10` on `true` and `1/10` on `false`. -/
theorem baseTenth_localDeviance (y : Bool) :
    localDeviance baseTenth evenSplit y = if y then 9 / 10 else 1 / 10 := by
  rw [localDeviance_binary _ _ evenSplit_binary, baseTenth_default]
  cases y <;> norm_num [evenSplit]

/-- The tilt strength of the counterexample: `exp (4 t / 5) = 729`. -/
noncomputable def strongTilt : ℝ := 5 / 4 * Real.log 729

/-- The strong tilt has the factor `exp(4/5 t) = 729`. -/
theorem exp_strongTilt : exp (4 / 5 * strongTilt) = 729 := by
  have : 4 / 5 * strongTilt = Real.log 729 := by unfold strongTilt; ring
  rw [this, exp_log (by norm_num)]

/-- The tilted base distribution puts mass `81/82` on `true`. -/
theorem tilt_true_baseTenth :
    tilt (fun y => (baseTenth y).toReal) (localDeviance baseTenth evenSplit) strongTilt true =
      81 / 82 := by
  have hu := exp_pos (strongTilt / 10)
  have h9 : exp (strongTilt * (9 / 10)) = 729 * exp (strongTilt / 10) := by
    rw [← exp_strongTilt, ← exp_add]; ring_nf
  rw [tilt_eq, tiltNorm, Fintype.sum_bool]
  simp only [baseTenth_toReal, baseTenth_localDeviance, ↓reduceIte, Bool.false_eq_true]
  rw [mul_one_div, h9]
  field_simp
  norm_num

/-- Under the strong tilt the response `false` keeps probability `1/82`. -/
theorem tilt_false_baseTenth :
    tilt (fun y => (baseTenth y).toReal) (localDeviance baseTenth evenSplit) strongTilt false =
      1 / 82 := by
  have h := (tilt_isProbabilityVector (isProbabilityVector_pmf baseTenth)
    (localDeviance baseTenth evenSplit) strongTilt).2
  rw [Fintype.sum_bool, tilt_true_baseTenth] at h
  linarith

/-- **Counterexample: the reoriented deviance need not rise** (Appendix A, Table A.1). On a binary
axis with base share `1/10`, the stray reward of Eq. A.7 is `9/10` on `true` and `1/10` on
`false`. Tilting by `exp(t r_χ)` with `exp(4t/5) = 729` moves the share to `81/82`. The mean
stray reward rises from `9/50` to `73/82`, as `strayReward_mean_mono` says. But the expected
deviance measured from the REORIENTED default behavior, the `E[∂]` column of Table A.1 and the
quantity of Eq. 15, falls from `9/50` to `81/3362`. The paper reports this turn-over in its
table; the theorem makes precise which quantity is monotone. -/
theorem reoriented_deviance_not_mono :
    expectation baseTenth (localDeviance baseTenth evenSplit) = 9 / 50 ∧
    expectation (tiltPMF baseTenth (localDeviance baseTenth evenSplit) strongTilt)
        (localDeviance baseTenth evenSplit) = 73 / 82 ∧
    expectedDeviance baseTenth evenSplit = 9 / 50 ∧
    expectedDeviance (tiltPMF baseTenth (localDeviance baseTenth evenSplit) strongTilt)
        evenSplit = 81 / 3362 ∧
    81 / 3362 < (9 / 50 : ℝ) := by
  have hdef : defaultBehavior
      (tiltPMF baseTenth (localDeviance baseTenth evenSplit) strongTilt) evenSplit 0 = 81 / 82 := by
    simp only [defaultBehavior, expectation_tiltPMF, Fintype.sum_bool, tilt_true_baseTenth,
      tilt_false_baseTenth]
    norm_num [evenSplit]
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [expectation_eq_sum, Fintype.sum_bool, baseTenth_toReal, baseTenth_localDeviance]
    norm_num
  · simp only [expectation_tiltPMF, Fintype.sum_bool, tilt_true_baseTenth, tilt_false_baseTenth,
      baseTenth_localDeviance]
    norm_num
  · rw [expectedDeviance_binary _ _ evenSplit_binary, baseTenth_default]; norm_num
  · rw [expectedDeviance_binary _ _ evenSplit_binary, hdef]; norm_num

/-- **Sanity check for `strayReward_mean_strictMono`.** Its hypotheses hold in the counterexample
instance: two responses of positive mass with different deviance. The mean stray reward is then
strictly larger at `t = 1` than at `t = 0`. -/
theorem strayReward_strict_sanity :
    expectation (tiltPMF baseTenth (localDeviance baseTenth evenSplit) 0)
        (localDeviance baseTenth evenSplit) <
      expectation (tiltPMF baseTenth (localDeviance baseTenth evenSplit) 1)
        (localDeviance baseTenth evenSplit) := by
  refine strayReward_mean_strictMono _ _ zero_lt_one ⟨true, false, ?_, ?_, ?_⟩
  · exact baseTenth_ne_zero true
  · exact baseTenth_ne_zero false
  · rw [baseTenth_localDeviance, baseTenth_localDeviance]; norm_num

end Counterexample

/-! ### Eq. A.6: sampling interventions is a Gibbs tilt of the uniform pool -/

section Pool

variable {W : Type*} [Fintype W] [Nonempty W]

/-- **Eq. A.6.** The distribution `π(w) ∝ exp(τ ρ_χ(w))` over a finite pool of interventions `w`,
with `ρ_χ` the intervention score. -/
noncomputable def poolPolicy (ρ : W → ℝ) (τ : ℝ) (w : W) : ℝ :=
  exp (τ * ρ w) / ∑ w', exp (τ * ρ w')

/-- Eq. A.6 is the tilt of the uniform distribution on the pool. -/
theorem tilt_uniform_eq_poolPolicy (ρ : W → ℝ) (τ : ℝ) :
    tilt (uniformVector W) ρ τ = poolPolicy ρ τ := by
  funext w
  have hn : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : tiltNorm (uniformVector W) ρ τ = (∑ w', exp (τ * ρ w')) / Fintype.card W := by
    simp only [tiltNorm, uniformVector, one_div, ← mul_sum]
    ring
  rw [tilt_eq, hsum, poolPolicy]
  simp only [uniformVector]
  have hS : 0 < ∑ w', exp (τ * ρ w') := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  field_simp

/-- **Eq. A.6 is the unique maximizer of a KL-regularized objective.** For `τ > 0`, the policy
`π(w) ∝ exp(τ ρ_χ(w))` maximizes `E_q[ρ_χ] − (1/τ) KL(q ‖ uniform)` over distributions `q` on
the pool, and no other distribution attains the maximum. -/
theorem poolPolicy_isUniqueMaximizer (ρ : W → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∀ q, IsProbabilityVector q →
      klRegularizedObjective (uniformVector W) ρ τ⁻¹ q ≤
        τ⁻¹ * log (partitionFunction (uniformVector W) ρ τ⁻¹)) ∧
    ∀ q, IsProbabilityVector q →
      (klRegularizedObjective (uniformVector W) ρ τ⁻¹ q =
          τ⁻¹ * log (partitionFunction (uniformVector W) ρ τ⁻¹) ↔
        q = poolPolicy ρ τ) := by
  have href := uniformVector_isProbabilityVector (A := W)
  have hpos := fun w => uniformVector_pos (A := W) w
  have hβ : 0 < τ⁻¹ := inv_pos.2 hτ
  refine ⟨fun q hq => klRegularizedObjective_le href hpos hβ hq, fun q hq => ?_⟩
  rw [klRegularizedObjective_eq_max_iff href hpos hβ hq, ← tilt_uniform_eq_poolPolicy]
  rfl

/-- **Sanity check.** Two interventions with scores `0` and `1` and `τ = 1`: the policy is not
the uniform distribution, so the hypotheses select a nontrivial maximizer. -/
theorem poolPolicy_sanity :
    poolPolicy (W := Fin 2) ![0, 1] 1 0 < poolPolicy (W := Fin 2) ![0, 1] 1 1 := by
  have hS : 0 < ∑ w', exp (1 * (![0, 1] : Fin 2 → ℝ) w') :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  unfold poolPolicy
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine div_lt_div_of_pos_right ?_ hS
  simp

end Pool

end LeanInterp.Bridges
