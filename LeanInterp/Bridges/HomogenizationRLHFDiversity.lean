import LeanInterp.Bridges.HomogenizationOvershootLimit
import LeanInterp.Bridges.HomogenizationPopulationsXeno
import LeanInterp.Homogenization.AxisCovariance
import LeanInterp.Homogenization.PopulationsGroup

/-!
# Bridge: when the RLHF optimum homogenizes (Rios-Sialer, Section 8 and Appendix A)

A behavior characterization `B` scores each response `y` on `n` axes in `[0, 1]`. The **default**
`μ(P) = E_P[B]` of a response law `P` is its average score vector. The **deviance** of a response is
`∂(y) = RMS(B(y) − μ(P))`, with `RMS(v) = √(∑ᵢ vᵢ² / n)`. The mean square deviance `E_P[∂²]`
measures how spread out the responses are; `0` means fully homogenized.

The KL-regularized RLHF optimum for a reward `R` is the exponential tilt
`P_β(y) ∝ P₀(y) e^{β R(y)}` of the base model `P₀` (`tiltPMF`; `tilt_isUniqueMaximizer` proves the
variational principle). Here `β` is the **strength**, the inverse of the KL weight that
`HomogenizationRLHF` calls `β`; the chapter writes it `λ`. The results hold for every real `β`;
RLHF uses `β ≥ 0`. The paper argues that RLHF homogenizes. We ask what the tilt does to `E_β[∂²]`,
the mean square deviance of `P_β`, with every deviance `∂_β` measured from `μ(P_β)`.

* `hasDerivAt_meanSqDeviance_tilt`: **the response formula.** For every reward,
  `d/dβ E_β[∂²] = Cov_β(∂_β², R)`. At `β = 0` the sign of `Cov_{P₀}(∂₀², R)` decides whether RLHF
  first homogenizes or first diversifies (`exists_meanSqDeviance_tilt_gt`,
  `exists_meanSqDeviance_tilt_lt`). Here `∂₀² = RMS(B − μ(P₀))²`.
* `tendsto_meanSqDeviance_tilt_atTop_zero_iff`: **the exact limit.** As `β → ∞`, `E_β[∂²]` tends
  to the spread of the behavior vectors within `argmax R` (`tendsto_meanSqDeviance_tilt_atTop`).
  It tends to `0` exactly when all reward maximizers share one behavior vector. This generalizes
  `xeno_limit_meanSq_eq_zero_iff` from the stray reward to any reward.
* `rlhf_diversifies`: **counterexample.** Base `(8/10, 1/10, 1/10)` on three responses with scores
  `0, 1/2, 1` and reward `(0, 1, 1)`. The expected deviance rises strictly on `[0, log 4]`, the
  mean square deviance rises strictly on `[0, log 5]`, and the mean square deviance tends to
  `1/16`. So RLHF does not always homogenize.

All theorems assume a base model with full support where the large-`β` limit is involved.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-! ### The response of an expectation to the tilt -/

section Response

omit [Fintype Y] in
/-- **A covariance is an expectation against the centered reward**:
`Cov(f, r) = E[f · (r − E r)]`. In this form it is linear in `f`. -/
theorem covariance_eq_expectation_centered [Finite Y] (Q : PMF Y) (f r : Y → ℝ) :
    covariance Q f r = expectation Q (fun y => f y * (r y - expectation Q r)) := by
  rw [covariance_eq_sub]
  have h : (fun y => f y * (r y - expectation Q r)) =
      fun y => f y * r y + (-expectation Q r) * f y := funext fun y => by ring
  rw [h, expectation_add' Q (fun y => f y * r y) (fun y => (-expectation Q r) * f y),
    expectation_const_mul]
  ring

/-- **Tilting at strength `0` returns the base model.** -/
theorem tiltPMF_zero (P : PMF Y) (r : Y → ℝ) : tiltPMF P r 0 = P := by
  ext y
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ y), ← ENNReal.ofReal_toReal (P.apply_ne_top y),
    tiltPMF_toReal, tilt_zero _ _ (isProbabilityVector_pmf P)]

/-- The numerator `∑ P f e^{t r}` of a tilted mean has derivative `∑ P f r e^{t r}`. -/
theorem hasDerivAt_tiltNumFun (P r f : Y → ℝ) (t : ℝ) :
    HasDerivAt (tiltNumFun P r f) (∑ y, P y * (f y * r y) * exp (t * r y)) t := by
  unfold tiltNumFun
  refine HasDerivAt.fun_sum fun y _ => ?_
  have h := ((hasDerivAt_id t).mul_const (r y)).exp.const_mul (P y * f y)
  simp only [id, one_mul] at h
  convert h using 1
  ring

/-- **Fluctuation and response for any observable.** Under the tilt `P_t ∝ P e^{t r}`,
`d/dt E_t[f] = Cov_t(f, r)`. This generalizes `hasDerivAt_tiltMean` (Eq. B.45) from `f = r` to
any `f`. -/
theorem hasDerivAt_expectation_tiltPMF (P : PMF Y) (r f : Y → ℝ) (t : ℝ) :
    HasDerivAt (fun s => expectation (tiltPMF P r s) f) (covariance (tiltPMF P r t) f r) t := by
  have hp := isProbabilityVector_pmf P
  have hZ := (tiltNorm_pos hp r t).ne'
  have hfun : (fun s => expectation (tiltPMF P r s) f) =
      fun s => tiltNumFun (fun y => (P y).toReal) r f s / tiltNorm (fun y => (P y).toReal) r s :=
    funext fun s => by rw [expectation_tiltPMF, tilt_sum_mul_eq]
  have hq := (hasDerivAt_tiltNumFun (fun y => (P y).toReal) r f t).div
    (hasDerivAt_tiltNorm _ r t) hZ
  rw [hfun]
  convert hq using 1
  rw [covariance_eq_sub]
  simp only [expectation_tiltPMF, tilt_sum_mul_eq]
  unfold tiltNumFun tiltNum
  field_simp
  simp only [mul_comm (r _) t]
  ring

end Response

/-! ### The response of the mean square deviance -/

section MeanSq

omit [Fintype Y] in
/-- **The mean square deviance as second moment minus squared mean.** With
`S(y) = ∑ᵢ Bᵢ(y)²` and `μ` the default of `Q`, `E[∂²] = E[S] / n − ∑ᵢ μᵢ² / n`. This is
`expectation_sqDist` at the reference point `0`. -/
theorem meanSqDeviance_eq_sub_sq [Finite Y] (Q : PMF Y) (B : BehaviorCharacterization Y n) :
    meanSqDeviance Q B = expectation Q (fun y => (∑ i, B.score y i ^ 2) / n) -
      (∑ i, defaultBehavior Q B i ^ 2) / n := by
  have h := expectation_sqDist Q B 0
  simp only [Pi.zero_apply, sub_zero, rms_sq_eq] at h
  rw [meanSqDeviance]
  linarith

/-- The squared deviance of one response, expanded around its default `m`:
`∑ᵢ (Bᵢ − mᵢ)² = ∑ᵢ Bᵢ² − 2 ∑ᵢ mᵢ Bᵢ + ∑ᵢ mᵢ²`. -/
theorem sum_sq_sub_expand (b m : Fin n → ℝ) :
    ∑ i, (b i - m i) ^ 2 = ∑ i, b i ^ 2 - 2 * ∑ i, m i * b i + ∑ i, m i ^ 2 := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype Y] in
/-- **The covariance of the squared deviance with a reward, axis by axis.**
`Cov(∂², r) = Cov(S / n, r) − (∑ᵢ 2 μᵢ Cov(Bᵢ, r)) / n`, where `μ` is the default of `Q`. The
constant `∑ᵢ μᵢ² / n` has no covariance with `r`. -/
theorem covariance_localDeviance_sq [Finite Y] (Q : PMF Y) (B : BehaviorCharacterization Y n)
    (r : Y → ℝ) :
    covariance Q (fun y => localDeviance Q B y ^ 2) r =
      covariance Q (fun y => (∑ i, B.score y i ^ 2) / n) r -
        (∑ i, 2 * defaultBehavior Q B i * covariance Q (fun y => B.score y i) r) / n := by
  have hc0 : expectation Q (fun y => r y - expectation Q r) = 0 := by
    rw [expectation_sub_const, sub_self]
  -- `∂² · (r − E r)` splits into the `S / n` term, a cross term, and a constant times `r − E r`.
  have hpt : (fun y => localDeviance Q B y ^ 2 * (r y - expectation Q r)) = fun y =>
      ((∑ i, B.score y i ^ 2) / n * (r y - expectation Q r) +
        (-2 / n) * ∑ i, defaultBehavior Q B i * (B.score y i * (r y - expectation Q r))) +
        ((∑ i, defaultBehavior Q B i ^ 2) / n) * (r y - expectation Q r) := by
    funext y
    have hmix : ∑ i, defaultBehavior Q B i * (B.score y i * (r y - expectation Q r)) =
        (∑ i, defaultBehavior Q B i * B.score y i) * (r y - expectation Q r) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [localDeviance, deviance, rms_sq_eq]
    simp only [orientation]
    rw [sum_sq_sub_expand, hmix]
    ring
  simp only [covariance_eq_expectation_centered]
  rw [hpt, expectation_add', expectation_add', expectation_const_mul, expectation_const_mul, hc0,
    expectation_finset_sum]
  simp only [expectation_const_mul, mul_zero, add_zero, mul_sum, sum_div]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- **The response formula for homogenization.** For any reward `r` and any strength `t`,
`d/dt E_t[∂_t²] = Cov_t(∂_t², r)`, with every deviance measured from the default of the tilted
model `P_t`. The mean square deviance rises with the RLHF strength exactly when the reward
favors the responses far from the current default. -/
theorem hasDerivAt_meanSqDeviance_tilt (P : PMF Y) (r : Y → ℝ)
    (B : BehaviorCharacterization Y n) (t : ℝ) :
    HasDerivAt (fun s => meanSqDeviance (tiltPMF P r s) B)
      (covariance (tiltPMF P r t) (fun y => localDeviance (tiltPMF P r t) B y ^ 2) r) t := by
  have hS := hasDerivAt_expectation_tiltPMF P r (fun y => (∑ i, B.score y i ^ 2) / n) t
  have hm : ∀ i, HasDerivAt (fun s => defaultBehavior (tiltPMF P r s) B i ^ 2)
      (2 * defaultBehavior (tiltPMF P r t) B i *
        covariance (tiltPMF P r t) (fun y => B.score y i) r) t := fun i => by
    have h := (hasDerivAt_expectation_tiltPMF P r (fun y => B.score y i) t).pow 2
    convert h using 1
    · rfl
    · simp only [defaultBehavior]
      norm_num
  have hg := hS.sub ((HasDerivAt.fun_sum (u := univ) fun i _ => hm i).div_const (n : ℝ))
  have hfun : (fun s => meanSqDeviance (tiltPMF P r s) B) = fun s =>
      expectation (tiltPMF P r s) (fun y => (∑ i, B.score y i ^ 2) / n) -
        (∑ i, defaultBehavior (tiltPMF P r s) B i ^ 2) / n :=
    funext fun s => meanSqDeviance_eq_sub_sq _ B
  rw [hfun, covariance_localDeviance_sq]
  exact hg

/-- **The initial slope.** At `β = 0` the derivative of `E_β[∂²]` is `Cov_{P₀}(∂₀², R)`, the
covariance under the base model of the squared deviance `RMS(B − μ(P₀))²` with the reward. -/
theorem hasDerivAt_meanSqDeviance_tilt_zero (P : PMF Y) (r : Y → ℝ)
    (B : BehaviorCharacterization Y n) :
    HasDerivAt (fun β => meanSqDeviance (tiltPMF P r β) B)
      (covariance P (fun y => localDeviance P B y ^ 2) r) 0 := by
  have h := hasDerivAt_meanSqDeviance_tilt P r B 0
  rwa [tiltPMF_zero] at h

/-- A function with positive derivative at `0` exceeds its value at `0` on some `(0, ε)`. -/
theorem exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h : 0 < f') :
    ∃ ε > 0, ∀ β ∈ Set.Ioo 0 ε, f 0 < f β := by
  have hev := hf.tendsto_slope_zero_right.eventually (lt_mem_nhds h)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨ε, hε, fun β hβ => ?_⟩
  have hpos : 0 < β⁻¹ • (f (0 + β) - f 0) := hsub hβ
  rw [zero_add, smul_eq_mul] at hpos
  have := (mul_pos_iff_of_pos_left (inv_pos.2 hβ.1)).1 hpos
  linarith

/-- **RLHF first diversifies when the reward favors outlying responses.** If
`Cov_{P₀}(∂₀², R) > 0`, then `E_β[∂²]` is strictly above its base value for every small `β > 0`.
-/
theorem exists_meanSqDeviance_tilt_gt (P : PMF Y) (r : Y → ℝ) (B : BehaviorCharacterization Y n)
    (h : 0 < covariance P (fun y => localDeviance P B y ^ 2) r) :
    ∃ ε > 0, ∀ β ∈ Set.Ioo 0 ε, meanSqDeviance P B < meanSqDeviance (tiltPMF P r β) B := by
  obtain ⟨ε, hε, hlt⟩ := exists_lt_of_hasDerivAt_pos (hasDerivAt_meanSqDeviance_tilt_zero P r B) h
  exact ⟨ε, hε, fun β hβ => by simpa only [tiltPMF_zero] using hlt β hβ⟩

/-- **RLHF first homogenizes when the reward favors typical responses.** If
`Cov_{P₀}(∂₀², R) < 0`, then `E_β[∂²]` is strictly below its base value for every small `β > 0`.
-/
theorem exists_meanSqDeviance_tilt_lt (P : PMF Y) (r : Y → ℝ) (B : BehaviorCharacterization Y n)
    (h : covariance P (fun y => localDeviance P B y ^ 2) r < 0) :
    ∃ ε > 0, ∀ β ∈ Set.Ioo 0 ε, meanSqDeviance (tiltPMF P r β) B < meanSqDeviance P B := by
  obtain ⟨ε, hε, hlt⟩ := exists_lt_of_hasDerivAt_pos
    (hasDerivAt_meanSqDeviance_tilt_zero P r B).neg (neg_pos.2 h)
  exact ⟨ε, hε, fun β hβ => by
    simpa only [Pi.neg_apply, tiltPMF_zero, neg_lt_neg_iff] using hlt β hβ⟩

end MeanSq

/-! ### The large-`β` limit for an arbitrary reward -/

section Limit

/-- **The limit spread is zero exactly when the maximizers agree.** For any reward `r` and any
value `M` that `r` attains, the mean square deviance of `P₀(· | r = M)` is `0` exactly when all
responses with `r = M` share one behavior vector. When `M` is the maximum this is the large-`β`
limit (`tendsto_meanSqDeviance_tilt_atTop`). This generalizes `xeno_limit_meanSq_eq_zero_iff`
from the stray reward to any reward. We assume `0 < n`, at least one axis. -/
theorem rlhf_limit_meanSq_eq_zero_iff (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ) {M : ℝ}
    (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) (hn : 0 < n) :
    meanSqDeviance (argmaxPMF P hP r M hA) B = 0 ↔
      ∀ y z, r y = M → r z = M → B.score y = B.score z := by
  rw [meanSqDeviance_argmaxPMF_eq_zero_iff, expectedDeviance_argmaxPMF_eq_sum]
  exact limit_expectedDeviance_eq_zero_iff (pmf_toReal_pos hP) hA hn B

/-- **RLHF homogenizes in the limit exactly when the reward maximizers agree.** Let `P₀` have
full support and let `r` attain its maximum `M`. Then `E_β[∂²] → 0` as `β → ∞` if and only if
all responses of reward `M` share one behavior vector. In every case the limit is the spread of
the behavior vectors within `argmax r` (`tendsto_meanSqDeviance_tilt_atTop`). -/
theorem tendsto_meanSqDeviance_tilt_atTop_zero_iff (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    {r : Y → ℝ} {M : ℝ} (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M)
    (B : BehaviorCharacterization Y n) (hn : 0 < n) :
    Tendsto (fun β => meanSqDeviance (tiltPMF P r β) B) atTop (𝓝 0) ↔
      ∀ y z, r y = M → r z = M → B.score y = B.score z := by
  have hlim := tendsto_meanSqDeviance_tilt_atTop P hP hM hA B
  rw [← rlhf_limit_meanSq_eq_zero_iff P hP r hA B hn]
  exact ⟨fun h => tendsto_nhds_unique hlim h, fun h => h ▸ hlim⟩

end Limit

/-! ### Counterexample: RLHF first diversifies, and its limit is not homogeneous -/

section Diversify

/-- The base weights `(8/10, 1/10, 1/10)`: the base model gives the first response with
probability `8/10`. -/
noncomputable def lowWeights : Fin 3 → ℝ := ![8 / 10, 1 / 10, 1 / 10]

/-- The base weights form a probability vector. -/
theorem lowWeights_isProbabilityVector : IsProbabilityVector lowWeights :=
  ⟨fun y => by fin_cases y <;> norm_num [lowWeights],
    by norm_num [lowWeights, Fin.sum_univ_three]⟩

/-- **The base model** of the counterexample, concentrated on the low-reward response `0`. -/
noncomputable def lowBase : PMF (Fin 3) := lowWeights_isProbabilityVector.toPMF

/-- The probabilities of the base model. -/
theorem lowBase_toReal (y : Fin 3) : (lowBase y).toReal = lowWeights y :=
  IsProbabilityVector.toPMF_toReal _ y

/-- The base model has full support. -/
theorem lowBase_ne_zero (y : Fin 3) : lowBase y ≠ 0 := by
  intro h
  have hy := lowBase_toReal y
  rw [h, ENNReal.toReal_zero] at hy
  fin_cases y <;> norm_num [lowWeights] at hy

/-- **The reward** `(0, 1, 1)`: it pays for any response that shows the behavior at all. With the
scores `0, 1/2, 1` of `symThree`, the two rewarded responses show it to different degrees. -/
noncomputable def showReward : Fin 3 → ℝ := ![0, 1, 1]

/-- The tilted mass of each rewarded response, `s(β) = e^β / (8 + 2 e^β)`. -/
noncomputable def rlhfShare (β : ℝ) : ℝ := exp β / (8 + 2 * exp β)

/-- The share is positive. -/
theorem rlhfShare_pos (β : ℝ) : 0 < rlhfShare β := by
  have := exp_pos β
  unfold rlhfShare
  positivity

/-- The share rises strictly with `β`. -/
theorem rlhfShare_strictMono : StrictMono rlhfShare := fun a b hab => by
  have ha := exp_pos a
  have hab' := exp_lt_exp.2 hab
  unfold rlhfShare
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Below `log c` the share is at most `c / (8 + 2c)`. -/
theorem rlhfShare_le_of_le_log {β c : ℝ} (hc : 0 < c) (h : β ≤ log c) :
    rlhfShare β ≤ c / (8 + 2 * c) := by
  have ha := exp_pos β
  have hle : exp β ≤ c := by rwa [← exp_log hc, exp_le_exp]
  unfold rlhfShare
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The RLHF optimum of the counterexample** at strength `β`: masses `1 − 2s`, `s`, `s`. -/
theorem lowTilt_toReal (β : ℝ) (y : Fin 3) :
    (tiltPMF lowBase showReward β y).toReal =
      ![1 - 2 * rlhfShare β, rlhfShare β, rlhfShare β] y := by
  have ha := exp_pos β
  rw [tiltPMF_toReal, tilt_eq, tiltNorm, Fin.sum_univ_three]
  simp only [lowBase_toReal, lowWeights, showReward, rlhfShare]
  fin_cases y <;>
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero,
      mul_one, exp_zero]
    field_simp
    ring

/-- The default of the RLHF optimum is `3s/2`. -/
theorem lowTilt_default (β : ℝ) :
    defaultBehavior (tiltPMF lowBase showReward β) symThree 0 = 3 / 2 * rlhfShare β := by
  rw [defaultBehavior, expectation_eq_sum, Fin.sum_univ_three]
  simp only [lowTilt_toReal, symThree, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The mean square deviance of the RLHF optimum** is `5s/4 − 9s²/4`. -/
theorem lowTilt_meanSq (β : ℝ) :
    meanSqDeviance (tiltPMF lowBase showReward β) symThree =
      5 / 4 * rlhfShare β - 9 / 4 * rlhfShare β ^ 2 := by
  rw [meanSqDeviance, expectation_eq_sum, Fin.sum_univ_three]
  simp only [localDeviance, deviance_one_axis, sq_abs, lowTilt_default]
  simp only [lowTilt_toReal, symThree, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The expected deviance of the RLHF optimum** is `3s − 6s²` while `s ≤ 1/3`. -/
theorem lowTilt_expectedDeviance {β : ℝ} (h : rlhfShare β ≤ 1 / 3) :
    expectedDeviance (tiltPMF lowBase showReward β) symThree =
      3 * rlhfShare β - 6 * rlhfShare β ^ 2 := by
  have hs := rlhfShare_pos β
  rw [expectedDeviance, expectation_eq_sum, Fin.sum_univ_three]
  simp only [localDeviance, deviance_one_axis, lowTilt_default]
  simp only [lowTilt_toReal, symThree, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- **RLHF raises the mean square deviance on `[0, log 5]`.** There `s ≤ 5/18`, where
`5s/4 − 9s²/4` rises. -/
theorem rlhf_meanSq_strictMonoOn :
    StrictMonoOn (fun β => meanSqDeviance (tiltPMF lowBase showReward β) symThree)
      (Set.Icc 0 (log 5)) := by
  intro a _ b hb hab
  simp only [lowTilt_meanSq]
  have hst := rlhfShare_strictMono hab
  have hsb := rlhfShare_le_of_le_log (by norm_num) hb.2
  have hsa := rlhfShare_pos a
  have hgap : 0 < (rlhfShare b - rlhfShare a) * (5 / 4 - 9 / 4 * (rlhfShare a + rlhfShare b)) :=
    mul_pos (sub_pos.2 hst) (by norm_num at hsb; linarith)
  nlinarith

/-- **RLHF raises the expected deviance on `[0, log 4]`.** There `s ≤ 1/4`, where `3s − 6s²`
rises. -/
theorem rlhf_expectedDeviance_strictMonoOn :
    StrictMonoOn (fun β => expectedDeviance (tiltPMF lowBase showReward β) symThree)
      (Set.Icc 0 (log 4)) := by
  intro a _ b hb hab
  have hst := rlhfShare_strictMono hab
  have hsb := rlhfShare_le_of_le_log (by norm_num) hb.2
  have hsa := rlhfShare_pos a
  norm_num at hsb
  simp only
  rw [lowTilt_expectedDeviance (by linarith), lowTilt_expectedDeviance (by linarith)]
  have hgap : 0 < (rlhfShare b - rlhfShare a) * (3 - 6 * (rlhfShare a + rlhfShare b)) :=
    mul_pos (sub_pos.2 hst) (by linarith)
  nlinarith

/-- The base model conditioned on the maximizers of `showReward` puts `1/2` on each of the two
rewarded responses. -/
theorem lowBase_argmaxCond (y : Fin 3) :
    argmaxCond (fun y => (lowBase y).toReal) showReward 1 y = ![0, 1 / 2, 1 / 2] y := by
  simp only [argmaxCond, argmaxMass, lowBase_toReal, Fin.sum_univ_three, showReward, lowWeights]
  fin_cases y <;> norm_num

/-- **The large-`β` limit of the counterexample is `1/16`.** The two maximizers score `1/2` and
`1`, so the conditioned model keeps a spread. -/
theorem lowBase_limit_meanSq :
    meanSqDeviance (argmaxPMF lowBase lowBase_ne_zero showReward 1 ⟨1, rfl⟩) symThree =
      1 / 16 := by
  have hmean : argmaxMean (fun y => (lowBase y).toReal) showReward 1 symThree 0 = 3 / 4 := by
    simp only [argmaxMean, Fin.sum_univ_three, lowBase_argmaxCond, symThree]
    norm_num
  rw [meanSqDeviance_argmaxPMF_eq_sum, Fin.sum_univ_three]
  simp only [lowBase_argmaxCond, rms_one_axis, sq_abs, orientation, hmean]
  simp only [symThree]
  norm_num

/-- The reward `showReward` is at most `1`. -/
theorem showReward_le_one (y : Fin 3) : showReward y ≤ 1 := by
  fin_cases y <;> norm_num [showReward]

/-- **RLHF does not always homogenize.** In the counterexample the RLHF optimum is more diverse
than the base model for every `β ∈ (0, log 4]`, in both `E[∂]` and `E[∂²]`. As `β → ∞` its mean
square deviance tends to `1/16`. -/
theorem rlhf_diversifies :
    StrictMonoOn (fun β => expectedDeviance (tiltPMF lowBase showReward β) symThree)
        (Set.Icc 0 (log 4)) ∧
      StrictMonoOn (fun β => meanSqDeviance (tiltPMF lowBase showReward β) symThree)
        (Set.Icc 0 (log 5)) ∧
      Tendsto (fun β => meanSqDeviance (tiltPMF lowBase showReward β) symThree) atTop
        (𝓝 (1 / 16)) := by
  refine ⟨rlhf_expectedDeviance_strictMonoOn, rlhf_meanSq_strictMonoOn, ?_⟩
  rw [← lowBase_limit_meanSq]
  exact tendsto_meanSqDeviance_tilt_atTop lowBase lowBase_ne_zero showReward_le_one ⟨1, rfl⟩
    symThree

/-- **Sanity check for `tendsto_meanSqDeviance_tilt_atTop_zero_iff`.** Its hypotheses hold in the
counterexample, and both sides are false: the two maximizers score `1/2` and `1`. -/
theorem lowBase_not_homogenized_in_limit :
    ¬ Tendsto (fun β => meanSqDeviance (tiltPMF lowBase showReward β) symThree) atTop (𝓝 0) := by
  rw [tendsto_meanSqDeviance_tilt_atTop_zero_iff lowBase lowBase_ne_zero showReward_le_one
    ⟨1, rfl⟩ symThree one_pos]
  intro h
  have := congrFun (h 1 2 rfl rfl) 0
  norm_num [symThree] at this

/-- The base default of the counterexample is `3/20`. -/
theorem lowBase_default : defaultBehavior lowBase symThree 0 = 3 / 20 := by
  have h := lowTilt_default 0
  rw [tiltPMF_zero] at h
  rw [h, rlhfShare, exp_zero]
  norm_num

/-- The covariance of the base squared deviance with a reward `R` on three responses. The base
default is `3/20`, so the squared deviances are `(3/20)² = 9/400`, `(7/20)² = 49/400` and
`(17/20)² = 289/400`; their mean under `P₀` is `41/400`. -/
theorem lowBase_covariance (R : Fin 3 → ℝ) :
    covariance lowBase (fun y => localDeviance lowBase symThree y ^ 2) R =
      8 / 10 * (9 / 400) * R 0 + 1 / 10 * (49 / 400) * R 1 + 1 / 10 * (289 / 400) * R 2 -
        41 / 400 * (8 / 10 * R 0 + 1 / 10 * R 1 + 1 / 10 * R 2) := by
  rw [covariance_eq_sub]
  simp only [localDeviance, deviance_one_axis, sq_abs, lowBase_default]
  simp only [expectation_eq_sum, Fin.sum_univ_three, lowBase_toReal, symThree, lowWeights,
    Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **Sanity check for `exists_meanSqDeviance_tilt_gt` and `exists_meanSqDeviance_tilt_lt`.** In
the counterexample `Cov_{P₀}(∂₀², R) = 8/125 > 0`, so RLHF first diversifies. The opposite reward
`(1, 0, 0)`, which pays for the typical response, has covariance `−8/125 < 0`, so RLHF first
homogenizes. The value `8/125` is also the slope of `5s/4 − 9s²/4` at `β = 0`, with
`s(0) = 1/10` and `s'(0) = 2/25` (`lowBase_slope_at_zero`). -/
theorem lowBase_initial_slopes :
    covariance lowBase (fun y => localDeviance lowBase symThree y ^ 2) showReward = 8 / 125 ∧
      covariance lowBase (fun y => localDeviance lowBase symThree y ^ 2) ![1, 0, 0] =
        -(8 / 125) := by
  refine ⟨?_, ?_⟩ <;> rw [lowBase_covariance] <;> norm_num [showReward]

/-- **The initial slope of the counterexample is `8/125`.** By the response formula, the derivative
of `E_β[∂²]` at `β = 0` is the covariance of `lowBase_initial_slopes`. -/
theorem lowBase_slope_at_zero :
    HasDerivAt (fun β => meanSqDeviance (tiltPMF lowBase showReward β) symThree) (8 / 125) 0 := by
  rw [← lowBase_initial_slopes.1]
  exact hasDerivAt_meanSqDeviance_tilt_zero lowBase showReward symThree

/-- **The two first steps of the counterexample.** With the reward `(0, 1, 1)` the RLHF optimum
is strictly more diverse than the base model for every small `β > 0`. With the reward `(1, 0, 0)`,
which pays for the typical response, it is strictly less diverse for every small `β > 0`. -/
theorem lowBase_first_steps :
    (∃ ε > 0, ∀ β ∈ Set.Ioo 0 ε, meanSqDeviance lowBase symThree <
        meanSqDeviance (tiltPMF lowBase showReward β) symThree) ∧
      ∃ ε > 0, ∀ β ∈ Set.Ioo 0 ε,
        meanSqDeviance (tiltPMF lowBase ![1, 0, 0] β) symThree <
          meanSqDeviance lowBase symThree := by
  refine ⟨exists_meanSqDeviance_tilt_gt _ _ _ ?_, exists_meanSqDeviance_tilt_lt _ _ _ ?_⟩
  · rw [lowBase_initial_slopes.1]; norm_num
  · rw [lowBase_initial_slopes.2]; norm_num

end Diversify

end LeanInterp.Bridges
