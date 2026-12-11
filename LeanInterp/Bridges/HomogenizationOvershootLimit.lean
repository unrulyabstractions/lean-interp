import LeanInterp.Bridges.HomogenizationOvershootMoments
import LeanInterp.Bridges.HomogenizationRLHF

/-!
# Bridge: the large-`β` limit of xeno-reproduction (Rios-Sialer, Appendix A)

Reweight a base model `P₀` with full support by `exp(β r)`, where `r` is the stray reward of
Eq. A.7. As `β → ∞` the reweighted model `P_β` concentrates on the set `M` of responses of
maximal stray reward `r_max`. The tilt at strength `β` is the RLHF optimum at regularization
`1/β`, so we reuse the limits of `Bridges/HomogenizationRLHF.lean` at `β → 0⁺` and compose with
`β ↦ 1/β`.

* `tendsto_tilt_atTop`: `P_β` tends to `P₀` conditioned on `M` (`argmaxPMF`).
* `tendsto_meanSqDeviance_xeno_atTop`: `E_β[∂_β²]` tends to `r_max² − ρ_s(P₀|M)²`. By the
  parallel-axis identity this is the mean square deviance of `P₀|M` from its own default, the
  spread of the behavior vectors within `M` (`meanSqDeviance_argmaxPMF`).
* `xeno_limit_meanSq_eq_zero_iff`: the limit is `0` exactly when all responses in `M` share one
  behavior vector. The same holds for `E_β[∂_β]` (`tendsto_expectedDeviance_xeno_atTop`,
  `xeno_limit_expectedDeviance_eq_zero_iff`).
* Sanity instances: the symmetric example `symThree` has two maximizers with scores `0` and `1`,
  and the limit is `1/4 > 0` (`symThree_limit`). The binary example `baseTenth` has one
  maximizer, and both limits are `0` (`tenth_limit`).
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-! ### The reweighted model concentrates on the maximizers -/

section Concentrate

omit [Fintype Y] in
/-- A `PMF` with full support has positive real probabilities. -/
theorem pmf_toReal_pos {P : PMF Y} (hP : ∀ y, P y ≠ 0) (y : Y) : 0 < (P y).toReal :=
  ENNReal.toReal_pos (hP y) (P.apply_ne_top y)

/-- The tilt at strength `t` is the Gibbs `PMF` at regularization `1/t`. -/
theorem tiltPMF_eq_gibbsPMF (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ) (t : ℝ) :
    tiltPMF P r t = gibbsPMF (isProbabilityVector_pmf P) (pmf_toReal_pos hP) r t⁻¹ :=
  rfl

/-- **The tilt concentrates on the maximizers.** For a positive base vector `P` and a reward `r`
with maximum `M`, the tilt `P e^{t r} / Z` tends, as `t → ∞`, to `P` conditioned on the set
`{r = M}`. -/
theorem tendsto_tilt_atTop {P : Y → ℝ} (hpos : ∀ y, 0 < P y) {r : Y → ℝ} {M : ℝ}
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (y : Y) :
    Tendsto (fun t => tilt P r t y) atTop (𝓝 (argmaxCond P r M y)) :=
  (tendsto_gibbsPolicy_argmax hpos hM hA y).comp tendsto_inv_atTop_nhdsGT_zero

/-- **The base model conditioned on the maximizers**, `P₀(· | M)` with `M = {r = r_max}`, as a
`PMF`. -/
noncomputable def argmaxPMF (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ) (M : ℝ)
    (hA : ∃ y, r y = M) : PMF Y :=
  (show IsProbabilityVector (argmaxCond (fun y => (P y).toReal) r M) from
    ⟨argmaxCond_nonneg (pmf_toReal_pos hP) hA,
      sum_argmaxCond (pmf_toReal_pos hP) hA⟩).toPMF

/-- The probabilities of the conditioned model. -/
theorem argmaxPMF_toReal (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ) (M : ℝ)
    (hA : ∃ y, r y = M) (y : Y) :
    (argmaxPMF P hP r M hA y).toReal = argmaxCond (fun y => (P y).toReal) r M y :=
  IsProbabilityVector.toPMF_toReal _ y

/-- **`P_β → P₀(· | M)`**: each probability of the reweighted model tends to that of the base
model conditioned on the maximizers of the reward. -/
theorem tendsto_tiltPMF_atTop (P : PMF Y) (hP : ∀ y, P y ≠ 0) {r : Y → ℝ} {M : ℝ}
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (y : Y) :
    Tendsto (fun t => (tiltPMF P r t y).toReal) atTop (𝓝 (argmaxPMF P hP r M hA y).toReal) := by
  rw [argmaxPMF_toReal]
  simp only [tiltPMF_toReal]
  exact tendsto_tilt_atTop (pmf_toReal_pos hP) hM hA y

/-- The default behavior of the conditioned model is the argmax mean of `HomogenizationRLHF`. -/
theorem defaultBehavior_argmaxPMF (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ) (M : ℝ)
    (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    defaultBehavior (argmaxPMF P hP r M hA) B = argmaxMean (fun y => (P y).toReal) r M B := by
  funext i
  simp only [defaultBehavior, expectation_eq_sum, argmaxPMF_toReal, argmaxMean]

end Concentrate

/-! ### The limits of the two deviance statistics -/

section Limits

/-- The mean square deviance of the conditioned model, written as a sum. -/
theorem meanSqDeviance_argmaxPMF_eq_sum (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ) (M : ℝ)
    (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    meanSqDeviance (argmaxPMF P hP r M hA) B =
      ∑ y, argmaxCond (fun y => (P y).toReal) r M y *
        rms (orientation B (argmaxMean (fun y => (P y).toReal) r M B) y) ^ 2 := by
  simp only [meanSqDeviance, expectation_eq_sum, argmaxPMF_toReal, localDeviance, deviance,
    defaultBehavior_argmaxPMF]

/-- The expected deviance of the conditioned model, written as a sum. -/
theorem expectedDeviance_argmaxPMF_eq_sum (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ) (M : ℝ)
    (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    expectedDeviance (argmaxPMF P hP r M hA) B =
      ∑ y, argmaxCond (fun y => (P y).toReal) r M y *
        rms (orientation B (argmaxMean (fun y => (P y).toReal) r M B) y) := by
  simp only [expectedDeviance, expectation_eq_sum, argmaxPMF_toReal, localDeviance, deviance,
    defaultBehavior_argmaxPMF]

/-- **The mean square deviance tends to that of the conditioned model.** For any reward `r` with
maximum `M`, `E_t[∂_t²]` under the tilt tends to `E[∂²]` under `P₀(· | M)`. -/
theorem tendsto_meanSqDeviance_tilt_atTop (P : PMF Y) (hP : ∀ y, P y ≠ 0) {r : Y → ℝ} {M : ℝ}
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    Tendsto (fun t => meanSqDeviance (tiltPMF P r t) B) atTop
      (𝓝 (meanSqDeviance (argmaxPMF P hP r M hA) B)) := by
  have hpos := pmf_toReal_pos hP
  have hd : Tendsto (fun t => defaultBehavior (tiltPMF P r t) B) atTop
      (𝓝 (argmaxMean (fun y => (P y).toReal) r M B)) :=
    (tendsto_defaultBehavior_gibbs (isProbabilityVector_pmf P) hpos hM hA B).comp
      tendsto_inv_atTop_nhdsGT_zero
  rw [meanSqDeviance_argmaxPMF_eq_sum]
  simp only [meanSqDeviance, expectation_tiltPMF, localDeviance, deviance]
  refine tendsto_finsetSum _ fun y _ => (tendsto_tilt_atTop hpos hM hA y).mul ?_
  have hv : Tendsto (fun t => orientation B (defaultBehavior (tiltPMF P r t) B) y) atTop
      (𝓝 (orientation B (argmaxMean (fun y => (P y).toReal) r M B) y)) :=
    tendsto_pi_nhds.2 fun i => tendsto_const_nhds.sub ((tendsto_pi_nhds.1 hd) i)
  have hc : Continuous fun v : Fin n → ℝ => rms v ^ 2 := by unfold rms; fun_prop
  exact (hc.tendsto _).comp hv

/-- **The expected deviance tends to that of the conditioned model.** For any reward `r` with
maximum `M`, `E_t[∂_t]` under the tilt tends to `E[∂]` under `P₀(· | M)`. -/
theorem tendsto_expectedDeviance_tilt_atTop (P : PMF Y) (hP : ∀ y, P y ≠ 0) {r : Y → ℝ}
    {M : ℝ} (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    Tendsto (fun t => expectedDeviance (tiltPMF P r t) B) atTop
      (𝓝 (expectedDeviance (argmaxPMF P hP r M hA) B)) := by
  rw [expectedDeviance_argmaxPMF_eq_sum]
  exact (tendsto_expectedDeviance_gibbs (isProbabilityVector_pmf P) (pmf_toReal_pos hP) hM hA
    B).comp tendsto_inv_atTop_nhdsGT_zero

/-- **The limit is the spread within the maximizers.** Take the stray reward `r` with maximum
`r_max`. The mean square deviance of `P₀(· | M)` from its own default is
`r_max² − ρ_s(P₀(· | M))²`: on `M` every response has stray reward `r_max`, and the parallel-axis
identity `meanSq_reoriented_eq` subtracts the squared disruption. -/
theorem meanSqDeviance_argmaxPMF (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {M : ℝ} (hA : ∃ y, localDeviance P B y = M) :
    meanSqDeviance (argmaxPMF P hP (localDeviance P B) M hA) B =
      M ^ 2 - disruptionScore P (argmaxPMF P hP (localDeviance P B) M hA) B ^ 2 := by
  rw [meanSqDeviance, meanSq_reoriented_eq P _ B]
  congr 1
  have hterm : ∀ y, argmaxCond (fun y => (P y).toReal) (localDeviance P B) M y *
      localDeviance P B y ^ 2 =
        argmaxCond (fun y => (P y).toReal) (localDeviance P B) M y * M ^ 2 := fun y => by
    by_cases h : localDeviance P B y = M
    · rw [h]
    · rw [argmaxCond_eq_zero h, zero_mul, zero_mul]
  simp only [expectation_eq_sum, argmaxPMF_toReal, hterm, ← sum_mul,
    sum_argmaxCond (pmf_toReal_pos hP) hA, one_mul]

/-- **Result 3: the large-`β` limit of the mean square deviance.** Let `P₀` have full support and
let `r_max = M` be the largest stray reward. As `β → ∞`, `E_β[∂_β²]` tends to
`M² − ρ_s(P₀(· | M))²`. -/
theorem tendsto_meanSqDeviance_xeno_atTop (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {M : ℝ} (hM : ∀ y, localDeviance P B y ≤ M)
    (hA : ∃ y, localDeviance P B y = M) :
    Tendsto (fun β => meanSqDeviance (tiltPMF P (localDeviance P B) β) B) atTop
      (𝓝 (M ^ 2 - disruptionScore P (argmaxPMF P hP (localDeviance P B) M hA) B ^ 2)) := by
  rw [← meanSqDeviance_argmaxPMF P hP B hA]
  exact tendsto_meanSqDeviance_tilt_atTop P hP hM hA B

/-- The mean square limit is zero exactly when the expected-deviance limit is: both are sums of
nonnegative terms that vanish together. -/
theorem meanSqDeviance_argmaxPMF_eq_zero_iff (P : PMF Y) (hP : ∀ y, P y ≠ 0) (r : Y → ℝ)
    (M : ℝ) (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    meanSqDeviance (argmaxPMF P hP r M hA) B = 0 ↔
      expectedDeviance (argmaxPMF P hP r M hA) B = 0 := by
  have hpos := pmf_toReal_pos hP
  rw [meanSqDeviance_argmaxPMF_eq_sum, expectedDeviance_argmaxPMF_eq_sum,
    sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (argmaxCond_nonneg hpos hA y) (sq_nonneg _),
    sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (argmaxCond_nonneg hpos hA y) (rms_nonneg _)]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  simp only [mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]

/-- **Result 3 for the expected deviance.** As `β → ∞`, `E_β[∂_β]` tends to the expected
deviance of `P₀(· | M)` from its own default. -/
theorem tendsto_expectedDeviance_xeno_atTop (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {M : ℝ} (hM : ∀ y, localDeviance P B y ≤ M)
    (hA : ∃ y, localDeviance P B y = M) :
    Tendsto (fun β => expectedDeviance (tiltPMF P (localDeviance P B) β) B) atTop
      (𝓝 (expectedDeviance (argmaxPMF P hP (localDeviance P B) M hA) B)) :=
  tendsto_expectedDeviance_tilt_atTop P hP hM hA B

/-- **When the expected deviance vanishes in the limit.** The limit of `E_β[∂_β]` is `0` exactly
when all responses of maximal stray reward share one behavior vector (at least one axis). -/
theorem xeno_limit_expectedDeviance_eq_zero_iff (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) (hn : 0 < n) {M : ℝ}
    (hA : ∃ y, localDeviance P B y = M) :
    expectedDeviance (argmaxPMF P hP (localDeviance P B) M hA) B = 0 ↔
      ∀ y z, localDeviance P B y = M → localDeviance P B z = M → B.score y = B.score z := by
  rw [expectedDeviance_argmaxPMF_eq_sum]
  exact limit_expectedDeviance_eq_zero_iff (pmf_toReal_pos hP) hA hn B

/-- **When overshoot ends in homogenization.** The limit `r_max² − ρ_s(P₀(· | M))²` of
`E_β[∂_β²]` is `0` exactly when all responses of maximal stray reward share one behavior vector
(at least one axis). -/
theorem xeno_limit_meanSq_eq_zero_iff (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) (hn : 0 < n) {M : ℝ}
    (hA : ∃ y, localDeviance P B y = M) :
    M ^ 2 - disruptionScore P (argmaxPMF P hP (localDeviance P B) M hA) B ^ 2 = 0 ↔
      ∀ y z, localDeviance P B y = M → localDeviance P B z = M → B.score y = B.score z := by
  rw [← meanSqDeviance_argmaxPMF P hP B hA, meanSqDeviance_argmaxPMF_eq_zero_iff]
  exact xeno_limit_expectedDeviance_eq_zero_iff P hP B hn hA

end Limits

/-! ### Sanity instances -/

section Sanity

/-- Every response of the uniform base model has positive probability. -/
theorem uniformThree_ne_zero (y : Fin 3) : uniformResponses (Fin 3) y ≠ 0 := by
  intro h
  have := uniformThree_toReal y
  rw [h] at this
  norm_num at this

/-- **Sanity check for Result 3, two maximizers.** In the symmetric example the largest stray
reward is `1/2`, attained by the responses scoring `0` and `1`. The hypotheses of
`tendsto_meanSqDeviance_xeno_atTop` hold. The two maximizers have distinct behavior vectors, so
the limit is not `0`. It equals `1/4`. -/
theorem symThree_limit :
    (∀ y, localDeviance (uniformResponses (Fin 3)) symThree y ≤ 1 / 2) ∧
      (∃ y, localDeviance (uniformResponses (Fin 3)) symThree y = 1 / 2) ∧
      Tendsto (fun β => meanSqDeviance (symTilt β) symThree) atTop (𝓝 (1 / 4)) ∧
      ¬ ∀ y z, localDeviance (uniformResponses (Fin 3)) symThree y = 1 / 2 →
        localDeviance (uniformResponses (Fin 3)) symThree z = 1 / 2 →
          symThree.score y = symThree.score z := by
  have hM : ∀ y, localDeviance (uniformResponses (Fin 3)) symThree y ≤ 1 / 2 := fun y => by
    rw [symThree_stray]; fin_cases y <;> norm_num
  have hA : ∃ y, localDeviance (uniformResponses (Fin 3)) symThree y = 1 / 2 :=
    ⟨0, by rw [symThree_stray]; norm_num⟩
  have hlim := tendsto_meanSqDeviance_xeno_atTop _ uniformThree_ne_zero symThree hM hA
  have hne : ¬ ∀ y z, localDeviance (uniformResponses (Fin 3)) symThree y = 1 / 2 →
      localDeviance (uniformResponses (Fin 3)) symThree z = 1 / 2 →
        symThree.score y = symThree.score z := by
    intro h
    have h02 := congrFun (h 0 2 (by rw [symThree_stray]; norm_num)
      (by rw [symThree_stray]; norm_num)) 0
    norm_num [symThree] at h02
  have hval : (1 / 2 : ℝ) ^ 2 - disruptionScore (uniformResponses (Fin 3))
      (argmaxPMF _ uniformThree_ne_zero _ _ hA) symThree ^ 2 = 1 / 4 := by
    have hclosed : Tendsto (fun β => meanSqDeviance (symTilt β) symThree) atTop (𝓝 (1 / 4)) := by
      simp only [symTilt_meanSq]
      have hE : Tendsto (fun β : ℝ => exp (β / 2)) atTop atTop :=
        tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
      have hfrac := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 / 4 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right _ 1 (hE.const_mul_atTop (by norm_num : (0 : ℝ) < 2))))
      rw [sub_zero] at hfrac
      refine hfrac.congr fun β => ?_
      have ha := exp_pos (β / 2)
      field_simp
      ring
    exact tendsto_nhds_unique hlim hclosed
  refine ⟨hM, hA, ?_, hne⟩
  rw [← hval]
  exact hlim

/-- **Sanity check for Result 3, one maximizer.** In the binary example `baseTenth` the largest
stray reward `9/10` is attained only by the response `true`. The hypotheses of
`tendsto_meanSqDeviance_xeno_atTop` hold, the maximizers share one behavior vector, and both
limits are `0`. -/
theorem tenth_limit :
    let r := localDeviance baseTenth evenSplit
    ∃ hA : ∃ y, r y = 9 / 10, (∀ y, r y ≤ 9 / 10) ∧
      (9 / 10 : ℝ) ^ 2 - disruptionScore baseTenth (argmaxPMF baseTenth baseTenth_ne_zero r _ hA)
        evenSplit ^ 2 = 0 ∧
      expectedDeviance (argmaxPMF baseTenth baseTenth_ne_zero r _ hA) evenSplit = 0 := by
  intro r
  have hA : ∃ y, r y = 9 / 10 := ⟨true, by simp [r, baseTenth_localDeviance]⟩
  have hM : ∀ y, r y ≤ 9 / 10 := fun y => by
    cases y <;> norm_num [r, baseTenth_localDeviance]
  have hone : ∀ y z, r y = 9 / 10 → r z = 9 / 10 → evenSplit.score y = evenSplit.score z := by
    intro y z hy hz
    have htrue : ∀ w, r w = 9 / 10 → w = true := fun w hw => by
      cases w
      · norm_num [r, baseTenth_localDeviance] at hw
      · rfl
    rw [htrue y hy, htrue z hz]
  exact ⟨hA, hM, (xeno_limit_meanSq_eq_zero_iff baseTenth baseTenth_ne_zero evenSplit
      one_pos hA).2 hone,
    (xeno_limit_expectedDeviance_eq_zero_iff baseTenth baseTenth_ne_zero evenSplit
      one_pos hA).2 hone⟩

end Sanity

end LeanInterp.Bridges
