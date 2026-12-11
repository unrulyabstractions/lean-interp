import LeanInterp.Homogenization.Examples
import LeanInterp.RLForLLM.Gibbs

/-!
# Bridge: KL-regularized RLHF and homogenization (Rios-Sialer, Sections 5 and 8)

Section 8 says "alignment is diversity management": some alignment is homogenization on purpose,
and "the literature already documents mode collapse following post-training". We state exactly
when KL-regularized RLHF homogenizes. Homogenization has two symptoms. The profile entropy
tends to `0` (Eq. 14). The mean and the variance of the deviance tend to `0` (Eqs. 15 and 16).
In this file `β` is the regularization strength, not the behavior distribution `β_x` of Eq. 4.
`𝓝[>] 0` means `β → 0` from above. `hpos` asks that the reference give every response positive
probability.

The RLHF optimum is the Gibbs policy `π*_β(y) ∝ π_ref(y) exp(r(y) / β)` of `RLForLLM.Gibbs`. As
the regularization strength `β` tends to `0` from above it concentrates on the responses of
maximal reward.

* `tendsto_gibbsPolicy_argmax`: `π*_β` tends to the reference distribution conditioned on the
  argmax set `A = {y | r(y) = max r}`.
* `tendsto_expectedDeviance_gibbs`: the expected deviance (measured from the moving default
  behavior of `π*_β`) tends to the average, under the reference
  restricted to `A`, of the deviance of each response from `m`, where `m` is the mean of `B`
  on `A`.
* `limit_expectedDeviance_eq_zero_iff`: that limit is zero **exactly when `B` is constant on
  the argmax set**. Then Eqs. 15 and 16 hold in the limit (`gibbs_homogenizes`).
In `HomogenizationRLHFEntropy.lean`:

* `tendsto_profileEntropy_gibbs`, `profileEntropy_eq_zero_iff`: Eq. 14 holds in the limit exactly
  when the limit default behavior has one nonzero axis.
* `expectedDeviance_gibbs_eq_zero_iff`: for every fixed `β > 0`, `E[∂] = 0` exactly when `B` is
  constant on all responses. So RLHF with a KL penalty never fully homogenizes. Only the limit
  does.
* `entropy_not_monotone_in_beta`: **counterexample.** The entropy of `π*_β` is not monotone in
  `β` when the reference is not uniform. "Entropy falls as `β` falls" is false in general; only
  its limit is controlled (`tendsto_shannonEntropy_gibbs`).

The results hold for the exact optimum of the KL-regularized objective. Trained models only
approximate it.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y]

/-! ### The limit of the Gibbs policy -/

/-- The reference mass of the argmax set, `S = ∑_{r(y) = M} π_ref(y)`. -/
noncomputable def argmaxMass (ref r : Y → ℝ) (M : ℝ) : ℝ := ∑ y, if r y = M then ref y else 0

/-- **The reference conditioned on its argmax set**: `π_ref(y) / π_ref(A)` on `A = {r = M}` and
`0` elsewhere. It is the limit of the Gibbs policy as `β → 0+`. -/
noncomputable def argmaxCond (ref r : Y → ℝ) (M : ℝ) (y : Y) : ℝ :=
  (if r y = M then ref y else 0) / argmaxMass ref r M

/-- The Gibbs policy, with the maximal reward `M` factored out of every exponent. -/
theorem gibbsPolicy_shifted (ref r : Y → ℝ) (M β : ℝ) (y : Y) :
    gibbsPolicy ref r β y =
      ref y * exp ((r y - M) / β) / ∑ z, ref z * exp ((r z - M) / β) := by
  have hc : ∀ z, exp (r z / β) = exp ((r z - M) / β) * exp (M / β) := fun z => by
    rw [← exp_add]; congr 1; ring
  have hpos := exp_pos (M / β)
  unfold gibbsPolicy partitionFunction
  simp only [hc]
  rw [show ∑ z, ref z * (exp ((r z - M) / β) * exp (M / β)) =
      (∑ z, ref z * exp ((r z - M) / β)) * exp (M / β) by
        rw [sum_mul]; exact sum_congr rfl fun z _ => by ring,
    show ref y * (exp ((r y - M) / β) * exp (M / β)) =
      (ref y * exp ((r y - M) / β)) * exp (M / β) by ring]
  exact mul_div_mul_right _ _ hpos.ne'

omit [Fintype Y] in
/-- As `β → 0+`, the factor `exp ((r(y) - M) / β)` tends to `1` on the argmax set and to `0` off
it, when `M` bounds the reward. -/
theorem tendsto_exp_shifted {r : Y → ℝ} {M : ℝ} (hM : ∀ y, r y ≤ M) (y : Y) :
    Tendsto (fun β : ℝ => exp ((r y - M) / β)) (𝓝[>] 0) (𝓝 (if r y = M then 1 else 0)) := by
  by_cases h : r y = M
  · simp [h]
  · have hlt : r y - M < 0 := sub_neg.2 (lt_of_le_of_ne (hM y) h)
    have h1 : Tendsto (fun β : ℝ => (r y - M) * β⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hlt
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa [h, div_eq_mul_inv, Function.comp_def] using h2

/-- The argmax set has positive reference mass when the reference is positive and the set is nonempty. -/
theorem argmaxMass_pos {ref : Y → ℝ} (hpos : ∀ y, 0 < ref y) {r : Y → ℝ} {M : ℝ}
    (hA : ∃ y, r y = M) : 0 < argmaxMass ref r M := by
  obtain ⟨y0, hy0⟩ := hA
  unfold argmaxMass
  refine sum_pos' (fun y _ => ?_) ⟨y0, mem_univ _, ?_⟩
  · split_ifs
    exacts [(hpos y).le, le_rfl]
  · simp [hy0, hpos y0]

/-- **The Gibbs policy concentrates on the argmax set.** For each response `y`, `π*_β(y)` tends,
as `β → 0+`, to the reference mass of `y` conditioned on the argmax set of `r`. -/
theorem tendsto_gibbsPolicy_argmax {ref : Y → ℝ} (hpos : ∀ y, 0 < ref y) {r : Y → ℝ} {M : ℝ}
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (y : Y) :
    Tendsto (fun β : ℝ => gibbsPolicy ref r β y) (𝓝[>] 0) (𝓝 (argmaxCond ref r M y)) := by
  have hnum : Tendsto (fun β : ℝ => ref y * exp ((r y - M) / β)) (𝓝[>] 0)
      (𝓝 (if r y = M then ref y else 0)) := by
    have := (tendsto_exp_shifted hM y).const_mul (ref y)
    by_cases h : r y = M
    · simp [h]
    · simpa [h] using this
  have hden : Tendsto (fun β : ℝ => ∑ z, ref z * exp ((r z - M) / β)) (𝓝[>] 0)
      (𝓝 (argmaxMass ref r M)) := by
    refine tendsto_finsetSum _ fun z _ => ?_
    have := (tendsto_exp_shifted hM z).const_mul (ref z)
    by_cases h : r z = M
    · simp [h]
    · simpa [h] using this
  have := hnum.div hden (argmaxMass_pos hpos hA).ne'
  refine this.congr fun β => ?_
  rw [gibbsPolicy_shifted ref r M β y]
  rfl

/-- The conditioned reference is a distribution. -/
theorem sum_argmaxCond {ref : Y → ℝ} (hpos : ∀ y, 0 < ref y) {r : Y → ℝ} {M : ℝ}
    (hA : ∃ y, r y = M) : ∑ y, argmaxCond ref r M y = 1 := by
  unfold argmaxCond
  rw [← sum_div]
  exact div_self (argmaxMass_pos hpos hA).ne'

/-- The conditioned reference is nonnegative. -/
theorem argmaxCond_nonneg {ref : Y → ℝ} (hpos : ∀ y, 0 < ref y) {r : Y → ℝ} {M : ℝ}
    (hA : ∃ y, r y = M) (y : Y) : 0 ≤ argmaxCond ref r M y := by
  unfold argmaxCond
  refine div_nonneg ?_ (argmaxMass_pos hpos hA).le
  split_ifs
  exacts [(hpos y).le, le_rfl]

/-- The conditioned reference gives no mass to a response outside the argmax set. -/
theorem argmaxCond_eq_zero {ref r : Y → ℝ} {M : ℝ} {y : Y} (h : r y ≠ M) :
    argmaxCond ref r M y = 0 := by
  simp [argmaxCond, h]

/-- The conditioned reference gives positive mass to each response of the argmax set. -/
theorem argmaxCond_pos {ref : Y → ℝ} (hpos : ∀ y, 0 < ref y) {r : Y → ℝ} {M : ℝ}
    (hA : ∃ y, r y = M) {y : Y} (h : r y = M) : 0 < argmaxCond ref r M y := by
  simp only [argmaxCond, h, ite_true]
  exact div_pos (hpos y) (argmaxMass_pos hpos hA)

/-- **The default behavior of the limit policy**: the mean of axis `i` over the argmax set,
weighted by the conditioned reference. -/
noncomputable def argmaxMean {n : ℕ} (ref r : Y → ℝ) (M : ℝ) (B : BehaviorCharacterization Y n)
    (i : Fin n) : ℝ := ∑ y, argmaxCond ref r M y * B.score y i

/-! ### The Gibbs policy as a `PMF`, and the symptoms -/

/-- The Gibbs policy `π*_β` as a `PMF` on responses (for a positive reference). -/
noncomputable def gibbsPMF {ref : Y → ℝ} (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) (r : Y → ℝ) (β : ℝ) : PMF Y :=
  (gibbsPolicy_isProbabilityVector r β href hpos).toPMF

/-- An expectation under the Gibbs `PMF` is the sum against the Gibbs policy. -/
theorem expectation_gibbsPMF {ref : Y → ℝ} (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) (r : Y → ℝ) (β : ℝ) (f : Y → ℝ) :
    expectation (gibbsPMF href hpos r β) f = ∑ y, gibbsPolicy ref r β y * f y := by
  rw [expectation_eq_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [gibbsPMF, IsProbabilityVector.toPMF_toReal]

section Symptoms

variable {n : ℕ} {ref : Y → ℝ} {r : Y → ℝ} {M : ℝ}

/-- **The default behavior of `π*_β` tends to the argmax mean** as `β → 0+`. -/
theorem tendsto_defaultBehavior_gibbs (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    Tendsto (fun β : ℝ => defaultBehavior (gibbsPMF href hpos r β) B) (𝓝[>] 0)
      (𝓝 (argmaxMean ref r M B)) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  simp only [defaultBehavior, expectation_gibbsPMF]
  exact tendsto_finsetSum _ fun y _ =>
    (tendsto_gibbsPolicy_argmax hpos hM hA y).mul_const _

/-- **The limit of the expected deviance** (Eq. 15). Measured from the moving default behavior of
`π*_β`, `E[∂]` tends to `∑_y π_A(y) · ∂(B(y) | m)`, where `m` is the argmax mean of `B`. -/
theorem tendsto_expectedDeviance_gibbs (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n) :
    Tendsto (fun β : ℝ => expectedDeviance (gibbsPMF href hpos r β) B) (𝓝[>] 0)
      (𝓝 (∑ y, argmaxCond ref r M y * rms (orientation B (argmaxMean ref r M B) y))) := by
  have hd := tendsto_defaultBehavior_gibbs href hpos hM hA B
  simp only [expectedDeviance, expectation_gibbsPMF, localDeviance, deviance]
  refine tendsto_finsetSum _ fun y _ => ?_
  refine (tendsto_gibbsPolicy_argmax hpos hM hA y).mul ?_
  have hv : Tendsto (fun β : ℝ => orientation B (defaultBehavior (gibbsPMF href hpos r β) B) y)
      (𝓝[>] 0) (𝓝 (orientation B (argmaxMean ref r M B) y)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    exact tendsto_const_nhds.sub ((tendsto_pi_nhds.1 hd) i)
  have hc : Continuous (rms (n := n)) := by unfold rms; fun_prop
  exact (hc.tendsto _).comp hv

/-- On the argmax set the argmax mean is the common score, if `B` is constant there. -/
theorem argmaxMean_eq_of_const (hpos : ∀ y, 0 < ref y) (hA : ∃ y, r y = M)
    (B : BehaviorCharacterization Y n) {b : Fin n → ℝ}
    (hb : ∀ y, r y = M → B.score y = b) : argmaxMean ref r M B = b := by
  funext i
  have h1 : ∀ y, argmaxCond ref r M y * B.score y i = argmaxCond ref r M y * b i := fun y => by
    by_cases h : r y = M
    · rw [hb y h]
    · rw [argmaxCond_eq_zero h]; ring
  simp only [argmaxMean, h1, ← sum_mul, sum_argmaxCond hpos hA, one_mul]

/-- **Exactly when the expected deviance vanishes in the limit.** The limit of `E[∂]` is zero if
and only if `B` is constant on the argmax set of the reward. -/
theorem limit_expectedDeviance_eq_zero_iff (hpos : ∀ y, 0 < ref y) (hA : ∃ y, r y = M)
    (hn : 0 < n) (B : BehaviorCharacterization Y n) :
    ∑ y, argmaxCond ref r M y * rms (orientation B (argmaxMean ref r M B) y) = 0 ↔
      ∀ y z, r y = M → r z = M → B.score y = B.score z := by
  have hnn : ∀ y, 0 ≤ argmaxCond ref r M y * rms (orientation B (argmaxMean ref r M B) y) :=
    fun y => mul_nonneg (argmaxCond_nonneg hpos hA y) (rms_nonneg _)
  rw [sum_eq_zero_iff_of_nonneg fun y _ => hnn y]
  constructor
  · intro h y z hy hz
    have key : ∀ w, r w = M → B.score w = argmaxMean ref r M B := fun w hw => by
      have := h w (mem_univ w)
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (argmaxCond_pos hpos hA hw).ne'
      · have := (rms_eq_zero_iff hn _).1 h0
        funext i
        have := congrFun this i
        simp only [orientation, Pi.zero_apply, sub_eq_zero] at this
        exact this
    rw [key y hy, key z hz]
  · intro h y _
    by_cases hy : r y = M
    · obtain ⟨y0, hy0⟩ := hA
      have hc : argmaxMean ref r M B = B.score y0 :=
        argmaxMean_eq_of_const hpos ⟨y0, hy0⟩ B fun w hw => h w y0 hw hy0
      have : orientation B (argmaxMean ref r M B) y = 0 := by
        funext i; simp [orientation, hc, h y y0 hy hy0]
      simp [this, rms]
    · simp [argmaxCond_eq_zero hy]

/-- **When KL-regularized RLHF homogenizes** (Eqs. 15 and 16). Let `B` be constant, equal to `b`,
on the argmax set of the reward. Then as `β → 0+`, the default behavior of the Gibbs optimum
tends to `b`, the expected deviance tends to `0` (Eq. 15) and the variance of the deviance tends
to `0` (Eq. 16). -/
theorem gibbs_homogenizes (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (hn : 0 < n) (B : BehaviorCharacterization Y n)
    {b : Fin n → ℝ} (hb : ∀ y, r y = M → B.score y = b) :
    Tendsto (fun β : ℝ => defaultBehavior (gibbsPMF href hpos r β) B) (𝓝[>] 0) (𝓝 b) ∧
    Tendsto (fun β : ℝ => expectedDeviance (gibbsPMF href hpos r β) B) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β : ℝ => devianceVariance (gibbsPMF href hpos r β) B) (𝓝[>] 0) (𝓝 0) := by
  have hm := argmaxMean_eq_of_const hpos hA B hb
  have h1 := tendsto_defaultBehavior_gibbs href hpos hM hA B
  have h2 := tendsto_expectedDeviance_gibbs href hpos hM hA B
  have hconst : ∀ y z, r y = M → r z = M → B.score y = B.score z :=
    fun y z hy hz => by rw [hb y hy, hb z hz]
  rw [(limit_expectedDeviance_eq_zero_iff hpos hA hn B).2 hconst] at h2
  rw [hm] at h1
  exact ⟨h1, h2, tendsto_devianceVariance_of_tendsto_expectedDeviance
    (fun β : ℝ => gibbsPMF href hpos r β) B h2⟩

end Symptoms

end LeanInterp.Bridges
