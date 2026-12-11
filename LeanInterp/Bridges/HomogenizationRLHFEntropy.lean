import LeanInterp.Bridges.HomogenizationRLHF

/-!
# Bridge: RLHF and homogenization, entropies and sanity instances

Continues `HomogenizationRLHF.lean`.

* `expectedDeviance_gibbs_eq_zero_iff`: for a positive reference, the Gibbs optimum at any fixed
  `β` has `E[∂] = 0` exactly when `B` is constant on all responses.
* `tendsto_profileEntropy_gibbs`, `profileEntropy_eq_zero_iff`: Eq. 14 in the limit.
* `tendsto_shannonEntropy_gibbs`, `shannonEntropy_limit_unique_argmax`: the entropy of the policy
  itself (the diversity of strings, not of axes) tends to the entropy of the conditioned
  reference, which is `0` for a unique best response.
* `entropy_not_monotone_in_beta`: counterexample to "entropy falls as `β` falls".
* `toy_homogenizes`: a three-response instance that meets every hypothesis.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y] {n : ℕ} {ref r : Y → ℝ} {M : ℝ}

/-- **No finite `β` homogenizes fully.** With a positive reference, the Gibbs optimum at any `β`
has expected deviance `0` exactly when `B` takes one value on all responses. So KL-regularized
RLHF homogenizes only in the limit `β → 0`, and only along axes that the reward does not
distinguish. -/
theorem expectedDeviance_gibbs_eq_zero_iff (href : IsProbabilityVector ref)
    (hpos : ∀ y, 0 < ref y) (r : Y → ℝ) (β : ℝ) (hn : 0 < n)
    (B : BehaviorCharacterization Y n) :
    expectedDeviance (gibbsPMF href hpos r β) B = 0 ↔ ∀ y z, B.score y = B.score z := by
  have hne : ∀ y, gibbsPMF href hpos r β y ≠ 0 := fun y => by
    simp only [gibbsPMF, IsProbabilityVector.toPMF, PMF.ofFintype_apply, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    exact gibbsPolicy_pos r β href hpos y
  rw [expectedDeviance_eq_zero_iff _ _ hn]
  constructor
  · intro h y z
    rw [h y (hne y), h z (hne z)]
  · intro h y _
    obtain ⟨y0⟩ := href.nonempty
    have hdef : defaultBehavior (gibbsPMF href hpos r β) B = B.score y0 := by
      funext i
      simp only [defaultBehavior, expectation_gibbsPMF]
      have : ∀ w, gibbsPolicy ref r β w * B.score w i = gibbsPolicy ref r β w * B.score y0 i :=
        fun w => by rw [h w y0]
      simp only [this, ← sum_mul, (gibbsPolicy_isProbabilityVector r β href hpos).2, one_mul]
    rw [hdef, h y y0]

/-! ### Eq. 14: the profile entropy -/

/-- A profile with entropy zero has one nonzero axis, and conversely. -/
theorem profileEntropy_eq_zero_iff {v : Fin n → ℝ} (h0 : ∀ i, 0 ≤ v i) (hs : 0 < ∑ j, v j) :
    profileEntropy v = 0 ↔ ∃ j, ∀ i, i ≠ j → v i = 0 := by
  have hp := profile_isProbabilityVector h0 hs
  constructor
  · intro h
    have h' : ∑ i, Real.negMulLog (profile v i) = 0 := h
    have hz : ∀ i, Real.negMulLog (profile v i) = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ =>
        negMulLog_nonneg (hp.1 i) (hp.le_one i)).1 h' i (mem_univ i)
    have h01 : ∀ i, profile v i = 0 ∨ profile v i = 1 := fun i => by
      have := hz i
      simp only [Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero] at this
      rcases this with h | h
      · exact Or.inl h
      · rcases Real.log_eq_zero.1 h with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (by linarith [hp.1 i])
    obtain ⟨j, hj⟩ : ∃ j, profile v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := hp.2
      simp [hcon] at this
    have hj1 : profile v j = 1 := (h01 j).resolve_left hj
    refine ⟨j, fun i hi => ?_⟩
    have hsum := hp.2
    rw [← add_sum_erase _ _ (mem_univ j), hj1] at hsum
    have hrest : ∑ k ∈ univ.erase j, profile v k = 0 := by linarith
    have hi0 : profile v i = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ => hp.1 k).1 hrest i (mem_erase.2 ⟨hi, mem_univ i⟩)
    simp only [profile, div_eq_zero_iff] at hi0
    exact hi0.resolve_right hs.ne'
  · rintro ⟨j, hj⟩
    have hS : ∑ k, v k = v j := by
      rw [← add_sum_erase _ _ (mem_univ j), sum_eq_zero (fun i hi => hj i (mem_erase.1 hi).1),
        add_zero]
    have hvj : v j ≠ 0 := by rw [← hS]; exact hs.ne'
    have : ∀ i, Real.negMulLog (profile v i) = 0 := fun i => by
      by_cases hi : i = j
      · subst hi; simp [profile, hS, hvj]
      · simp [profile, hj i hi]
    simp [profileEntropy, shannonEntropy, this]

variable {ref : Y → ℝ} {r : Y → ℝ} {M : ℝ}

/-- **Eq. 14 in the limit.** If the argmax mean `m` of `B` has a positive total, the profile
entropy of the Gibbs optimum's default behavior tends to the profile entropy of `m`. By
`profileEntropy_eq_zero_iff`, that is `0` exactly when `m` has one nonzero axis. -/
theorem tendsto_profileEntropy_gibbs (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M) (B : BehaviorCharacterization Y n)
    (hs : 0 < ∑ i, argmaxMean ref r M B i) :
    Tendsto (fun β : ℝ => profileEntropy (defaultBehavior (gibbsPMF href hpos r β) B))
      (𝓝[>] 0) (𝓝 (profileEntropy (argmaxMean ref r M B))) := by
  have hd := tendsto_pi_nhds.1 (tendsto_defaultBehavior_gibbs href hpos hM hA B)
  have hsum : Tendsto (fun β : ℝ => ∑ j, defaultBehavior (gibbsPMF href hpos r β) B j)
      (𝓝[>] 0) (𝓝 (∑ i, argmaxMean ref r M B i)) :=
    tendsto_finsetSum _ fun j _ => hd j
  unfold profileEntropy shannonEntropy
  refine tendsto_finsetSum _ fun i _ => ?_
  have := (Real.continuous_negMulLog.tendsto _).comp ((hd i).div hsum hs.ne')
  exact this

/-! ### The entropy of the policy -/

/-- **The entropy of the Gibbs policy tends to the entropy of the conditioned reference.** -/
theorem tendsto_shannonEntropy_gibbs (hpos : ∀ y, 0 < ref y) (hM : ∀ y, r y ≤ M)
    (hA : ∃ y, r y = M) :
    Tendsto (fun β : ℝ => shannonEntropy (gibbsPolicy ref r β)) (𝓝[>] 0)
      (𝓝 (shannonEntropy (argmaxCond ref r M))) := by
  unfold shannonEntropy
  refine tendsto_finsetSum _ fun y _ => ?_
  exact (Real.continuous_negMulLog.tendsto _).comp (tendsto_gibbsPolicy_argmax hpos hM hA y)

/-- **A unique best response gives entropy zero in the limit.** -/
theorem shannonEntropy_limit_unique_argmax (hpos : ∀ y, 0 < ref y) {y0 : Y} (h0 : r y0 = M)
    (hu : ∀ z, z ≠ y0 → r z ≠ M) : shannonEntropy (argmaxCond ref r M) = 0 := by
  have hone : argmaxCond ref r M y0 = 1 := by
    have := sum_argmaxCond hpos ⟨y0, h0⟩ (ref := ref) (r := r) (M := M)
    rwa [sum_eq_single y0 (fun z _ hz => argmaxCond_eq_zero (hu z hz)) (by simp)] at this
  rw [shannonEntropy, sum_eq_single y0 (fun z _ hz => by simp [argmaxCond_eq_zero (hu z hz)])
    (by simp)]
  simp [hone]

/-! ### Counterexample: entropy is not monotone in `β` -/

/-- The two-response reference `(0.99, 0.01)` and the reward `(0, 1)`. -/
noncomputable def skewRef : Fin 2 → ℝ := ![99 / 100, 1 / 100]

/-- The Gibbs policy of `skewRef` with reward `(0, 1)` puts mass `a / (a + b e^{1/β})` on the
first response. -/
theorem gibbs_skew (β : ℝ) :
    gibbsPolicy skewRef ![0, 1] β =
      ![99 / 100 / (99 / 100 + 1 / 100 * exp (1 / β)),
        1 / 100 * exp (1 / β) / (99 / 100 + 1 / 100 * exp (1 / β))] := by
  funext i
  fin_cases i <;> simp [gibbsPolicy, partitionFunction, skewRef, Fin.sum_univ_two]

/-- The skewed reference `(0.99, 0.01)` is a probability vector. -/
theorem skewRef_isProbabilityVector : IsProbabilityVector skewRef :=
  ⟨fun i => by fin_cases i <;> norm_num [skewRef], by simp [skewRef, Fin.sum_univ_two]; norm_num⟩

/-- **Counterexample: the entropy of the RLHF optimum is not monotone in `β`.** Take the
reference `(0.99, 0.01)` and reward `(0, 1)`. At `β₀ = 1 / log 99` the Gibbs policy is
`(1/2, 1/2)`. At `β₁ = 1 / log 11 > β₀` it is `(9/10, 1/10)`. So lowering `β` from `β₁` to `β₀`
RAISES the entropy. "Entropy falls as `β` falls" is false for a non-uniform reference. (The
limit `β → 0+` does have entropy `0`, since the best response is unique; see
`shannonEntropy_limit_unique_argmax`.) -/
theorem entropy_not_monotone_in_beta :
    ∃ β₀ β₁ : ℝ, 0 < β₀ ∧ β₀ < β₁ ∧
      shannonEntropy (gibbsPolicy skewRef ![0, 1] β₁) <
        shannonEntropy (gibbsPolicy skewRef ![0, 1] β₀) := by
  have l11 : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have l99 : Real.log 11 < Real.log 99 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨1 / Real.log 99, 1 / Real.log 11, by positivity, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt l11 l99
  · rw [gibbs_skew, gibbs_skew, one_div_one_div, one_div_one_div, exp_log (by norm_num),
      exp_log (by norm_num)]
    have e1 : (![99 / 100 / (99 / 100 + 1 / 100 * 11), 1 / 100 * 11 / (99 / 100 + 1 / 100 * 11)]
        : Fin 2 → ℝ) = ![9 / 10, 1 - 9 / 10] := by norm_num
    have e2 : (![99 / 100 / (99 / 100 + 1 / 100 * 99), 1 / 100 * 99 / (99 / 100 + 1 / 100 * 99)]
        : Fin 2 → ℝ) = ![2⁻¹, 1 - 2⁻¹] := by norm_num
    rw [e1, e2, shannonEntropy_two_eq_binEntropy, shannonEntropy_two_eq_binEntropy,
      binEntropy_two_inv]
    exact Real.binEntropy_lt_log_two.2 (by norm_num)

/-! ### A three-response instance -/

/-- A behavior characterization on three responses with one axis: scores `0.9, 0.9, 0.1`. -/
noncomputable def toyChar : BehaviorCharacterization (Fin 3) 1 where
  score y _ := ![9 / 10, 9 / 10, 1 / 10] y
  score_mem y _ := by fin_cases y <;> norm_num

/-- **Sanity check.** Three responses, a uniform reference, reward `(1, 1, 0)` and `M = 1`. The
argmax set is `{0, 1}`, on which `B = 0.9`, so every hypothesis of `gibbs_homogenizes` holds,
and the default behavior tends to `0.9` with `E[∂] → 0` and `Var[∂] → 0`. The reward does not
tell the two best responses apart, which is why the limit is homogeneous; the third response
(score `0.1`) is the one RLHF removes. -/
theorem toy_homogenizes :
    let href := uniformVector_isProbabilityVector (A := Fin 3)
    let hpos := fun y => uniformVector_pos (A := Fin 3) y
    Tendsto (fun β : ℝ => defaultBehavior
        (gibbsPMF href hpos (![1, 1, 0] : Fin 3 → ℝ) β) toyChar) (𝓝[>] 0)
      (𝓝 (fun _ => 9 / 10)) ∧
    Tendsto (fun β : ℝ => expectedDeviance
        (gibbsPMF href hpos (![1, 1, 0] : Fin 3 → ℝ) β) toyChar) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β : ℝ => devianceVariance
        (gibbsPMF href hpos (![1, 1, 0] : Fin 3 → ℝ) β) toyChar) (𝓝[>] 0) (𝓝 0) := by
  intro href hpos
  refine gibbs_homogenizes href hpos (M := 1) ?_ ⟨0, rfl⟩ Nat.one_pos toyChar (b := fun _ => 9 / 10)
    ?_
  · intro y; fin_cases y <;> norm_num
  · intro y hy
    funext i
    fin_cases y <;> simp [toyChar] at hy ⊢

end LeanInterp.Bridges
