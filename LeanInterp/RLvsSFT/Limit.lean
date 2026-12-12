import LeanInterp.RLvsSFT.Support
import LeanInterp.Bridges.HomogenizationRLHF

/-!
# The unregularized limit: the base model conditioned on the best outputs it already produces

As the KL weight `β` tends to `0` from above, the KL-regularized RL optimum loses its anchor to
the base model `π₀` and maximizes the reward alone. `Bridges.HomogenizationRLHF` proves that the
optimum then tends to `π₀` conditioned on the set of reward maximizers, when `π₀` has full
support. Here `π₀` may have zeros. The limit is `π₀` conditioned on the maximizers **within the
support of `π₀`**: an output that the base model never produces stays at probability zero, even
when its reward is the highest of all.

This is the homogenization picture of RL with a fixed reward. Mass drains from every output of the
base support that is not a maximizer there, so output diversity outside that set is lost. No new
output appears.

## Main declarations

* `tendsto_gibbsPolicy_support_argmax`: `π*_β → π₀(· | A)` as `β → 0⁺`, where `A` is the set of
  maximizers of `r` on the support of `π₀`. The reuse of `Bridges.argmaxCond` keeps one name for
  the conditioned law.
* `tendsto_tilt_support_argmax`: the same limit for the tilt `π₀ e^{t r} / Z` as `t → ∞`.
* `argmaxCond_isProbabilityVector_of_support`, `argmaxCond_eq_zero_iff`: the limit is a law whose
  support is exactly the maximizers within the base support.
* `tendsto_gibbsPolicy_eq_zero_of_lt`: an output of the base support with less than maximal reward
  loses all its mass in the limit.
* `shannonEntropy_argmaxCond_le`: the entropy of the limit is at most the log of the number of
  maximizers within the base support.
* `limit_sanity`: the missing output with the highest reward stays at zero.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.KLChain
  LeanInterp.Bridges

variable {Y : Type*} [Fintype Y] {ref r : Y → ℝ} {M : ℝ}

/-- As `β → 0⁺`, `exp ((r(y) − M) / β)` tends to `1` if `r(y) = M` and to `0` if `r(y) < M`. -/
theorem tendsto_exp_shifted_of_le {a M : ℝ} (h : a ≤ M) :
    Tendsto (fun β : ℝ => exp ((a - M) / β)) (𝓝[>] 0) (𝓝 (if a = M then 1 else 0)) := by
  by_cases he : a = M
  · simp [he]
  · have hlt : a - M < 0 := sub_neg.2 (lt_of_le_of_ne h he)
    have h1 : Tendsto (fun β : ℝ => (a - M) * β⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hlt
    simpa [he, div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atBot.comp h1

/-- The base mass of the maximizers within the support is positive when one of them exists. -/
theorem argmaxMass_pos_of_support (href : ∀ y, 0 ≤ ref y) (hA : ∃ y, ref y ≠ 0 ∧ r y = M) :
    0 < argmaxMass ref r M := by
  obtain ⟨y0, hy0, hr0⟩ := hA
  unfold argmaxMass
  refine sum_pos' (fun y _ => ?_) ⟨y0, mem_univ _, ?_⟩
  · split_ifs
    exacts [href y, le_rfl]
  · simp only [hr0, ↓reduceIte]
    exact (href y0).lt_of_ne (Ne.symm hy0)

omit [Fintype Y] in
/-- One weight of the Gibbs policy after factoring out `exp (M / β)` tends to its share of the
argmax mass. Outputs outside the support contribute `0` throughout. -/
theorem tendsto_weight_shifted (hM : ∀ y, ref y ≠ 0 → r y ≤ M) (y : Y) :
    Tendsto (fun β : ℝ => ref y * exp ((r y - M) / β)) (𝓝[>] 0)
      (𝓝 (if r y = M then ref y else 0)) := by
  by_cases hy : ref y = 0
  · simp [hy]
  · have := (tendsto_exp_shifted_of_le (hM y hy)).const_mul (ref y)
    by_cases h : r y = M
    · simp [h]
    · simpa [h] using this

/-- **The unregularized limit stays in the base support.** Let `π₀` be a probability vector, and
let `M` be the largest reward on the support of `π₀`, attained there. As `β → 0⁺`, the RL optimum
`π*_β(y)` tends to `π₀(y) / π₀(A)` on the set `A` of outputs of the support with reward `M`, and
to `0` elsewhere. Outputs outside the support count for nothing, whatever their reward. -/
theorem tendsto_gibbsPolicy_support_argmax (href : IsProbabilityVector ref)
    (hM : ∀ y, ref y ≠ 0 → r y ≤ M) (hA : ∃ y, ref y ≠ 0 ∧ r y = M) (y : Y) :
    Tendsto (fun β : ℝ => gibbsPolicy ref r β y) (𝓝[>] 0) (𝓝 (argmaxCond ref r M y)) := by
  have hden : Tendsto (fun β : ℝ => ∑ z, ref z * exp ((r z - M) / β)) (𝓝[>] 0)
      (𝓝 (argmaxMass ref r M)) :=
    tendsto_finsetSum _ fun z _ => tendsto_weight_shifted hM z
  have := (tendsto_weight_shifted hM y).div hden (argmaxMass_pos_of_support href.1 hA).ne'
  refine this.congr fun β => ?_
  rw [gibbsPolicy_shifted ref r M β y]
  rfl

/-- **The same limit for the tilt.** As the tilt strength `t → ∞`, the tilt `π₀ e^{t r} / Z`
tends to `π₀` conditioned on the maximizers of `r` within the support of `π₀`. -/
theorem tendsto_tilt_support_argmax (href : IsProbabilityVector ref)
    (hM : ∀ y, ref y ≠ 0 → r y ≤ M) (hA : ∃ y, ref y ≠ 0 ∧ r y = M) (y : Y) :
    Tendsto (fun t => tilt ref r t y) atTop (𝓝 (argmaxCond ref r M y)) :=
  (tendsto_gibbsPolicy_support_argmax href hM hA y).comp tendsto_inv_atTop_nhdsGT_zero

/-- **The limit is a probability vector.** -/
theorem argmaxCond_isProbabilityVector_of_support (href : IsProbabilityVector ref)
    (hA : ∃ y, ref y ≠ 0 ∧ r y = M) : IsProbabilityVector (argmaxCond ref r M) := by
  have hpos := argmaxMass_pos_of_support href.1 hA
  refine ⟨fun y => div_nonneg ?_ hpos.le, ?_⟩
  · split_ifs
    exacts [href.1 y, le_rfl]
  · unfold argmaxCond
    rw [← sum_div]
    exact div_self hpos.ne'

/-- **The support of the limit is the set of maximizers within the base support.** The limit
vanishes at `y` exactly when `π₀(y) = 0` or `r(y) ≠ M`. -/
theorem argmaxCond_eq_zero_iff (href : IsProbabilityVector ref)
    (hA : ∃ y, ref y ≠ 0 ∧ r y = M) (y : Y) :
    argmaxCond ref r M y = 0 ↔ ref y = 0 ∨ r y ≠ M := by
  have hpos := argmaxMass_pos_of_support href.1 hA
  unfold argmaxCond
  rw [div_eq_zero_iff, or_iff_left hpos.ne']
  by_cases h : r y = M <;> simp [h]

/-- **The limit adds no support.** It is absolutely continuous with respect to the base law. -/
theorem argmaxCond_absCont (href : IsProbabilityVector ref) (hA : ∃ y, ref y ≠ 0 ∧ r y = M) :
    AbsCont (argmaxCond ref r M) ref :=
  fun y hy => (argmaxCond_eq_zero_iff href hA y).2 (Or.inl hy)

/-- **Diversity outside the maximizers is lost.** An output that the base model produces, but
whose reward is below the maximum `M` on the base support, has RL probability tending to `0` as
`β → 0⁺`. At every fixed `β > 0` it keeps positive probability (`gibbsPolicy_eq_zero_iff`). -/
theorem tendsto_gibbsPolicy_eq_zero_of_lt (href : IsProbabilityVector ref)
    (hM : ∀ y, ref y ≠ 0 → r y ≤ M) (hA : ∃ y, ref y ≠ 0 ∧ r y = M) {y : Y} (hy : r y < M) :
    Tendsto (fun β : ℝ => gibbsPolicy ref r β y) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_gibbsPolicy_support_argmax href hM hA y
  rwa [(argmaxCond_eq_zero_iff href hA y).2 (Or.inr hy.ne)] at h

/-- The maximizers of `r` within the support of `ref`. -/
abbrev supportArgmax (ref r : Y → ℝ) (M : ℝ) : Type _ := {y // ref y ≠ 0 ∧ r y = M}

/-- **The entropy of the limit is at most the log of the number of maximizers in the support.**
In nats, `H(π₀(· | A)) ≤ ln |A|`. When one output of the base support has the top reward, the
limit is a point mass. -/
theorem shannonEntropy_argmaxCond_le (href : IsProbabilityVector ref)
    (hA : ∃ y, ref y ≠ 0 ∧ r y = M) :
    shannonEntropy (argmaxCond ref r M) ≤ log (Fintype.card (supportArgmax ref r M)) := by
  classical
  have hprob := argmaxCond_isProbabilityVector_of_support href hA
  have hzero : ∀ y, ¬ (ref y ≠ 0 ∧ r y = M) → argmaxCond ref r M y = 0 := fun y hy => by
    rw [argmaxCond_eq_zero_iff href hA]
    tauto
  let q : supportArgmax ref r M → ℝ := fun y => argmaxCond ref r M y.val
  have hsum : ∀ f : Y → ℝ, (∀ y, ¬ (ref y ≠ 0 ∧ r y = M) → f y = 0) →
      ∑ y : supportArgmax ref r M, f y.val = ∑ y, f y := fun f hf => by
    rw [← sum_subtype (univ.filter fun y => ref y ≠ 0 ∧ r y = M) (by simp)]
    exact sum_filter_of_ne fun y _ hfy => by_contra fun h => hfy (hf y h)
  have hq : IsProbabilityVector q :=
    ⟨fun y => hprob.1 y.val, (hsum _ hzero).trans hprob.2⟩
  have hH : shannonEntropy q = shannonEntropy (argmaxCond ref r M) :=
    hsum (fun y => negMulLog (argmaxCond ref r M y)) fun y hy => by
      rw [hzero y hy, negMulLog_zero]
  rw [← hH]
  exact shannonEntropy_le_log_card hq

/-- **Sanity check: the best output is out of reach.** The base law `(1/2, 1/2, 0)` and the reward
`(0, 1, 100)`. The top reward `100` sits on output `2`, which the base never produces. The largest
reward on the support is `1`, at output `1`. As `β → 0⁺`, the RL optimum tends to the point mass
on output `1`. Output `2` stays at zero, and output `0` loses its mass. -/
theorem limit_sanity :
    Tendsto (fun β : ℝ => gibbsPolicy halfHalfZero ![0, 1, 100] β 1) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun β : ℝ => gibbsPolicy halfHalfZero ![0, 1, 100] β 0) (𝓝[>] 0) (𝓝 0) ∧
    ∀ β, gibbsPolicy halfHalfZero ![0, 1, 100] β 2 = 0 := by
  have href := halfHalfZero_isProbabilityVector
  have hM : ∀ y, halfHalfZero y ≠ 0 → (![0, 1, 100] : Fin 3 → ℝ) y ≤ 1 := fun y hy => by
    fin_cases y <;> simp_all [halfHalfZero]
  have hA : ∃ y, halfHalfZero y ≠ 0 ∧ (![0, 1, 100] : Fin 3 → ℝ) y = 1 :=
    ⟨1, by norm_num [halfHalfZero], by simp⟩
  refine ⟨?_, tendsto_gibbsPolicy_eq_zero_of_lt href hM hA (by simp), fun β =>
    (gibbsPolicy_eq_zero_iff href _ β 2).2 (by simp [halfHalfZero])⟩
  have h := tendsto_gibbsPolicy_support_argmax href hM hA 1
  have hval : argmaxCond halfHalfZero ![0, 1, 100] 1 1 = 1 := by
    simp only [argmaxCond, argmaxMass, halfHalfZero, Fin.sum_univ_three]
    norm_num
  rwa [hval] at h

end LeanInterp.RLvsSFT
