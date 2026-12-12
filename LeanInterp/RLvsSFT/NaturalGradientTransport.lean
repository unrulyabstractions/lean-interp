import LeanInterp.RLvsSFT.NaturalGradient

/-!
# What natural policy gradient inherits from the tilt path

`RLvsSFT.NaturalGradient` shows that natural policy gradient (NPG) on a tabular softmax bandit
plays, after `t` steps of size `η`, the tilt of its initial policy at strength `t η`
(`softmax_npgIterate`). Every theorem about tilts therefore becomes a theorem about NPG. We
transport four of them.

* **The expected reward never falls** for a step size `η ≥ 0`, and it strictly rises at every
  step when `η > 0` and the reward is not constant (`npg_return_monotone`,
  `npg_return_strictMono`). This is the monotone rise of the tilted mean (`Bridges.tiltMean_mono`).
* **For `η > 0`, NPG converges to the initial policy conditioned on the best actions**
  (`npg_tendsto_argmax`). This is the limit of the tilt (`tendsto_tilt_support_argmax`). The
  conditioned law `argmaxCond π₀ r M` puts mass `π₀(a) / π₀({r = M})` on each action with reward
  `M` and `0` elsewhere.
* **The limit has entropy at most `ln k`**, where `k` is the number of actions with reward `M`
  (`npg_limit_entropy_le`).
* **A single NPG step can raise the entropy** (`npg_raises_entropy`), by the tilt counterexample
  `tilt_raises_entropy`. Entropy along NPG need not fall monotonically.

A softmax policy gives every action positive probability (`RLForLLM.softmaxPolicy_pos`). The
support results for tilts, which say that a tilt vanishes exactly where the base does, therefore
say nothing new here.

## Main declarations

* `softmaxReturn_npgIterate`: the NPG return is the tilted mean.
* `npg_return_monotone`, `npg_return_strictMono`, `npg_tendsto_argmax`, `npg_limit_entropy_le`,
  `npg_raises_entropy`.
* `naturalGradient_sanity`, `naturalFlow_sanity`, `npgTransport_sanity`: the hypotheses hold on
  a three-action bandit with distinct rewards. `twoArms_sanity`: a two-action instance.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- **The NPG return is the tilted mean**: the expected reward after `t` steps is
`E[r]` under the tilt of the initial policy at strength `t η`. -/
theorem softmaxReturn_npgIterate (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) :
    softmaxReturn r (npgIterate η r θ₀ t) = tiltMean (softmaxPolicy θ₀) r (t * η) := by
  rw [softmaxReturn, softmax_npgIterate]
  rfl

/-- **NPG never lowers the expected reward**, for every step size `η ≥ 0`. -/
theorem npg_return_monotone {η : ℝ} (hη : 0 ≤ η) (r θ₀ : Y → ℝ) :
    Monotone fun t : ℕ => softmaxReturn r (npgIterate η r θ₀ t) := fun s t hst => by
  simp only [softmaxReturn_npgIterate]
  exact tiltMean_mono (softmaxPolicy_isProbabilityVector θ₀) r
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hst) hη)

/-- **NPG strictly raises the expected reward at every step** when `η > 0` and the reward is not
constant. -/
theorem npg_return_strictMono {η : ℝ} (hη : 0 < η) {r : Y → ℝ} (hr : ∃ a b, r a ≠ r b)
    (θ₀ : Y → ℝ) : StrictMono fun t : ℕ => softmaxReturn r (npgIterate η r θ₀ t) :=
  fun s t hst => by
    obtain ⟨a, b, hab⟩ := hr
    simp only [softmaxReturn_npgIterate]
    exact tiltMean_strictMono (softmaxPolicy_isProbabilityVector θ₀) r
      (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hst) hη)
      ⟨a, b, softmaxPolicy_pos θ₀ a, softmaxPolicy_pos θ₀ b, hab⟩

/-- **NPG converges to the initial policy conditioned on the best actions.** Let `M` be the
largest reward. For a step size `η > 0`, the probability of each action after `t` steps tends to
`π₀(a) / π₀({r = M})` on the best actions and to `0` elsewhere, as `t → ∞`. -/
theorem npg_tendsto_argmax {η : ℝ} (hη : 0 < η) (θ₀ : Y → ℝ) {r : Y → ℝ} {M : ℝ}
    (hM : ∀ a, r a ≤ M) (hA : ∃ a, r a = M) (a : Y) :
    Tendsto (fun t : ℕ => softmaxPolicy (npgIterate η r θ₀ t) a) atTop
      (𝓝 (argmaxCond (softmaxPolicy θ₀) r M a)) := by
  obtain ⟨b, hb⟩ := hA
  have hlim := tendsto_tilt_support_argmax (softmaxPolicy_isProbabilityVector θ₀)
    (fun y _ => hM y) ⟨b, (softmaxPolicy_pos θ₀ b).ne', hb⟩ a
  have htime : Tendsto (fun t : ℕ => (t : ℝ) * η) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hη
  simp only [softmax_npgIterate]
  exact hlim.comp htime

/-- **The NPG limit has entropy at most `ln k`**, where `k` is the number of actions with reward
`M`. The law `argmaxCond π₀ r M` is the limit in `npg_tendsto_argmax` when `M` is the largest
reward; the bound holds for every attained value `M`. -/
theorem npg_limit_entropy_le (θ₀ : Y → ℝ) {r : Y → ℝ} {M : ℝ} (hA : ∃ a, r a = M) :
    shannonEntropy (argmaxCond (softmaxPolicy θ₀) r M) ≤ log (Fintype.card {a // r a = M}) := by
  obtain ⟨b, hb⟩ := hA
  have hbound := shannonEntropy_argmaxCond_le (softmaxPolicy_isProbabilityVector θ₀)
    ⟨b, (softmaxPolicy_pos θ₀ b).ne', hb⟩
  have hcard : Fintype.card (supportArgmax (softmaxPolicy θ₀) r M) =
      Fintype.card {a // r a = M} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun a =>
      ⟨fun h => h.2, fun h => ⟨(softmaxPolicy_pos θ₀ a).ne', h⟩⟩)
  rwa [hcard] at hbound

/-- The logits `(ln (9/10), ln (1/10))`, whose softmax is the base `skewedTenth = (9/10, 1/10)`
of `RLvsSFT.TiltPath`. -/
noncomputable def skewedTenthLogits : Fin 2 → ℝ := fun a => log (skewedTenth a)

/-- The softmax of `skewedTenthLogits` is `(9/10, 1/10)`. -/
theorem softmax_skewedTenthLogits : softmaxPolicy skewedTenthLogits = skewedTenth :=
  softmaxPolicy_log skewedTenth_isProbabilityVector fun a => by
    fin_cases a <;> norm_num [skewedTenth]

/-- **One NPG step can raise the entropy.** From `(9/10, 1/10)` with the binary reward
`secondCorrect = (0, 1)`
and step size `ln 9`, one NPG step reaches `(1/2, 1/2)`, whose entropy `ln 2` exceeds that of
the start. -/
theorem npg_raises_entropy :
    shannonEntropy (softmaxPolicy skewedTenthLogits) <
      shannonEntropy (softmaxPolicy (npgIterate (log 9) secondCorrect skewedTenthLogits 1)) := by
  rw [softmax_npgIterate, softmax_skewedTenthLogits, Nat.cast_one, one_mul]
  exact tilt_raises_entropy

/-! ### Sanity cases -/

/-- **Sanity check for the natural-gradient step.** On the base `(1/4, 1/4, 1/2)` with reward
`(0, 1, 2)`, both the advantage and the advantage plus `1` solve the Fisher system, and one NPG
step of size `1` gives the tilt at strength `1`. A plain step of size `1` gives no tilt. -/
theorem naturalGradient_sanity :
    IsNaturalGradient spreadReward skewedLogits (banditAdvantage spreadReward skewedLogits) ∧
    IsNaturalGradient spreadReward skewedLogits
      (fun a => banditAdvantage spreadReward skewedLogits a + 1)
    ∧ softmaxPolicy (npgIterate 1 spreadReward skewedLogits 1) =
      tilt (softmaxPolicy skewedLogits) spreadReward 1 ∧
    ¬ ∃ β, softmaxPolicy (pgStep 1 spreadReward skewedLogits) =
      tilt (softmaxPolicy skewedLogits) spreadReward β := by
  refine ⟨isNaturalGradient_banditAdvantage _ _,
    (isNaturalGradient_iff _ _ _).2 ⟨1, fun _ => rfl⟩, ?_, pgStep_leaves_tiltPath one_ne_zero⟩
  rw [softmax_npgIterate, Nat.cast_one, one_mul]

/-- **Sanity check for the natural-gradient flow.** The path `θ(s) = θ₀ + s r` with velocity `r`
meets both hypotheses of `softmax_eq_tilt_of_natural_flow` for the reward `(0, 1, 2)`: the reward
is a natural-gradient direction at every point, since it is the advantage plus a constant. -/
theorem naturalFlow_sanity :
    (∀ s : ℝ, HasDerivAt (fun u : ℝ => skewedLogits + u • spreadReward) spreadReward s) ∧
    ∀ s : ℝ, IsNaturalGradient spreadReward (skewedLogits + s • spreadReward) spreadReward := by
  refine ⟨fun s => ?_, fun s => (isNaturalGradient_iff _ _ _).2
    ⟨softmaxReturn spreadReward (skewedLogits + s • spreadReward), fun a => by
      rw [banditAdvantage, sub_add_cancel]⟩⟩
  have h := ((hasDerivAt_id s).smul_const spreadReward).const_add skewedLogits
  simp only [id, one_smul] at h
  exact h

/-- **Sanity check for the transported results.** On the base `(1/4, 1/4, 1/2)` with reward
`(0, 1, 2)` and step size `1`: the reward is not constant, its largest value `2` is attained, and
the NPG probability of the best action tends to `1`. -/
theorem npgTransport_sanity :
    (∃ a b, spreadReward a ≠ spreadReward b) ∧ (∀ a, spreadReward a ≤ 2) ∧
    (∃ a, spreadReward a = 2) ∧
    Tendsto (fun t : ℕ => softmaxPolicy (npgIterate 1 spreadReward skewedLogits t) 2) atTop
      (𝓝 1) := by
  have hM : ∀ a, spreadReward a ≤ 2 := fun a => by fin_cases a <;> norm_num [spreadReward]
  have hA : ∃ a, spreadReward a = 2 := ⟨2, by simp [spreadReward]⟩
  have hval : argmaxCond (softmaxPolicy skewedLogits) spreadReward 2 2 = 1 := by
    simp only [argmaxCond, argmaxMass, softmax_skewedLogits, spreadReward, Fin.sum_univ_three]
    norm_num
  refine ⟨⟨0, 1, by norm_num [spreadReward]⟩, hM, hA, ?_⟩
  have hlim := npg_tendsto_argmax one_pos skewedLogits hM hA 2
  rwa [hval] at hlim

/-- **Sanity check for the two-action case.** The binary reward `(0, 1)` has distinct values, and
every plain policy-gradient iterate from `(9/10, 1/10)` with step size `1` is a tilt of the
start. -/
theorem twoArms_sanity :
    secondCorrect 0 ≠ secondCorrect 1 ∧
    ∀ t, ∃ β, softmaxPolicy (pgIterate 1 secondCorrect skewedTenthLogits t) =
      tilt skewedTenth secondCorrect β := by
  refine ⟨by norm_num [secondCorrect], fun t => ?_⟩
  rw [← softmax_skewedTenthLogits]
  exact pgIterate_two_arms 1 skewedTenthLogits secondCorrect t

end LeanInterp.RLvsSFT
