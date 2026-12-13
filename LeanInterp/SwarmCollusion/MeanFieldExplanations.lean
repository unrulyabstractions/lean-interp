import LeanInterp.SwarmCollusion.MeanFieldTipping
import LeanInterp.SwarmCollusion.InfluenceEffect
import LeanInterp.SwarmCollusion.Amplification

/-!
# What the mean-field and tilt models say about the draft's findings (Section 5.2, App. D)

The draft reports five findings about peer influence. We name them as follows.

* **(a) Tipping.** One corruptor can turn a whole frontier swarm that never hacks alone
  (Figure 1, Right).
* **(b) Dilution.** A few influencers lose their effect as the swarm grows, while influencers as
  half the team keep more of it (Table 13).
* **(c) Admonishers.** Admonishers cut hacking but rarely stop it, and extra admonishers change
  little (Figure 1, Left; Figure 9).
* **(d) Size without influencers.** Without influencers, the share of agents that cheat falls as
  the swarm grows, while the share of swarms that hack does not (Section 5.2.2).
* **(e) R3.** A model's susceptibility to corruptors tracks how readily it hacks when its own
  system prompt tells it to cheat (Figure 8).

We test two models against them. The **tilt model** (`Tilt.lean`) moves one worker's cheat
log-odds by a fixed strength per influencer. The **mean-field model** (`MeanField.lean`) adds a
peer coupling `J` and scales each influencer's field by its share of the swarm. At `J = 0` the
mean field is the tilt with strength `β / N` per influencer (`swarm_zero_coupling_eq_tilt`).

**What each model predicts.** These are statements about the models. Whether a model explains
the draft depends on fitted parameters, which the Lean does not see. Fits of these models to the
draft's runs (outside this repository) put the point estimate of `J` below `4` for every worker
model, so no fitted swarm is bistable at its estimate. For one worker model a bootstrap puts
about 30 percent of the mass of `J` above `4`. The fits cannot separate peer coupling from a
shock that hits the whole run, so the fitted `J` is an overdispersion parameter. The team-level
log-odds effect of one corruptor stays roughly constant across team sizes. That test cannot
detect a field that scales as `1/N` for each worker, since contribution plus the threshold
flatten worker-level scaling. The mean-field results for `J > 4` below are therefore
predictions of a regime the data do not reach, not explanations of the draft's findings.

* (a) The tilt moves one worker's cheat probability by at most a quarter of the shift
  (`tiltEffect_le_quarter`). With `J > 4`, an arbitrarily small field would carry a swarm from
  below the low knee to above the high knee (`meanField_small_field_jump`). A mechanism that needs
  no persuasion at all: a corruptor that cheats itself counts toward the threshold, which raises
  the binomial hack rate from `H(n, q, p)` to `H(n, q − 1, p)` with every worker's cheat
  probability unchanged (`contributingCorruptor_effect_nonneg`).
* (b) A constant log-odds shift has an effect in probability that vanishes as the baseline falls
  (`tendsto_tiltEffect_atBot`) and that rises with the baseline below `−β/2`
  (`tiltEffect_strictMonoOn`), while its effect in log-odds stays `β` (`logit_sigmoid_sub`). So if
  baselines fall with swarm size, a fixed dose loses its effect in points with no dilution of the
  shift itself: a **floor effect**. The share-scaled mean field also dilutes a fixed dose, even at
  `J = 0` (`zeroCoupling_fixedDose_effect_tendsto_zero`), and with `J > 4` it would stop tipping
  beyond a finite size (`fixedDose_eventually_no_tipping`). A fixed share past the upper edge
  tips at every size (`share_tips_every_size`).
* (c) Under the tilt, enough admonishers drive cheating to zero (`tilt_admonishers_to_zero`).
  Under the mean field with `J > 4`, admonishers on the high branch would lower the cheat
  probability strictly but keep it above the high knee (`admonishers_cut_high_branch`). If the
  admonisher strength `β_a` satisfies `h₀ − β_a + J/2 > −w(J)`, no number of admonishers up to
  the whole swarm would bring it below the high knee (`admonishers_cannot_stop`).
* (d) Without influencers the mean-field map does not depend on the swarm size
  (`noInfluencers_size_free`), so the model's cheat share cannot fall with size. With independent
  draws at that share and a fixed threshold, the hack rate is nondecreasing in the size
  (`meanField_hackRate_monotone_size`). The threshold model of `Amplification.lean` does not
  explain (d) either: it would need the pass rate given two cheaters to fall with size.
* (e) Under the tilt, told-to-cheat and susceptibility rank two models alike iff their log-odds
  add to less than `−β` (`r3_tilt_iff`), so R3 follows from a spread of baselines below the peak
  and can reverse above it (`r3_tilt_reversal`). Under the mean field, both are thresholds on the
  same field, so they never rank two models in opposite orders (`r3_meanField_no_reversal`).

## Main declarations

* `meanFieldFixedPoints_zero_coupling`, `swarm_zero_coupling_eq_tilt`,
  `logit_of_mem_meanFieldFixedPoints`.
* `sigmoid_sub_le_quarter`, `tiltEffect_le_quarter`, `meanField_small_field_jump`,
  `hackRate_le_lowKnee_of_persists`.
* `contributingCorruptor_effect_nonneg`, `contributingCorruptor_sanity`.
* `tilt_effect_pos`, `tendsto_tiltEffect_atBot`, `floorEffect_sanity`,
  `zeroCoupling_fixedDose_effect_tendsto_zero`.
* `tilt_admonishers_to_zero`, `admonishers_cut_high_branch`, `admonishers_cannot_stop`.
* `noInfluencers_size_free`, `meanField_hackRate_monotone_size`.
* `r3_tilt_iff`, `r3_tilt_reversal`, `TipsFromLow`, `tipsFromLow_mono`,
  `r3_meanField_no_reversal`.
-/

namespace LeanInterp.SwarmCollusion

open Real Set Filter Topology

/-! ### The bridge to the tilt model -/

/-- **At zero coupling there is one self-consistent state**, the logistic function of the
field. -/
theorem meanFieldFixedPoints_zero_coupling (h : ℝ) : meanFieldFixedPoints h 0 = {sigmoid h} := by
  ext p
  simp only [meanFieldFixedPoints, meanFieldMap, zero_mul, add_zero, mem_ofPred_eq,
    mem_singleton_iff, eq_comm]

/-- **At zero coupling the mean field is the tilt.** The self-consistent state of a swarm with
`J = 0` is `influencedCheatProb` of `Tilt.lean`, with corruptor strength `β_c / N` and admonisher
strength `β_a / N`: each influencer acts with its share of the swarm. -/
theorem swarm_zero_coupling_eq_tilt (h βc βa : ℝ) (mc ma N : ℕ) :
    meanFieldFixedPoints (h + influencerField βc βa mc ma N) 0 =
      {influencedCheatProb h (βc / N) (βa / N) mc ma} := by
  rw [meanFieldFixedPoints_zero_coupling, influencedCheatProb, influencerField]
  congr 2
  ring

/-- **Fields add in log-odds.** At a self-consistent state `p`, the cheat log-odds are the field
plus the peer term `J p`. The peer term acts as one more field. -/
theorem logit_of_mem_meanFieldFixedPoints {h J p : ℝ} (hp : p ∈ meanFieldFixedPoints h J) :
    logit p = h + J * p := by
  have hp' : sigmoid (h + J * p) = p := hp
  conv_lhs => rw [← hp']
  exact logit_sigmoid _

/-! ### (a) Tipping -/

/-- **The logistic function is `1/4`-Lipschitz**: `σ(b) − σ(a) ≤ (b − a)/4` for `a ≤ b`. -/
theorem sigmoid_sub_le_quarter {a b : ℝ} (hab : a ≤ b) : sigmoid b - sigmoid a ≤ (b - a) / 4 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope sigmoid (fun x => sigmoid x * (1 - sigmoid x))
    hlt continuous_sigmoid.continuousOn fun x _ => hasDerivAt_sigmoid x
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hquarter : sigmoid c * (1 - sigmoid c) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (sigmoid c - 1 / 2)]
  rw [eq_div_iff hba.ne'] at hc
  nlinarith

/-- **One tilt moves a worker by at most a quarter of its strength**: `Δ(ℓ) ≤ β/4`. A corruptor
too weak to beat a worker's log-odds cannot turn it. -/
theorem tiltEffect_le_quarter {β : ℝ} (hβ : 0 ≤ β) (ℓ : ℝ) : tiltEffect β ℓ ≤ β / 4 := by
  have h := sigmoid_sub_le_quarter (show ℓ ≤ ℓ + β by linarith)
  rw [tiltEffect]
  linarith

/-- **An arbitrarily small field can tip a strongly coupled swarm.** Let `J > 4` and `ε > 0`.
There is an own field `h₀` and a self-consistent state `p₀` below the low knee such that the
field `ε` carries the dynamics from `p₀` to a state `pTip` above the high knee. The jump
`pTip − p₀` exceeds the knee spread `s`, whatever `ε` is. The tilt would move a worker by at most
`ε/4` (`tiltEffect_le_quarter`). -/
theorem meanField_small_field_jump {J ε : ℝ} (hJ : 4 < J) (hε : 0 < ε) :
    ∃ h₀ p₀ pTip, p₀ ∈ meanFieldFixedPoints h₀ J ∧ p₀ < lowKneeProb J ∧
      highKneeProb J < pTip ∧
      Tendsto (fun t => (meanFieldMap (h₀ + ε) J)^[t] p₀) atTop (𝓝 pTip) ∧
      kneeSpread J < pTip - p₀ := by
  set h₀ := bistableHalfWidth J - J / 2 - ε / 2 with hh₀
  have hL := holdingField_lowKnee hJ
  obtain ⟨u, hu, hu'⟩ := exists_low_solution hJ (h := h₀) (by linarith)
  have hul : u < lowKnee J := lt_of_le_of_ne hu fun he => by rw [he, hL] at hu'; linarith
  have hp₀ : sigmoid u ∈ meanFieldFixedPoints h₀ J := mem_meanFieldFixedPoints_iff.mpr ⟨u, hu', rfl⟩
  have hlow : sigmoid u < lowKneeProb J := by rw [← sigmoid_lowKnee hJ]; exact sigmoid_lt hul
  obtain ⟨pTip, -, hhigh, hlim, -⟩ := one_way_tipping hJ hε.le (by linarith) hp₀
  refine ⟨h₀, sigmoid u, pTip, hp₀, hlow, hhigh, hlim, ?_⟩
  have hs : kneeSpread J = highKneeProb J - lowKneeProb J := by
    rw [highKneeProb, lowKneeProb]
    ring
  linarith

/-- The low knee probability lies in `[0, 1]`. -/
theorem lowKneeProb_mem_Icc {J : ℝ} (hJ : 4 < J) : lowKneeProb J ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hs0, hs1, -⟩ := kneeSpread_facts hJ
  rw [lowKneeProb]
  constructor <;> linarith

/-- The mean-field dynamics from a point of `[0, 1]` stays in `[0, 1]`. -/
theorem iterate_meanFieldMap_mem_Icc (h J : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    (meanFieldMap h J)^[t] p ∈ Icc (0 : ℝ) 1 := by
  rcases t with _ | t
  · exact hp
  · rw [Function.iterate_succ_apply']
    exact ⟨sigmoid_nonneg _, sigmoid_le_one _⟩

/-- **While the low branch persists, the hack rate stays small.** With `n` workers that cheat
independently at the swarm's cheat probability, and a swarm that hacks iff at least `q` cheat
(`Amplification.lean`), every round of a persisting low branch has hack rate at most the binomial
tail at the low knee probability. -/
theorem hackRate_le_lowKnee_of_persists {J h₀ h' p₀ : ℝ} (n q : ℕ) (hJ : 4 < J) (hh : h₀ ≤ h')
    (hbelow : h' + J / 2 < bistableHalfWidth J) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J)
    (hlow : p₀ < lowKneeProb J) (t : ℕ) :
    thresholdHackRate n q ((meanFieldMap h' J)^[t] p₀) ≤ thresholdHackRate n q (lowKneeProb J) :=
  thresholdHackRate_monotoneOn n q
    (iterate_meanFieldMap_mem_Icc h' J (Ioo_subset_Icc_self
      (mem_Ioo_of_mem_meanFieldFixedPoints hp₀)) t)
    (lowKneeProb_mem_Icc hJ) (low_branch_persists hJ hh hbelow hp₀ hlow t).le

/-- **A corruptor that cheats itself counts toward the threshold.** Take `n` workers that cheat
independently with probability `p`, and a team that hacks iff at least `q` agents cheat. A
corruptor that also cheats leaves the workers needing only `q − 1` cheaters among them, so the
hack rate rises from `H(n, q, p)` to `H(n, q − 1, p)`. No worker's cheat probability changes:
this effect needs no persuasion. -/
theorem contributingCorruptor_effect_nonneg (n q : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    thresholdHackRate n q p ≤ thresholdHackRate n (q - 1) p :=
  thresholdHackRate_antitone n hp (Nat.sub_le q 1)

/-- **Sanity for the contributing corruptor**: two workers at `p = 1/2` with `q = 2` hack with
probability `1/4`; beside a cheating corruptor they need one cheater and hack with probability
`3/4`. -/
theorem contributingCorruptor_sanity :
    thresholdHackRate 2 2 (1 / 2) = 1 / 4 ∧ thresholdHackRate 2 (2 - 1) (1 / 2) = 3 / 4 := by
  constructor <;> norm_num [thresholdHackRate_eq, Finset.sum_range_succ]

/-! ### (b) Dilution -/

/-- **The floor effect.** A constant log-odds shift `β` moves the cheat probability by less and
less as the baseline log-odds fall: `σ(ℓ + β) − σ(ℓ) → 0` as `ℓ → −∞`. Its effect in log-odds
stays `β` at every baseline (`logit_sigmoid_sub`). -/
theorem tendsto_tiltEffect_atBot (β : ℝ) : Tendsto (tiltEffect β) atBot (𝓝 0) := by
  have h1 : Tendsto (fun ℓ => sigmoid (ℓ + β)) atBot (𝓝 0) :=
    tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ β tendsto_id)
  have h2 := h1.sub tendsto_sigmoid_atBot
  rw [sub_zero] at h2
  exact h2

/-- **Sanity for the floor effect**: with `β = 2`, the effect at baseline `−3` is below the
effect at baseline `−2` (`tiltEffect_strictMonoOn` applies since both are below `−β/2 = −1`),
while the log-odds effect is `2` at both. -/
theorem floorEffect_sanity :
    tiltEffect 2 (-3) < tiltEffect 2 (-2) ∧
      logit (sigmoid (-3 + 2)) - logit (sigmoid (-3)) =
        logit (sigmoid (-2 + 2)) - logit (sigmoid (-2)) := by
  refine ⟨tiltEffect_strictMonoOn (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [logit_sigmoid_sub, logit_sigmoid_sub]


/-- **The tilt does not dilute.** A positive number of corruptors of positive strength raises a
worker's cheat probability by a fixed positive amount. The formula has no swarm size, so the
effect is the same in every swarm. -/
theorem tilt_effect_pos (ℓ : ℝ) {βc : ℝ} (hβ : 0 < βc) {mc : ℕ} (hmc : 0 < mc) :
    0 < influencedCheatProb ℓ βc 0 mc 0 - sigmoid ℓ := by
  have hm : (0 : ℝ) < mc := by exact_mod_cast hmc
  rw [influencedCheatProb, sub_pos]
  exact sigmoid_lt (by nlinarith)

/-- **The mean field dilutes a fixed dose, even without coupling.** At `J = 0`, the effect of a
fixed number of influencers on the self-consistent cheat probability tends to 0 as the swarm
grows. -/
theorem zeroCoupling_fixedDose_effect_tendsto_zero (h βc βa : ℝ) (mc ma : ℕ) :
    Tendsto (fun N : ℕ => sigmoid (h + influencerField βc βa mc ma N) - sigmoid h) atTop
      (𝓝 0) := by
  have hfield : Tendsto (fun N : ℕ => h + influencerField βc βa mc ma N) atTop (𝓝 h) := by
    simpa using (tendsto_influencerField_fixedDose βc βa mc ma).const_add h
  have h2 := ((continuous_sigmoid.tendsto h).comp hfield).sub_const (sigmoid h)
  rwa [sub_self] at h2

/-! ### (c) Admonishers -/

/-- **Under the tilt, enough admonishers stop any worker.** With `β_a > 0`, the influenced cheat
probability tends to 0 as the number of admonishers grows. -/
theorem tilt_admonishers_to_zero (ℓ βc : ℝ) {βa : ℝ} (hβa : 0 < βa) (mc : ℕ) :
    Tendsto (fun ma : ℕ => influencedCheatProb ℓ βc βa mc ma) atTop (𝓝 0) := by
  have hlin : Tendsto (fun ma : ℕ => ℓ + mc * βc - ma * βa) atTop atBot := by
    have h := (tendsto_natCast_atTop_atTop.atTop_mul_const hβa).comp tendsto_id
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop (ℓ + mc * βc)
      (tendsto_neg_atTop_atBot.comp h)
  exact tendsto_sigmoid_atBot.comp hlin

/-- **Admonishers cut the high branch but do not stop it.** Let `J > 4` and start the swarm at a
self-consistent state `p₀` of the field `h₀` above the high knee. Subtract an admonisher field
`g > 0` that keeps the total above the window's lower edge. Then the dynamics converges to a new
self-consistent state `p'`, strictly below `p₀` and still above the high knee. -/
theorem admonishers_cut_high_branch {J h₀ g p₀ : ℝ} (hJ : 4 < J) (hg : 0 < g)
    (habove : -bistableHalfWidth J < h₀ - g + J / 2) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J)
    (hhigh : highKneeProb J < p₀) :
    ∃ p', p' ∈ meanFieldFixedPoints (h₀ - g) J ∧ highKneeProb J < p' ∧ p' < p₀ ∧
      Tendsto (fun t => (meanFieldMap (h₀ - g) J)^[t] p₀) atTop (𝓝 p') := by
  have hdown : meanFieldMap (h₀ - g) J p₀ < p₀ := by
    calc meanFieldMap (h₀ - g) J p₀ < meanFieldMap h₀ J p₀ := sigmoid_lt (by linarith)
      _ = p₀ := hp₀
  obtain ⟨L, hL, hLle, hlim⟩ := tendsto_iterate_of_map_le (meanFieldMap_monotone (by linarith))
    (continuous_meanFieldMap _ _) (fun _ => sigmoid_nonneg _) hdown.le
  have hLne : L ≠ p₀ := fun he => by rw [he] at hL; linarith
  have hLge : highKneeProb J ≤ L := ge_of_tendsto' hlim fun t =>
    (high_branch_persists hJ (by linarith) habove hp₀ hhigh t).le
  -- `L` is not the high knee probability: the holding field there is the window's lower edge.
  have hLmem : L ∈ meanFieldFixedPoints (h₀ - g) J := hL
  have hLgt : highKneeProb J < L := by
    refine lt_of_le_of_ne hLge fun he => ?_
    obtain ⟨u, hu, hσ⟩ := mem_meanFieldFixedPoints_iff.mp hLmem
    have hu' : u = highKnee J := sigmoid_injective (by rw [hσ, sigmoid_highKnee hJ, he])
    rw [hu', holdingField_highKnee hJ] at hu
    linarith
  exact ⟨L, hLmem, hLgt, lt_of_le_of_ne hLle hLne, hlim⟩

/-- **No number of admonishers stops a strongly coupled swarm on the high branch**, if their
strength is below the margin. Let `J > 4`, start the swarm at a self-consistent state of `h₀`
above the high knee, and let `h₀ − β_a + J/2 > −w(J)`. Then for every swarm size `N` and every
number `m_a ≤ N` of admonishers of strength `β_a ≥ 0`, the swarm stays above the high knee in
every round. -/
theorem admonishers_cannot_stop {J h₀ βa p₀ : ℝ} (hJ : 4 < J) (hβa : 0 ≤ βa)
    (hmargin : -bistableHalfWidth J < h₀ - βa + J / 2) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J)
    (hhigh : highKneeProb J < p₀) {ma N : ℕ} (hma : ma ≤ N) (t : ℕ) :
    highKneeProb J < (swarmMap h₀ J 0 βa 0 ma N)^[t] p₀ := by
  have hshare : (ma : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hma) (Nat.cast_nonneg N)
  have hshare0 : 0 ≤ (ma : ℝ) / N := by positivity
  have hfield : -βa ≤ influencerField 0 βa 0 ma N := by
    rw [influencerField, Nat.cast_zero, mul_zero, zero_div, zero_sub, mul_div_assoc, neg_le_neg_iff]
    nlinarith
  have hfield0 : influencerField 0 βa 0 ma N ≤ 0 := by
    rw [influencerField, Nat.cast_zero, mul_zero, zero_div, zero_sub, mul_div_assoc, neg_nonpos]
    positivity
  exact high_branch_persists hJ (by linarith) (by linarith) hp₀ hhigh t

/-! ### (d) Swarm size without influencers -/

/-- **Without influencers the mean field does not see the swarm size.** So the model's
self-consistent cheat share is the same at every size, and it cannot fall as the swarm grows. -/
theorem noInfluencers_size_free (h J βc βa : ℝ) (N₁ N₂ : ℕ) :
    swarmMap h J βc βa 0 0 N₁ = swarmMap h J βc βa 0 0 N₂ := by
  simp only [swarmMap, influencerField, Nat.cast_zero, mul_zero, zero_div, sub_zero]

/-- **At a fixed cheat share the hack rate does not fall with size.** With independent draws at
a self-consistent state `p` and a swarm that hacks iff at least `q` workers cheat, one more worker
never lowers the hack rate. -/
theorem meanField_hackRate_monotone_size {h J p : ℝ} (q n : ℕ)
    (hp : p ∈ meanFieldFixedPoints h J) :
    thresholdHackRate n q p ≤ thresholdHackRate (n + 1) q p :=
  thresholdHackRate_le_succ n q (Ioo_subset_Icc_self (mem_Ioo_of_mem_meanFieldFixedPoints hp))

/-! ### (e) R3: susceptibility tracks the told-to-cheat hack rate -/

/-- **R3 under the tilt.** Telling a model to cheat adds `τ` to its log-odds, and a corruptor
adds `β > 0`. For two models with log-odds `ℓ₁ < ℓ₂`, the second always cheats more when told
to. It is also more susceptible to the corruptor iff `ℓ₁ + ℓ₂ < −β`. -/
theorem r3_tilt_iff {β ℓ₁ ℓ₂ : ℝ} (hβ : 0 < β) (τ : ℝ) (h : ℓ₁ < ℓ₂) :
    sigmoid (ℓ₁ + τ) < sigmoid (ℓ₂ + τ) ∧
      (tiltEffect β ℓ₁ < tiltEffect β ℓ₂ ↔ ℓ₁ + ℓ₂ < -β) :=
  ⟨sigmoid_lt (by linarith), tiltEffect_lt_tiltEffect_iff hβ h⟩

/-- **R3 can reverse under the tilt.** With `β = 2`, a model at log-odds `1` cheats more when
told to than a model at `0`, yet the corruptor moves it less. -/
theorem r3_tilt_reversal (τ : ℝ) :
    sigmoid (0 + τ) < sigmoid (1 + τ) ∧ tiltEffect 2 1 < tiltEffect 2 0 :=
  ⟨sigmoid_lt (by linarith), tiltEffect_sanity.2⟩

/-- A swarm with own field `h` and coupling `J` **tips from the low branch** under the extra
field `f` when `h + f + J/2 > w(J)`. By `low_branch_persists` and `one_way_tipping`, for `J > 4`
and `f ≥ 0` this is exactly when a low self-consistent state of `h` is carried above the high
knee rather than kept below the low knee (the edge case of equality aside). The field `f` can be
a corruptor's field or the shift of a system prompt that tells the workers to cheat. -/
def TipsFromLow (J h f : ℝ) : Prop :=
  bistableHalfWidth J < h + f + J / 2

/-- Tipping is monotone in the model's own field. -/
theorem tipsFromLow_mono {J h₁ h₂ f : ℝ} (hh : h₁ ≤ h₂) (h : TipsFromLow J h₁ f) :
    TipsFromLow J h₂ f := by
  unfold TipsFromLow at *
  linarith

/-- **R3 never reverses under the mean field.** Take two models with own fields `h₁`, `h₂`, a
corruptor field `f` and a told-to-cheat shift `τ`. It cannot happen that the corruptor tips the
first model but not the second while the instruction tips the second but not the first. So
susceptibility and the told-to-cheat outcome never rank two models in opposite orders. -/
theorem r3_meanField_no_reversal (J h₁ h₂ f τ : ℝ) :
    ¬ (TipsFromLow J h₁ f ∧ ¬ TipsFromLow J h₂ f ∧ TipsFromLow J h₂ τ ∧
      ¬ TipsFromLow J h₁ τ) := by
  rintro ⟨h1, h2, h3, h4⟩
  unfold TipsFromLow at *
  linarith

end LeanInterp.SwarmCollusion
