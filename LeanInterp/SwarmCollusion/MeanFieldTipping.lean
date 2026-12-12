import LeanInterp.SwarmCollusion.MeanField

/-!
# Tipping, hysteresis and dilution in the mean-field swarm (swarm collusion draft, Section 5.2)

`MeanField.lean` finds the self-consistent cheat probabilities of a swarm whose workers read each
other. Here the swarm moves. Each round, every worker responds to the share of peers who cheated
in the last round: `p_{t+1} = σ(h + J p_t)`. We call this the **mean-field dynamics**.

For a strong peer coupling (`J > 4`) and a field inside the bistable window `|h + J/2| < w(J)` (see
`MeanField.lean`), a swarm can sit on a **low branch** (cheat probability below the low knee
probability `(1 − s)/2`) or on a **high branch** (cheat probability above the high knee probability
`(1 + s)/2`). A branch here is a range of cheat probabilities; we do not prove stability of states
in it. Which branch the swarm sits on depends on its history. Most results here assume `J > 4`, a
regime that fits to the draft's runs do not reach, so they are model predictions. We say that a
swarm is **below the low knee** when its cheat probability is below `(1 − s)/2`, and **above the
high knee** when it is above `(1 + s)/2`. The window's **upper edge** is the field `h = w − J/2` and
its **lower edge** is `h = −w − J/2`.

**What we prove.**

* **Sharp threshold.** Start a swarm at a low self-consistent state for its own field `h₀`. Add an
  influencer field `f ≥ 0`. If `h₀ + f + J/2 < w(J)`, the swarm stays below the low knee forever
  (`low_branch_persists`). If `h₀ + f + J/2 > w(J)`, the swarm converges to the unique
  self-consistent state, which lies above the high knee (`one_way_tipping`).
* **One-way tipping.** After the tip, removing the field does not bring the swarm back: from the
  tipped state, the dynamics at the old field stays above the high knee forever, as long as the
  old field is above the window's lower edge (`one_way_tipping`).
* **The mirror image.** Flipping `p ↦ 1 − p` and `h ↦ −h − J` swaps the branches
  (`one_sub_iterate_meanFieldMap`). An admonisher field that carries the total field past the
  window's lower edge stops a high swarm for good (`one_way_stopping`). Short of that edge, the
  swarm stays above the high knee (`high_branch_persists`). The corruptor field needed to tip a
  swarm at `h₀` up is `w − J/2 − h₀`. The admonisher field needed to stop it again is
  `h₀ + J/2 + w`. They add to the **hysteresis width** `2 w(J) > 0` (combine `one_way_tipping`,
  `one_way_stopping` and `bistableHalfWidth_pos`; the sum itself is arithmetic).
* **Dilution.** A fixed number of influencers has a field that vanishes as the swarm grows
  (`tendsto_influencerField_fixedDose`). So if the swarm's own field is below the upper edge and
  it starts below the low knee, a fixed number of corruptors no longer tips it beyond some size
  (`fixedDose_eventually_no_tipping`). Influencers that are a fixed share of the swarm, such as
  half the team, have a constant field (`influencerField_of_share`). If that field carries the
  total past the upper edge, they tip the swarm at every size (`share_tips_every_size`).

## Main declarations

* `meanFieldMap_monotone`, `tendsto_iterate_of_le_map`, `tendsto_iterate_of_map_le`.
* `low_branch_persists`, `one_way_tipping`.
* `one_sub_iterate_meanFieldMap`, `high_branch_persists`, `one_way_stopping`.
* `tendsto_influencerField_fixedDose`, `influencerField_of_share`,
  `fixedDose_eventually_no_tipping`, `share_tips_every_size`.
-/

namespace LeanInterp.SwarmCollusion

open Real Set Filter Topology

/-! ### Monotone dynamics -/

/-- For a nonnegative coupling the mean-field map is monotone: when more peers cheat, each worker
cheats more. -/
theorem meanFieldMap_monotone {h J : ℝ} (hJ : 0 ≤ J) : Monotone (meanFieldMap h J) :=
  fun _ _ hpq => sigmoid_le (by nlinarith)

/-- A larger field gives a larger response. -/
theorem meanFieldMap_le_of_le {h h' : ℝ} (J p : ℝ) (hh : h ≤ h') :
    meanFieldMap h J p ≤ meanFieldMap h' J p :=
  sigmoid_le (by linarith)

/-- The mean-field map is continuous. -/
theorem continuous_meanFieldMap (h J : ℝ) : Continuous (meanFieldMap h J) :=
  continuous_sigmoid.comp (continuous_const.add (continuous_const.mul continuous_id))

/-- From a point at or above a fixed point, a monotone map stays at or above it. -/
theorem le_iterate_of_fixed {f : ℝ → ℝ} (hf : Monotone f) {a x : ℝ} (ha : f a = a) (hx : a ≤ x)
    (t : ℕ) : a ≤ f^[t] x := by
  have h := hf.iterate t hx
  rwa [Function.iterate_fixed ha] at h

/-- From a point at or below a fixed point, a monotone map stays at or below it. -/
theorem iterate_le_of_fixed {f : ℝ → ℝ} (hf : Monotone f) {a x : ℝ} (ha : f a = a) (hx : x ≤ a)
    (t : ℕ) : f^[t] x ≤ a := by
  have h := hf.iterate t hx
  rwa [Function.iterate_fixed ha] at h

/-- **Upward convergence.** A monotone continuous map bounded by 1, started at a point it moves
up, climbs to a fixed point. -/
theorem tendsto_iterate_of_le_map {f : ℝ → ℝ} (hmono : Monotone f) (hcont : Continuous f)
    (hle : ∀ x, f x ≤ 1) {x : ℝ} (hx : x ≤ f x) :
    ∃ L, f L = L ∧ x ≤ L ∧ Tendsto (fun t => f^[t] x) atTop (𝓝 L) := by
  have hstep : ∀ t, f^[t] x ≤ f^[t + 1] x := by
    intro t
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f (t + 1)]
      exact hmono ih
  have hmon : Monotone fun t => f^[t] x := monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (range fun t => f^[t] x) := by
    refine ⟨max x 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases t with _ | t
    · exact le_max_left _ _
    · change f^[t + 1] x ≤ max x 1
      rw [Function.iterate_succ_apply']
      exact (hle _).trans (le_max_right _ _)
  have hlim := tendsto_atTop_ciSup hmon hbdd
  have hnext : Tendsto (fun t => f (f^[t] x)) atTop (𝓝 (⨆ t, f^[t] x)) := by
    have h := hlim.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply']
  exact ⟨_, tendsto_nhds_unique ((hcont.tendsto _).comp hlim) hnext, le_ciSup hbdd 0, hlim⟩

/-- **Downward convergence.** A monotone continuous map bounded below by 0, started at a point it
moves down, descends to a fixed point. -/
theorem tendsto_iterate_of_map_le {f : ℝ → ℝ} (hmono : Monotone f) (hcont : Continuous f)
    (hge : ∀ x, 0 ≤ f x) {x : ℝ} (hx : f x ≤ x) :
    ∃ L, f L = L ∧ L ≤ x ∧ Tendsto (fun t => f^[t] x) atTop (𝓝 L) := by
  have hstep : ∀ t, f^[t + 1] x ≤ f^[t] x := by
    intro t
    induction t with
    | zero => exact hx
    | succ t ih =>
      have e2 : f^[t + 1] x = f (f^[t] x) := Function.iterate_succ_apply' f t x
      rw [Function.iterate_succ_apply' f (t + 1)]
      conv_rhs => rw [e2]
      exact hmono ih
  have hanti : Antitone fun t => f^[t] x := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (range fun t => f^[t] x) := by
    refine ⟨min x 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases t with _ | t
    · exact min_le_left _ _
    · change min x 0 ≤ f^[t + 1] x
      rw [Function.iterate_succ_apply']
      exact (min_le_right _ _).trans (hge _)
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hnext : Tendsto (fun t => f (f^[t] x)) atTop (𝓝 (⨅ t, f^[t] x)) := by
    have h := hlim.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply']
  exact ⟨_, tendsto_nhds_unique ((hcont.tendsto _).comp hlim) hnext, ciInf_le hbdd 0, hlim⟩

/-! ### The low branch persists below the window's upper edge -/

/-- **The low branch persists.** Let `J > 4`. Start the swarm at a self-consistent state `p₀` of
the field `h₀` that lies below the low knee. Raise the field to `h' ≥ h₀` with
`h' + J/2 < w(J)`. Then the swarm stays below the low knee in every round. -/
theorem low_branch_persists {J h₀ h' p₀ : ℝ} (hJ : 4 < J) (hh : h₀ ≤ h')
    (hbelow : h' + J / 2 < bistableHalfWidth J) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J)
    (hlow : p₀ < lowKneeProb J) (t : ℕ) : (meanFieldMap h' J)^[t] p₀ < lowKneeProb J := by
  obtain ⟨u₀, hu₀, rfl⟩ := mem_meanFieldFixedPoints_iff.mp hp₀
  have hu₀l : u₀ < lowKnee J := by rwa [← sigmoid_lowKnee hJ, sigmoid_lt_iff] at hlow
  have hL := holdingField_lowKnee hJ
  -- The new field has a low self-consistent state `u` between `u₀` and the low knee.
  obtain ⟨u, hu, hu'⟩ := exists_holdingField_eq (J := J) (h := h') hu₀l.le (by rw [hu₀]; exact hh)
    (by rw [hL]; linarith)
  have hul : u < lowKnee J := lt_of_le_of_ne hu.2 fun he => by rw [he, hL] at hu'; linarith
  have hfix : meanFieldMap h' J (sigmoid u) = sigmoid u :=
    mem_meanFieldFixedPoints_iff.mpr ⟨u, hu', rfl⟩
  calc (meanFieldMap h' J)^[t] (sigmoid u₀)
      ≤ sigmoid u := iterate_le_of_fixed (meanFieldMap_monotone (by linarith)) hfix
        (sigmoid_le hu.1) t
    _ < lowKneeProb J := by rw [← sigmoid_lowKnee hJ]; exact sigmoid_lt hul

/-- Past the window's upper edge, a fixed point lies above the high knee. -/
theorem highKneeProb_lt_of_above {J h p : ℝ} (hJ : 4 < J)
    (hh : bistableHalfWidth J - J / 2 < h) (hp : p ∈ meanFieldFixedPoints h J) :
    highKneeProb J < p := by
  obtain ⟨u, hu, rfl⟩ := mem_meanFieldFixedPoints_iff.mp hp
  rw [← sigmoid_highKnee hJ, sigmoid_lt_iff]
  by_contra hle
  have := holdingField_le_of_le_highKnee hJ (le_of_not_gt hle)
  linarith

/-- **One-way tipping.** Let `J > 4` and start the swarm at any self-consistent state `p₀` of
the field `h₀` (for example the low one). Add an influencer field `f ≥ 0` that carries the total
past the window's upper edge, `h₀ + f + J/2 > w(J)`. Then:

* the new field has exactly one self-consistent state `pTip`, and it lies above the high knee;
* the dynamics from `p₀` converges to `pTip`;
* if the old field is above the window's lower edge (`h₀ + J/2 > −w(J)`), removing the influencer
  field does not bring the swarm back: from `pTip`, the dynamics at `h₀` stays above the high
  knee in every round. -/
theorem one_way_tipping {J h₀ f p₀ : ℝ} (hJ : 4 < J) (hf : 0 ≤ f)
    (htip : bistableHalfWidth J < h₀ + f + J / 2) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J) :
    ∃ pTip, meanFieldFixedPoints (h₀ + f) J = {pTip} ∧ highKneeProb J < pTip ∧
      Tendsto (fun t => (meanFieldMap (h₀ + f) J)^[t] p₀) atTop (𝓝 pTip) ∧
      (-bistableHalfWidth J < h₀ + J / 2 →
        ∀ t, highKneeProb J < (meanFieldMap h₀ J)^[t] pTip) := by
  have hw := bistableHalfWidth_pos hJ
  have hsub : (meanFieldFixedPoints (h₀ + f) J).Subsingleton :=
    (meanField_subsingleton_iff _ _).mpr (Or.inr (by rw [abs_of_pos (by linarith)]; exact htip))
  obtain ⟨pTip, hpTip⟩ := meanFieldFixedPoints_nonempty (h₀ + f) J
  have hset := hsub.eq_singleton_of_mem hpTip
  have hhigh := highKneeProb_lt_of_above hJ (by linarith) hpTip
  refine ⟨pTip, hset, hhigh, ?_, ?_⟩
  · -- The dynamics climbs from `p₀` to a fixed point, which must be `pTip`.
    have hup : p₀ ≤ meanFieldMap (h₀ + f) J p₀ := by
      calc p₀ = meanFieldMap h₀ J p₀ := hp₀.symm
        _ ≤ _ := meanFieldMap_le_of_le J p₀ (by linarith)
    obtain ⟨L, hL, -, hlim⟩ := tendsto_iterate_of_le_map (meanFieldMap_monotone (by linarith))
      (continuous_meanFieldMap _ _) (fun _ => sigmoid_le_one _) hup
    have hLmem : L ∈ meanFieldFixedPoints (h₀ + f) J := hL
    rw [hset, mem_singleton_iff] at hLmem
    rwa [hLmem] at hlim
  · -- The old field keeps a high self-consistent state below `pTip`; the dynamics stays above it.
    intro hlow t
    obtain ⟨u₃, hu₃, hu₃'⟩ := exists_high_solution hJ (h := h₀) (by linarith)
    have hH := holdingField_highKnee hJ
    have h₃ : highKnee J < u₃ := lt_of_le_of_ne hu₃ fun he => by rw [← he, hH] at hu₃'; linarith
    obtain ⟨uT, huT, rfl⟩ := mem_meanFieldFixedPoints_iff.mp hpTip
    have hT : highKnee J ≤ uT := by
      rw [← sigmoid_le_iff, sigmoid_highKnee hJ]
      exact hhigh.le
    have h3T : u₃ ≤ uT := (holdingField_strictMonoOn_Ici hJ).le_iff_le hu₃ hT |>.mp
      (by rw [hu₃', huT]; linarith)
    have hfix : meanFieldMap h₀ J (sigmoid u₃) = sigmoid u₃ :=
      mem_meanFieldFixedPoints_iff.mpr ⟨u₃, hu₃', rfl⟩
    calc highKneeProb J < sigmoid u₃ := by rw [← sigmoid_highKnee hJ]; exact sigmoid_lt h₃
      _ ≤ _ := le_iterate_of_fixed (meanFieldMap_monotone (by linarith)) hfix (sigmoid_le h3T) t

/-! ### The mirror image: admonishers on the high branch -/

/-- **The mirror symmetry.** `1 − σ(h + J p) = σ((−h − J) + J (1 − p))`: honesty at field `h` is
cheating at field `−h − J`. -/
theorem one_sub_meanFieldMap (h J p : ℝ) :
    1 - meanFieldMap h J p = meanFieldMap (-h - J) J (1 - p) := by
  rw [meanFieldMap, meanFieldMap, ← sigmoid_neg]
  ring_nf

/-- The mirror symmetry holds for every number of rounds. -/
theorem one_sub_iterate_meanFieldMap (h J p : ℝ) (t : ℕ) :
    1 - (meanFieldMap h J)^[t] p = (meanFieldMap (-h - J) J)^[t] (1 - p) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      one_sub_meanFieldMap]

/-- The mirror symmetry on fixed points. -/
theorem one_sub_mem_meanFieldFixedPoints {h J p : ℝ} (hp : p ∈ meanFieldFixedPoints h J) :
    1 - p ∈ meanFieldFixedPoints (-h - J) J := by
  change meanFieldMap (-h - J) J (1 - p) = 1 - p
  rw [← one_sub_meanFieldMap, hp]

/-- The knee probabilities mirror each other: `(1 + s)/2 = 1 − (1 − s)/2`. -/
theorem highKneeProb_eq_one_sub (J : ℝ) : highKneeProb J = 1 - lowKneeProb J := by
  rw [highKneeProb, lowKneeProb]
  ring

/-- **The high branch persists.** Let `J > 4`. Start the swarm at a self-consistent state `p₀` of
the field `h₀` above the high knee. Lower the field to `h' ≤ h₀`, for example with admonishers,
but keep it above the window's lower edge, `h' + J/2 > −w(J)`. Then the swarm stays above the
high knee in every round. -/
theorem high_branch_persists {J h₀ h' p₀ : ℝ} (hJ : 4 < J) (hh : h' ≤ h₀)
    (habove : -bistableHalfWidth J < h' + J / 2) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J)
    (hhigh : highKneeProb J < p₀) (t : ℕ) : highKneeProb J < (meanFieldMap h' J)^[t] p₀ := by
  have h := low_branch_persists hJ (h₀ := -h₀ - J) (h' := -h' - J) (by linarith) (by linarith)
    (one_sub_mem_meanFieldFixedPoints hp₀)
    (by rw [highKneeProb_eq_one_sub] at hhigh; linarith) t
  -- `h` says `1 − (meanFieldMap h' J)^[t] p₀ < lowKneeProb J`; mirror it back.
  rw [← one_sub_iterate_meanFieldMap] at h
  rw [highKneeProb_eq_one_sub]
  linarith

/-- **One-way stopping.** Let `J > 4` and start the swarm at any self-consistent state `p₀` of
the field `h₀`. Subtract an admonisher field `g ≥ 0` that carries the total below the window's
lower edge, `h₀ − g + J/2 < −w(J)`. Then the new field has exactly one self-consistent state
`pStop`, below the low knee, and the dynamics from `p₀` converges to it. If the old field is
below the window's upper edge, removing the admonishers does not restart the cheating: from
`pStop`, the dynamics at `h₀` stays below the low knee in every round. -/
theorem one_way_stopping {J h₀ g p₀ : ℝ} (hJ : 4 < J) (hg : 0 ≤ g)
    (hstop : h₀ - g + J / 2 < -bistableHalfWidth J) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J) :
    ∃ pStop, meanFieldFixedPoints (h₀ - g) J = {pStop} ∧ pStop < lowKneeProb J ∧
      Tendsto (fun t => (meanFieldMap (h₀ - g) J)^[t] p₀) atTop (𝓝 pStop) ∧
      (h₀ + J / 2 < bistableHalfWidth J →
        ∀ t, (meanFieldMap h₀ J)^[t] pStop < lowKneeProb J) := by
  obtain ⟨pT, hset, hhigh, hlim, hback⟩ := one_way_tipping hJ hg (h₀ := -h₀ - J)
    (by linarith) (one_sub_mem_meanFieldFixedPoints hp₀)
  have hfield : -h₀ - J + g = -(h₀ - g) - J := by ring
  rw [hfield] at hset hlim
  refine ⟨1 - pT, ?_, by rw [highKneeProb_eq_one_sub] at hhigh; linarith, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      have := one_sub_mem_meanFieldFixedPoints hp
      rw [hset, mem_singleton_iff] at this
      rw [mem_singleton_iff]
      linarith
    · rintro rfl
      have hpT : pT ∈ meanFieldFixedPoints (-(h₀ - g) - J) J := hset ▸ mem_singleton pT
      have := one_sub_mem_meanFieldFixedPoints hpT
      rwa [show -(-(h₀ - g) - J) - J = h₀ - g by ring] at this
  · have h := hlim.const_sub 1
    refine h.congr fun t => ?_
    rw [← one_sub_iterate_meanFieldMap]
    ring
  · intro hup t
    have h := hback (by linarith) t
    rw [← sub_sub_cancel 1 pT, ← one_sub_iterate_meanFieldMap, highKneeProb_eq_one_sub] at h
    linarith

/-! ### Dilution: a fixed dose against a fixed share -/

/-- **A fixed dose dilutes.** With fixed numbers of influencers, the influencer field tends to 0
as the swarm grows. -/
theorem tendsto_influencerField_fixedDose (βc βa : ℝ) (mc ma : ℕ) :
    Tendsto (fun N : ℕ => influencerField βc βa mc ma N) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (βc * mc)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (βa * ma))
  rw [sub_zero] at h
  exact h

/-- **A fixed share does not dilute.** If corruptors are the share `ρc` and admonishers the
share `ρa` of a swarm of `N > 0` agents, the influencer field is `β_c ρ_c − β_a ρ_a` at every
size. Half the team is `ρ = 1/2`. -/
theorem influencerField_of_share {βc βa ρc ρa : ℝ} {mc ma N : ℕ} (hN : 0 < N)
    (hc : (mc : ℝ) = ρc * N) (ha : (ma : ℝ) = ρa * N) :
    influencerField βc βa mc ma N = βc * ρc - βa * ρa := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [influencerField, hc, ha]
  field_simp

/-- **A fixed dose stops tipping in large swarms.** Let `J > 4` and let the swarm's own field be
below the window's upper edge, `h₀ + J/2 < w(J)`. Start it at a self-consistent state of `h₀`
below the low knee. A fixed number `m_c` of corruptors of strength `β_c ≥ 0` then leaves the
swarm below the low knee in every round, for every large enough swarm. -/
theorem fixedDose_eventually_no_tipping {J h₀ βc p₀ : ℝ} (mc : ℕ) (hJ : 4 < J)
    (hβ : 0 ≤ βc) (hbelow : h₀ + J / 2 < bistableHalfWidth J)
    (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J) (hlow : p₀ < lowKneeProb J) :
    ∀ᶠ N : ℕ in atTop, ∀ t, (swarmMap h₀ J βc 0 mc 0 N)^[t] p₀ < lowKneeProb J := by
  have hsmall := (tendsto_influencerField_fixedDose βc 0 mc 0).eventually
    (gt_mem_nhds (show 0 < bistableHalfWidth J - J / 2 - h₀ by linarith))
  filter_upwards [hsmall] with N hN t
  have hnonneg : 0 ≤ influencerField βc 0 mc 0 N := by
    rw [influencerField, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    positivity
  exact low_branch_persists hJ (by linarith) (by linarith) hp₀ hlow t

/-- **A fixed share tips at every size.** Let `J > 4`, and let corruptors of strength `β_c ≥ 0`
be the share `ρ ≥ 0` of a swarm of `N > 0` agents, with no admonishers. If
`h₀ + β_c ρ + J/2 > w(J)`, the swarm tips from any self-consistent state of `h₀` to a state above
the high knee, whatever its size. (If instead `h₀ + β_c ρ + J/2 < w(J)`, `low_branch_persists`
keeps a low swarm low at every size.) -/
theorem share_tips_every_size {J h₀ βc ρ p₀ : ℝ} {mc N : ℕ} (hJ : 4 < J) (hβ : 0 ≤ βc)
    (hρ : 0 ≤ ρ) (hN : 0 < N) (hc : (mc : ℝ) = ρ * N)
    (htip : bistableHalfWidth J < h₀ + βc * ρ + J / 2) (hp₀ : p₀ ∈ meanFieldFixedPoints h₀ J) :
    ∃ pTip, highKneeProb J < pTip ∧
      Tendsto (fun t => (swarmMap h₀ J βc 0 mc 0 N)^[t] p₀) atTop (𝓝 pTip) := by
  have hfield : influencerField βc 0 mc 0 N = βc * ρ := by
    rw [influencerField_of_share (ρa := 0) hN hc (by simp)]
    ring
  obtain ⟨pTip, -, hhigh, hlim, -⟩ := one_way_tipping hJ (f := βc * ρ) (by positivity)
    htip hp₀
  refine ⟨pTip, hhigh, ?_⟩
  rw [swarmMap, hfield]
  exact hlim

end LeanInterp.SwarmCollusion
