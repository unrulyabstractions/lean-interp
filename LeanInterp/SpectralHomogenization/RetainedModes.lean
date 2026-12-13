import LeanInterp.Bridges.HomogenizationPopulationsXeno
import LeanInterp.Bridges.HomogenizationOvershootLimit

/-!
# What survives shrinks: retained-mode counts against graded effective rank

An iterated linear map keeps its large-eigenvalue modes and damps the rest. Does "the effective
rank of what survives" fall? We prove target S12 of the spectral design. The answer depends on
the measure.

* **Powers of the map's own spectrum.** Let `a` be the positive spectrum of the map. After `m`
  steps it is `aᵐ`. Normalized, `aᵐ / ∑ aᵐ` is the library's tilt of the uniform law with reward
  `log a` (`spectralEscort`). Its **participation ratio** `(∑ aᵐ)² / ∑ a²ᵐ` and its exponential
  entropy both fall as `m` grows (`participationRatio_pow_antitone`,
  `expEntropy_pow_antitone`). Both tend to the number of modes of largest eigenvalue
  (`tendsto_participationRatio_pow`, `tendsto_expEntropy_pow`).
* **Threshold counts.** The number `N_δ(t)` of modes with `sₖᵗ ≥ δ` falls with `t`
  (`retainedCount_antitone`). It ends at the number of modes with `sₖ = 1`
  (`eventually_retainedCount_eq`). For a filter `F(P)` with `F` a generating function, every
  `sₖ = F(λₖ)` lies in `[0, 1]` (`eval_mem_Icc_of_pgf`).
* **Graded measures of a behavior field can rise.** A field with mode energies `(1, 100)`,
  damped by `(1, 1/4)` per step, has participation ratio about `1.02`, then `1.91` at step 3,
  then `1.19` at step 5 (`participationRatio_not_monotone_example`). The low-energy mode
  catches up before the high-energy mode dies.

## Main declarations

* `uniformWeight`, `spectralEscort`, `energyParticipationRatio`, `retainedCount`.
* `participationRatio_pow_antitone`, `expEntropy_pow_antitone`,
  `tendsto_participationRatio_pow`, `tendsto_expEntropy_pow`.
* `retainedCount_antitone`, `eventually_retainedCount_eq`, `eval_mem_Icc_of_pgf`.
* `participationRatio_not_monotone_example`.
-/

namespace LeanInterp.SpectralHomogenization

open Finset Real Filter Topology LeanInterp LeanInterp.Bridges

/-- **The participation ratio** `(∑ eₖ)² / ∑ eₖ²` of nonnegative mode energies `e`: the number of
equally strong modes that would give the same spread. -/
noncomputable def energyParticipationRatio {ι : Type*} [Fintype ι] (e : ι → ℝ) : ℝ :=
  (∑ k, e k) ^ 2 / ∑ k, e k ^ 2

section Escort

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}

variable (ι) in
/-- The uniform weight `1/d` on `d` modes. -/
noncomputable def uniformWeight : ι → ℝ := fun _ => 1 / Fintype.card ι

/-- The uniform weight is positive. -/
theorem uniformWeight_pos (k : ι) : 0 < uniformWeight ι k :=
  one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- The uniform weight is a probability vector. -/
theorem uniformWeight_isProbabilityVector : IsProbabilityVector (uniformWeight ι) := by
  refine ⟨fun k => (uniformWeight_pos k).le, ?_⟩
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- **The escort of a spectrum**: `aᵐ / ∑ aᵐ`, the tilt of the uniform law with reward `log a`
at strength `m`. -/
noncomputable def spectralEscort (a : ι → ℝ) (m : ℝ) : ι → ℝ :=
  tilt (uniformWeight ι) (fun k => log (a k)) m

/-- The escort written with powers: `aₖᵐ / ∑ⱼ aⱼᵐ`. -/
theorem spectralEscort_eq (ha : ∀ k, 0 < a k) (m : ℝ) (k : ι) :
    spectralEscort a m k = a k ^ m / ∑ j, a j ^ m := by
  have hpow : ∀ j, a j ^ m = exp (m * log (a j)) := fun j => by
    rw [rpow_def_of_pos (ha j), mul_comm]
  have hd : (1 / Fintype.card ι : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [spectralEscort, tilt_eq, tiltNorm]
  simp only [uniformWeight, hpow, ← mul_sum]
  exact mul_div_mul_left _ _ hd

/-- The participation ratio of the powers is one over the collision sum of the escort. -/
theorem energyParticipationRatio_rpow (ha : ∀ k, 0 < a k) (m : ℝ) :
    energyParticipationRatio (fun k => a k ^ m) = 1 / ∑ k, spectralEscort a m k ^ 2 := by
  simp only [energyParticipationRatio, spectralEscort_eq ha, div_pow, ← sum_div, one_div_div]

/-- The collision sum of the escort: `∑ qₖ² = (1/d) Z(2m) / Z(m)²`, with `Z` the tilt
normalizer. -/
theorem sum_sq_spectralEscort (m : ℝ) :
    ∑ k, spectralEscort a m k ^ 2 =
      uniformWeight ι (Classical.arbitrary ι) *
        (tiltNorm (uniformWeight ι) (fun k => log (a k)) (2 * m) /
          tiltNorm (uniformWeight ι) (fun k => log (a k)) m ^ 2) := by
  have hterm : ∀ k, spectralEscort a m k ^ 2 =
      uniformWeight ι (Classical.arbitrary ι) *
        (uniformWeight ι k * exp (2 * m * log (a k))) /
          tiltNorm (uniformWeight ι) (fun k => log (a k)) m ^ 2 := fun k => by
    rw [spectralEscort, tilt_eq, div_pow, mul_pow, sq (exp _), ← exp_add]
    simp only [uniformWeight]
    ring_nf
  rw [sum_congr rfl fun k _ => hterm k, ← sum_div, ← mul_sum, mul_div_assoc]
  rfl

omit [Nonempty ι] in
/-- The derivative of `log Z(t)` is the tilted mean of the reward. -/
theorem hasDerivAt_log_tiltNorm {P : ι → ℝ} (hP : IsProbabilityVector P) (r : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => log (tiltNorm P r s)) (tiltMean P r t) t := by
  have h := (hasDerivAt_tiltNorm P r t).log (tiltNorm_pos hP r t).ne'
  rwa [← tiltMean_eq] at h

/-- **The collision sum of the escort rises with the power.** `m ↦ ∑ qₖ(m)²` is nondecreasing on
`m ≥ 0`. Its logarithm has derivative `2 (E_{2m}[log a] − E_m[log a]) ≥ 0`, because the tilted
mean rises with the strength (`tiltMean_mono`). -/
theorem sum_sq_spectralEscort_monotoneOn :
    MonotoneOn (fun m => ∑ k, spectralEscort a m k ^ 2) (Set.Ici 0) := by
  have hP := uniformWeight_isProbabilityVector (ι := ι)
  have hN := tiltNorm_pos hP (fun k => log (a k))
  have hψ : ∀ m, HasDerivAt
      (fun m => log (tiltNorm (uniformWeight ι) (fun k => log (a k)) (2 * m)) -
        2 * log (tiltNorm (uniformWeight ι) (fun k => log (a k)) m))
      (2 * tiltMean (uniformWeight ι) (fun k => log (a k)) (2 * m) -
        2 * tiltMean (uniformWeight ι) (fun k => log (a k)) m) m := fun m => by
    have h1 := (hasDerivAt_log_tiltNorm hP (fun k => log (a k)) (2 * m)).comp m
      ((hasDerivAt_id m).const_mul 2)
    have h2 := (hasDerivAt_log_tiltNorm hP (fun k => log (a k)) m).const_mul 2
    convert h1.sub h2 using 1
    · rfl
    · ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun m _ => (hψ m).continuousAt.continuousWithinAt) (fun m _ => (hψ m).hasDerivWithinAt)
    fun m hm => by
      rw [interior_Ici, Set.mem_Ioi] at hm
      have := tiltMean_mono hP (fun k => log (a k)) (show m ≤ 2 * m by linarith)
      linarith
  have hform : ∀ m, ∑ k, spectralEscort a m k ^ 2 = uniformWeight ι (Classical.arbitrary ι) *
      exp (log (tiltNorm (uniformWeight ι) (fun k => log (a k)) (2 * m)) -
        2 * log (tiltNorm (uniformWeight ι) (fun k => log (a k)) m)) := fun m => by
    have h2 : 2 * log (tiltNorm (uniformWeight ι) (fun k => log (a k)) m) =
        log (tiltNorm (uniformWeight ι) (fun k => log (a k)) m ^ 2) := by
      rw [log_pow]
      norm_num
    rw [sum_sq_spectralEscort, h2, exp_sub, exp_log (hN _), exp_log (pow_pos (hN _) 2)]
  intro m hm m' hm' hle
  simp only [hform]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hmono hm hm' hle))
    (uniformWeight_pos _).le

/-- The collision sum of the escort is positive. -/
theorem sum_sq_spectralEscort_pos (m : ℝ) : 0 < ∑ k, spectralEscort a m k ^ 2 := by
  rw [sum_sq_spectralEscort]
  have hN := tiltNorm_pos (uniformWeight_isProbabilityVector (ι := ι)) (fun k => log (a k))
  exact mul_pos (uniformWeight_pos _) (div_pos (hN _) (pow_pos (hN _) 2))

/-- **S12 (a), the participation ratio of powers falls.** For a positive spectrum `a`,
`m ↦ (∑ aᵐ)² / ∑ a²ᵐ` is nonincreasing on `m ≥ 0`. -/
theorem participationRatio_pow_antitone (ha : ∀ k, 0 < a k) :
    AntitoneOn (fun m : ℝ => energyParticipationRatio (fun k => a k ^ m)) (Set.Ici 0) := by
  intro m hm m' hm' hle
  simp only [energyParticipationRatio_rpow ha]
  exact one_div_le_one_div_of_le (sum_sq_spectralEscort_pos m)
    (sum_sq_spectralEscort_monotoneOn hm hm' hle)

/-- The entropy of the escort: `H(qₘ) = log(d Z(m)) − m E_m[log a]`. -/
theorem shannonEntropy_spectralEscort (m : ℝ) :
    shannonEntropy (spectralEscort a m) =
      log (Fintype.card ι * tiltNorm (uniformWeight ι) (fun k => log (a k)) m) -
        m * tiltMean (uniformWeight ι) (fun k => log (a k)) m := by
  have hP := uniformWeight_isProbabilityVector (ι := ι)
  have hN := tiltNorm_pos hP (fun k => log (a k)) m
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlog : ∀ k, log (spectralEscort a m k) = m * log (a k) -
      log (Fintype.card ι * tiltNorm (uniformWeight ι) (fun k => log (a k)) m) := by
    intro k
    rw [spectralEscort, tilt_eq, log_div (mul_pos (uniformWeight_pos k) (exp_pos _)).ne' hN.ne',
      log_mul (uniformWeight_pos k).ne' (exp_pos _).ne', log_exp, log_mul hd.ne' hN.ne']
    simp only [uniformWeight, one_div, log_inv]
    ring
  set L := log (Fintype.card ι * tiltNorm (uniformWeight ι) (fun k => log (a k)) m)
  have hsum : ∑ k, spectralEscort a m k = 1 := (tilt_isProbabilityVector hP _ m).2
  calc shannonEntropy (spectralEscort a m)
      = ∑ k, (L * spectralEscort a m k - m * (spectralEscort a m k * log (a k))) :=
        sum_congr rfl fun k _ => by rw [negMulLog, hlog]; ring
    _ = L * ∑ k, spectralEscort a m k - m * ∑ k, spectralEscort a m k * log (a k) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    _ = L - m * tiltMean (uniformWeight ι) (fun k => log (a k)) m := by
        rw [hsum, mul_one]
        rfl

/-- **S12 (a), the exponential entropy of powers falls.** For a positive spectrum `a`,
`m ↦ exp H(aᵐ / ∑ aᵐ)` is nonincreasing on `m ≥ 0`. The entropy has derivative `−m Var_m[log a]`
(the fluctuation-response identity `hasDerivAt_tiltMean`). -/
theorem expEntropy_pow_antitone :
    AntitoneOn (fun m => exp (shannonEntropy (spectralEscort a m))) (Set.Ici 0) := by
  have hP := uniformWeight_isProbabilityVector (ι := ι)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hH : ∀ m, HasDerivAt
      (fun m => log (Fintype.card ι * tiltNorm (uniformWeight ι) (fun k => log (a k)) m) -
        m * tiltMean (uniformWeight ι) (fun k => log (a k)) m)
      (-(m * tiltVar (uniformWeight ι) (fun k => log (a k)) m)) m := fun m => by
    have h1 : HasDerivAt
        (fun s => log (Fintype.card ι * tiltNorm (uniformWeight ι) (fun k => log (a k)) s))
        (tiltMean (uniformWeight ι) (fun k => log (a k)) m) m := by
      have h := ((hasDerivAt_tiltNorm (uniformWeight ι) (fun k => log (a k)) m).const_mul
        (Fintype.card ι : ℝ)).log (mul_pos hd (tiltNorm_pos hP _ m)).ne'
      rw [tiltMean_eq]
      convert h using 1
      field_simp
    have h2 := (hasDerivAt_id' m).mul (hasDerivAt_tiltMean hP (fun k => log (a k)) m)
    convert h1.sub h2 using 1
    ring
  have hvar : ∀ m, 0 ≤ tiltVar (uniformWeight ι) (fun k => log (a k)) m := fun m => by
    have hq := tilt_isProbabilityVector hP (fun k => log (a k)) m
    rw [tiltVar, tiltMean, variance_eq_sum_sq hq]
    exact sum_nonneg fun k _ => mul_nonneg (hq.1 k) (sq_nonneg _)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (fun m _ => (hH m).continuousAt.continuousWithinAt) (fun m _ => (hH m).hasDerivWithinAt)
    fun m hm => by
      rw [interior_Ici, Set.mem_Ioi] at hm
      have := mul_nonneg hm.le (hvar m)
      linarith
  intro m hm m' hm' hle
  simp only [shannonEntropy_spectralEscort]
  exact exp_le_exp.2 (hanti hm hm' hle)

/-! ### The limits: the number of top modes -/

/-- The number of modes that attain the top eigenvalue `A`. -/
noncomputable def topCount (a : ι → ℝ) (A : ℝ) : ℕ := (univ.filter fun k => a k = A).card

/-- The escort tends to the uniform law on the top modes. -/
theorem tendsto_spectralEscort (ha : ∀ k, 0 < a k) {A : ℝ} (hA : ∀ k, a k ≤ A)
    (hAt : ∃ k, a k = A) (k : ι) :
    Tendsto (fun m => spectralEscort a m k) atTop
      (𝓝 (if a k = A then 1 / (topCount a A : ℝ) else 0)) := by
  obtain ⟨k0, hk0⟩ := hAt
  have hlim := tendsto_tilt_atTop (P := uniformWeight ι) uniformWeight_pos
    (r := fun k => log (a k)) (M := log A) (fun j => log_le_log (ha j) (hA j)) ⟨k0, by rw [hk0]⟩ k
  have hiff : ∀ j, log (a j) = log A ↔ a j = A := fun j =>
    ⟨fun h => log_injOn_pos (Set.mem_Ioi.2 (ha j)) (Set.mem_Ioi.2 (hk0 ▸ ha k0)) h,
      fun h => by rw [h]⟩
  have hmass : argmaxMass (uniformWeight ι) (fun k => log (a k)) (log A) =
      topCount a A / Fintype.card ι := by
    simp only [argmaxMass, hiff, uniformWeight, topCount, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hc : (topCount a A : ℝ) ≠ 0 := by
    simp only [topCount, Nat.cast_ne_zero, ne_eq, card_eq_zero, filter_eq_empty_iff, not_forall,
      not_not]
    exact ⟨k0, mem_univ _, hk0⟩
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  convert hlim using 2
  · rfl
  · rw [argmaxCond, hmass]
    by_cases h : a k = A
    · simp only [h, ↓reduceIte, uniformWeight]
      field_simp
    · simp only [h, ↓reduceIte, mt (hiff k).1 h, zero_div]

omit [Nonempty ι] in
/-- The collision sum of the uniform law on `c` top modes is `1/c`. -/
theorem sum_sq_top (A : ℝ) (hc : (topCount a A : ℝ) ≠ 0) :
    ∑ k, (if a k = A then 1 / (topCount a A : ℝ) else 0) ^ 2 = 1 / topCount a A := by
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ← sum_filter,
    sum_const, nsmul_eq_mul]
  simp only [topCount] at hc ⊢
  field_simp

/-- **S12 (a), the participation ratio tends to the top multiplicity.** -/
theorem tendsto_participationRatio_pow (ha : ∀ k, 0 < a k) {A : ℝ} (hA : ∀ k, a k ≤ A)
    (hAt : ∃ k, a k = A) :
    Tendsto (fun m : ℝ => energyParticipationRatio (fun k => a k ^ m)) atTop
      (𝓝 (topCount a A)) := by
  obtain ⟨k0, hk0⟩ := hAt
  have hc : (topCount a A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨k0, by simp [hk0]⟩)
  have hsum := tendsto_finsetSum univ fun k _ =>
    (tendsto_spectralEscort ha hA ⟨k0, hk0⟩ k).pow 2
  rw [sum_sq_top A hc] at hsum
  have h := hsum.inv₀ (one_div_ne_zero hc)
  simp only [one_div, inv_inv] at h
  refine Tendsto.congr (fun m => ?_) h
  rw [energyParticipationRatio_rpow ha, one_div]

/-- **S12 (a), the exponential entropy tends to the top multiplicity.** -/
theorem tendsto_expEntropy_pow (ha : ∀ k, 0 < a k) {A : ℝ} (hA : ∀ k, a k ≤ A)
    (hAt : ∃ k, a k = A) :
    Tendsto (fun m => exp (shannonEntropy (spectralEscort a m))) atTop (𝓝 (topCount a A)) := by
  obtain ⟨k0, hk0⟩ := hAt
  have hc : (topCount a A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨k0, by simp [hk0]⟩)
  have hcpos : (0 : ℝ) < topCount a A := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc)
  have hH := tendsto_finsetSum univ fun k _ =>
    (continuous_negMulLog.tendsto _).comp (tendsto_spectralEscort ha hA ⟨k0, hk0⟩ k)
  have hval : ∑ k, negMulLog (if a k = A then 1 / (topCount a A : ℝ) else 0) =
      log (topCount a A) := by
    have hterm : ∀ k, negMulLog (if a k = A then 1 / (topCount a A : ℝ) else 0) =
        if a k = A then negMulLog (1 / (topCount a A : ℝ)) else 0 := fun k => by
      split_ifs <;> simp
    rw [sum_congr rfl fun k _ => hterm k, sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul, negMulLog, one_div, log_inv]
    change (topCount a A : ℝ) * (-(topCount a A : ℝ)⁻¹ * -log (topCount a A)) = _
    field_simp
  rw [hval] at hH
  have h := (continuous_exp.tendsto _).comp hH
  rw [exp_log hcpos] at h
  exact h

end Escort

/-! ### Threshold counts -/

section Counts

variable {ι : Type*} [Fintype ι]

/-- **The retained-mode count** `N_δ(t) = #{k : sₖᵗ ≥ δ}`: how many modes still carry at least a
share `δ` after `t` steps of a filter with eigenvalues `s`. -/
noncomputable def retainedCount (s : ι → ℝ) (δ : ℝ) (t : ℕ) : ℕ :=
  (univ.filter fun k => δ ≤ s k ^ t).card

/-- **S12 (b), the count falls.** For eigenvalues in `[0, 1]`, `t ↦ N_δ(t)` is nonincreasing. -/
theorem retainedCount_antitone {s : ι → ℝ} (hs : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    Antitone (retainedCount s δ) := by
  intro t t' hle
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact hk.trans (pow_le_pow_of_le_one (hs k).1 (hs k).2 hle)

/-- **S12 (b), the count ends at the kept modes.** For eigenvalues in `[0, 1]` and `0 < δ ≤ 1`,
eventually `N_δ(t)` equals the number of modes with `sₖ = 1`. -/
theorem eventually_retainedCount_eq {s : ι → ℝ} (hs : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ t in atTop, retainedCount s δ t = (univ.filter fun k => s k = 1).card := by
  have hk : ∀ k, ∀ᶠ t in atTop, (δ ≤ s k ^ t ↔ s k = 1) := fun k => by
    by_cases h1 : s k = 1
    · exact Eventually.of_forall fun t => by simp [h1, hδ1]
    · have hlt : s k < 1 := lt_of_le_of_ne (hs k).2 h1
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (hs k).1 hlt
      filter_upwards [(tendsto_order.1 hlim).2 δ hδ] with t ht
      exact ⟨fun h => absurd h (not_le.2 ht), fun h => absurd h h1⟩
  filter_upwards [eventually_all.2 hk] with t ht
  simp only [retainedCount]
  congr 1
  exact filter_congr fun k _ => ht k

/-- **Eigenvalues of a generating-function filter lie in `[0, 1]`.** If `F` has nonnegative
coefficients and `F(1) = 1`, then `F(λ) ∈ [0, 1]` for `λ ∈ [0, 1]`. So `retainedCount` applies
to the spectrum of `F(P)` for a lazy reversible `P`. -/
theorem eval_mem_Icc_of_pgf {F : Polynomial ℝ} (hF0 : ∀ i, 0 ≤ F.coeff i) (hF1 : F.eval 1 = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : F.eval x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Polynomial.eval_eq_sum_range] at hF1 ⊢
  simp only [one_pow, mul_one] at hF1
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hF0 i) (pow_nonneg hx.1 i), ?_⟩
  rw [← hF1]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hF0 i) (pow_le_one₀ hx.1 hx.2)

end Counts

/-! ### Graded measures of a field are not monotone -/

/-- Mode energies `(1, 100 (1/4)ᵗ)` of a behavior field after `t` steps of a filter that keeps the
first mode and halves the amplitude of the second. -/
noncomputable def dampedEnergies (t : ℕ) : Fin 2 → ℝ := ![1, 100 * (1 / 4) ^ t]

/-- **S12 (c), counterexample.** The participation ratio of a field's mode energies need not fall.
It is `10201/10001 ≈ 1.02` at step 0, `26896/14096 ≈ 1.91` at step 3 and
`1263376/1058576 ≈ 1.19` at step 5. So it is neither nonincreasing nor nondecreasing. The
retained-mode count `N_δ` and the powers of the map's own spectrum do fall. -/
theorem participationRatio_not_monotone_example :
    energyParticipationRatio (dampedEnergies 0) < energyParticipationRatio (dampedEnergies 3) ∧
      energyParticipationRatio (dampedEnergies 5) <
        energyParticipationRatio (dampedEnergies 3) := by
  constructor <;>
  · simp only [energyParticipationRatio, dampedEnergies, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-- **Sanity for the monotone results.** The spectrum `(1/2, 1)` is positive with a unique top
mode, so the hypotheses of `participationRatio_pow_antitone` and
`tendsto_participationRatio_pow` hold. At `m = 0` and `m = 1` its participation ratio is `2` and
`9/5`: it falls toward `1`. -/
theorem participationRatio_pow_sanity :
    energyParticipationRatio (fun k : Fin 2 => (![1 / 2, 1] : Fin 2 → ℝ) k ^ (0 : ℝ)) = 2 ∧
      energyParticipationRatio (fun k : Fin 2 => (![1 / 2, 1] : Fin 2 → ℝ) k ^ (1 : ℝ)) =
        9 / 5 := by
  constructor <;>
  · simp only [energyParticipationRatio, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one]
    norm_num

end LeanInterp.SpectralHomogenization
