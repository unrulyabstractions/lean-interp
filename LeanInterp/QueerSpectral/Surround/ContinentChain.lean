import LeanInterp.QueerSpectral.Surround.Continent

/-!
# The derived continent chain converges (merged model M3, many rounds)

`Continent.lean` derives one round of the continent recursion from the refit chain without fresh
labels. Refit on `M` samples, then mix with a world law `q` at rate `m`. In expectation, the
homozygosity `G` and the world overlap `C` follow

  `G' = a G + 2 m k C + const`,   `C' = k C + m F_w`,

with `k = 1 - m` and `a = k² (1 - 1/M)`. This file passes from one round to `t` rounds. The
overlap closes on its own: `E C_t = F_w + k^t (C₀ - F_w)`. The homozygosity picks up the overlap's
transient through the **cross-feed** `S_t = ∑_{i<t} a^{t-1-i} k^i`:

  `E G_t = G* + a^t (G₀ - G*) + 2 m k S_t (C₀ - F_w)`   (`refitExpect_mixWorld_closed`).

Both `a` and `k` lie in `[0, 1)`, so `S_t → 0` (`tendsto_crossFeed`). The expected homozygosity
therefore tends to the continent fixed point `G*` from every start
(`continentHomozygosityConverges`). This proves the Prop `ContinentHomozygosityConverges`.

## Main declarations

* `crossFeed`, `crossFeed_nonneg`, `crossFeed_succ_le`, `tendsto_crossFeed`.
* `sum_mixWorld`, `refitExpect_mixWorld_closed`.
* `continentHomozygosityConverges`.
-/

namespace LeanInterp.QueerSpectral.Surround

open Finset Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

/-! ### The cross-feed -/

/-- **The cross-feed** `S_t = ∑_{i<t} a^{t-1-i} k^i`, defined by `S_0 = 0` and
`S_{t+1} = a^t + k S_t`. It carries the overlap's transient into the homozygosity. -/
noncomputable def crossFeed (a k : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => a ^ t + k * crossFeed a k t

/-- The cross-feed is nonnegative for nonnegative rates. -/
theorem crossFeed_nonneg {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (t : ℕ) : 0 ≤ crossFeed a k t := by
  induction t with
  | zero => simp [crossFeed]
  | succ t ih => exact add_nonneg (pow_nonneg ha t) (mul_nonneg hk ih)

/-- **The cross-feed is at most `(t + 1) ρ^t`** at step `t + 1`, for rates at most `ρ`. -/
theorem crossFeed_succ_le {a k ρ : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (haρ : a ≤ ρ) (hkρ : k ≤ ρ)
    (t : ℕ) : crossFeed a k (t + 1) ≤ (t + 1) * ρ ^ t := by
  have hρ : 0 ≤ ρ := ha.trans haρ
  induction t with
  | zero => simp [crossFeed]
  | succ t ih =>
    have hpow : a ^ (t + 1) ≤ ρ ^ (t + 1) := pow_le_pow_left₀ ha haρ _
    have hS := crossFeed_nonneg ha hk (t + 1)
    have hstep : k * crossFeed a k (t + 1) ≤ ρ * ((t + 1) * ρ ^ t) :=
      mul_le_mul hkρ ih hS hρ
    have hρpow : ρ * ((t + 1) * ρ ^ t) = (t + 1) * ρ ^ (t + 1) := by ring
    change a ^ (t + 1) + k * crossFeed a k (t + 1) ≤ ((t + 1 : ℕ) + 1 : ℝ) * ρ ^ (t + 1)
    push_cast
    linarith

/-- **The cross-feed dies out** when both rates lie in `[0, 1)`. -/
theorem tendsto_crossFeed {a k : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Tendsto (crossFeed a k) atTop (𝓝 0) := by
  set ρ := max a k
  have hρ0 : 0 ≤ ρ := le_max_of_le_left ha0
  have hρ1 : ρ < 1 := max_lt ha1 hk1
  have hbound : Tendsto (fun t : ℕ => (t + 1) * ρ ^ t) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    rw [add_zero] at h
    exact h.congr fun t => by ring
  rw [← tendsto_add_atTop_iff_nat 1]
  exact squeeze_zero (fun t => crossFeed_nonneg ha0 hk0 (t + 1))
    (fun t => crossFeed_succ_le ha0 hk0 (le_max_left a k) (le_max_right a k) t) hbound

/-! ### `t` rounds in closed form -/

variable {n M : ℕ}

/-- Mixing with a world law of total mass `1` keeps total mass `1`. -/
theorem sum_mixWorld (m : ℝ) {q p : Fin n → ℝ} (hq : ∑ i, q i = 1) (hp : ∑ i, p i = 1) :
    ∑ i, mixWorld m q p i = 1 := by
  simp only [mixWorld, sum_add_distrib, ← mul_sum, hq, hp]
  ring

/-- Averaging an affine expression over weights of total mass `1`. -/
theorem sum_weight_affine {ι : Type*} [Fintype ι] {w g c : ι → ℝ} (hw : ∑ z, w z = 1)
    (A B G D E : ℝ) :
    ∑ z, w z * (A + B * (g z - G) + D * (c z - E)) =
      A + B * (∑ z, w z * g z - G) + D * (∑ z, w z * c z - E) := by
  have hsplit : ∀ z, w z * (A + B * (g z - G) + D * (c z - E)) =
      w z * (A - B * G - D * E) + B * (w z * g z) + D * (w z * c z) := fun z => by ring
  simp only [hsplit, sum_add_distrib, ← sum_mul, ← mul_sum, hw]
  ring

/-- **The derived continent chain after `t` rounds.** With `F_w = ∑ qᵢ²`, `k = 1 - m` and
`a = k² (1 - 1/M)`, the expected overlap is `F_w + k^t (C₀ - F_w)`, and the expected homozygosity
is `G* + a^t (G₀ - G*) + 2 m k S_t (C₀ - F_w)`. -/
theorem refitExpect_mixWorld_closed (hM : 0 < M) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (t : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    refitExpect (mixWorld m q) M t (fun r => overlap r q) p =
        homozygosity q + (1 - m) ^ t * (overlap p q - homozygosity q) ∧
      refitExpect (mixWorld m q) M t homozygosity p =
        continentFixed M 0 m (homozygosity q) +
          ((1 - m) ^ 2 * (1 - 1 / M)) ^ t *
            (homozygosity p - continentFixed M 0 m (homozygosity q)) +
          2 * m * (1 - m) * crossFeed ((1 - m) ^ 2 * (1 - 1 / M)) (1 - m) t *
            (overlap p q - homozygosity q) := by
  set Fw := homozygosity q
  set Gs := continentFixed M 0 m Fw
  set a := (1 - m) ^ 2 * (1 - 1 / (M : ℝ))
  have hc := supplyContraction_lt_one (N := M) (by exact_mod_cast hM) hm0 hm1
  have hD : 1 - (1 - 0 - m) ^ 2 * (1 - 1 / (M : ℝ)) ≠ 0 := by
    unfold supplyContraction at hc
    rw [sub_zero]
    linarith
  have hcross : continentCross 0 m Fw = Fw := by
    rw [continentCross, zero_add, mul_div_cancel_left₀ _ hm0.ne']
  have hfix := continentHomStep_continentFixed hD Fw
  rw [hcross] at hfix
  unfold continentHomStep at hfix
  induction t generalizing p with
  | zero => simp [crossFeed]
  | succ t ih =>
    have htotal := sum_sampleWeight (b := M) hp
    have hnext : ∀ z : Fin M → Fin n, ∑ i, mixWorld m q (sampledMessage z) i = 1 := fun z =>
      sum_mixWorld m hq (sampledMessage_isProbabilityVector hM z).2
    have hG1 : ∑ z : Fin M → Fin n,
        sampleWeight p z * homozygosity (mixWorld m q (sampledMessage z)) =
          continentHomStep M 0 m Fw (homozygosity p) (overlap p q) :=
      refit_mixWorld_homozygosity hp hM m q
    have hC1 : ∑ z : Fin M → Fin n,
        sampleWeight p z * overlap (mixWorld m q (sampledMessage z)) q =
          continentCrossStep 0 m Fw (overlap p q) :=
      refit_mixWorld_overlap hp hM m q
    unfold continentHomStep at hG1
    unfold continentCrossStep at hC1
    refine ⟨?_, ?_⟩
    · rw [refitExpect_succ]
      simp only [fun z => (ih (hnext z)).1]
      have h := sum_weight_affine (g := fun z => overlap (mixWorld m q (sampledMessage z)) q)
        (c := fun _ => (0 : ℝ)) htotal Fw ((1 - m) ^ t) Fw 0 0
      simp only [sub_zero, mul_zero, add_zero] at h
      rw [h, hC1, pow_succ]
      ring
    · rw [refitExpect_succ]
      simp only [fun z => (ih (hnext z)).2]
      rw [sum_weight_affine htotal, hG1, hC1]
      change Gs + a ^ t * ((1 - 0 - m) ^ 2 * (1 / M + (1 - 1 / M) * homozygosity p) +
          m ^ 2 * Fw + 2 * m * (1 - 0 - m) * overlap p q - Gs) +
        2 * m * (1 - m) * crossFeed a (1 - m) t * ((1 - 0 - m) * overlap p q + m * Fw - Fw) =
        Gs + a ^ (t + 1) * (homozygosity p - Gs) +
          2 * m * (1 - m) * (a ^ t + (1 - m) * crossFeed a (1 - m) t) * (overlap p q - Fw)
      rw [pow_succ]
      linear_combination (a ^ t) * hfix

/-- **The derived continent chain converges to the continent fixed point** (M3, many rounds). -/
theorem continentHomozygosityConverges : ContinentHomozygosityConverges := by
  intro n M m q p hM hm0 hm1 hq hp
  set a := (1 - m) ^ 2 * (1 - 1 / (M : ℝ))
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨ha0, ha1⟩ := supplyContraction_mem hM1 hm0 hm1
  have hk0 : 0 ≤ 1 - m := by linarith
  have hk1 : 1 - m < 1 := by linarith
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const
      (homozygosity p - continentFixed M 0 m (homozygosity q))).const_add
      (continentFixed M 0 m (homozygosity q))).add
    (((tendsto_crossFeed ha0 ha1 hk0 hk1).const_mul (2 * m * (1 - m))).mul_const
      (overlap p q - homozygosity q))
  simp only [zero_mul, mul_zero, add_zero] at hlim
  exact hlim.congr fun t => by
    rw [(refitExpect_mixWorld_closed hM hm0 hm1 hq.2 t hp.2).2]
    simp only [supplyContraction, mul_assoc]

end LeanInterp.QueerSpectral.Surround
