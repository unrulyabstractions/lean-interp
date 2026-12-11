import LeanInterp.BehaviorDynamics.Refit

/-!
# Mixing with the uniform distribution keeps diversity at a fixed level

A model over `n` names is a probability vector `p`; a name is one possible output. Retraining a
model on its own samples loses diversity. This file adds a fixed inflow of diversity. Each round
draws `m` names from the model `p`, refits to the empirical frequencies `p̂`, and mixes with the
uniform distribution at rate `u`. It keeps the fraction `1 - u` of every share and adds `u / n`
to every name:

  `p' = (1 - u) p̂ + u / n`.

In population genetics this is the balance between mutation and random drift, with `u` as the
mutation rate and `m` as the population size. We measure diversity by the Gini-Simpson index
`GS(p) = 1 - ∑ pᵢ²`, the chance that two independent draws differ. We write `p_k` for the model
after `k` rounds from `p₀`, and `E[GS_k]` for the expected value of `GS(p_k)`.

## Results

* The mixing step is affine in `GS`: `GS(p') = (1 - u)² GS(p̂) + (1 - 1/n) u (2 - u)`
  (`giniSimpson_mixUniform`).
* One round is affine in the expected index: `E[GS'] = a GS + c` with slope
  `a = (1 - u)² (1 - 1/m)` and inflow `c = (1 - 1/n) u (2 - u)` (`mixRound_giniSimpson`).
* The stationary level is `GS* = c / (1 - a)` (`mixStationary`). It is the unique fixed point of
  the recursion (`mixStationary_unique`).
* After `k` rounds, `E[GS_k] = GS* + a^k (GS(p₀) - GS*)` (`mix_giniSimpson_iterate`). The
  distance to `GS*` shrinks by the factor `a` per round (`abs_mix_giniSimpson_sub`), and the
  expected index converges to `GS*` (`tendsto_mix_giniSimpson`).
* For `n ≥ 2`, `GS* > 0` exactly when `u > 0` (`mixStationary_pos_iff`). Always
  `GS* ≤ 1 - 1/n` (`mixStationary_le`).
* **The rate for a target diversity.** For `g ≤ 1 - 1/n`, `GS* ≥ g` exactly when
  `u ≥ 1 - √((N - g)/(N - g q))` with `N = 1 - 1/n` and `q = 1 - 1/m` (`le_mixStationary_iff`).
* Example: two names, two samples, rate `1/2`. Then `GS* = 3/7`, and a collapsed start recovers
  as `E[GS_k] = (3/7)(1 - 8^{-k})` (`mix_example`). The rate for the target `3/7` is `1/2`
  (`mixRateFor_example`).

For a small rate and many names, `GS* ≈ θ / (1 + θ)` with `θ = 2 m u`. This is the classical
expected diversity of a population in which every mutation creates a new type. We do not prove
this approximation.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Filter Topology LeanInterp LeanInterp.Homogenization

variable {n m : ℕ}

/-! ### The mixing step -/

/-- **Mixing with the uniform distribution at rate `u`**: `q ↦ (1 - u) q + u / n`. -/
noncomputable def mixUniform (u : ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1 - u) * q i + u / n

/-- Mixing keeps the total mass `1`. -/
theorem sum_mixUniform (hn : 0 < n) (u : ℝ) {q : Fin n → ℝ} (hq : ∑ i, q i = 1) :
    ∑ i, mixUniform u q i = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [mixUniform, sum_add_distrib, ← mul_sum, hq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Mixing at a rate in `[0, 1]` sends probability vectors to probability vectors. -/
theorem mixUniform_isProbabilityVector (hn : 0 < n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {q : Fin n → ℝ} (hq : IsProbabilityVector q) : IsProbabilityVector (mixUniform u q) :=
  ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.2 hu1) (hq.1 i))
    (div_nonneg hu0 (Nat.cast_nonneg n)), sum_mixUniform hn u hq.2⟩

/-- **The mixing step is affine in the Gini-Simpson index**:
`GS((1 - u) q + u/n) = (1 - u)² GS(q) + (1 - 1/n) u (2 - u)`. The first term shrinks the
diversity of `q`. The second adds the diversity of the uniform part. -/
theorem giniSimpson_mixUniform (hn : 0 < n) (u : ℝ) {q : Fin n → ℝ} (hq : ∑ i, q i = 1) :
    giniSimpson (mixUniform u q) = (1 - u) ^ 2 * giniSimpson q + (1 - 1 / n) * (u * (2 - u)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsq : ∀ i, mixUniform u q i ^ 2 =
      (1 - u) ^ 2 * q i ^ 2 + 2 * (1 - u) * (u / n) * q i + (u / n) ^ 2 := fun i => by
    simp only [mixUniform]; ring
  rw [giniSimpson, giniSimpson, sum_congr rfl fun i _ => hsq i, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, hq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-! ### One round and the stationary level -/

/-- **The contraction** `a = (1 - u)² (1 - 1/m)`: the slope of the affine map that one round of
mixing and refitting applies to the expected Gini-Simpson index. -/
noncomputable def mixContraction (m : ℕ) (u : ℝ) : ℝ := (1 - u) ^ 2 * (1 - 1 / m)

/-- **The inflow** `c = (1 - 1/n) u (2 - u)`: the diversity that one round of mixing adds. -/
noncomputable def mixInflow (n : ℕ) (u : ℝ) : ℝ := (1 - 1 / n) * (u * (2 - u))

/-- **The stationary diversity** `GS* = c / (1 - a)
= (1 - 1/n) u (2 - u) / (1 - (1 - u)² (1 - 1/m))`. -/
noncomputable def mixStationary (n m : ℕ) (u : ℝ) : ℝ := mixInflow n u / (1 - mixContraction m u)

/-- **One round of refitting and mixing is affine in the expected index**:
`E[GS(p₁) | p₀ = p] = a GS(p) + c`. -/
theorem mixRound_giniSimpson (hn : 0 < n) (hm : 0 < m) (u : ℝ) {p : Fin n → ℝ}
    (hp : ∑ i, p i = 1) :
    refitStep (mixUniform u) m giniSimpson p =
      mixContraction m u * giniSimpson p + mixInflow n u := by
  have htotal := sum_sampleWeight (b := m) hp
  have hmix : ∀ z : Fin m → Fin n, giniSimpson (mixUniform u (sampledMessage z)) =
      (1 - u) ^ 2 * giniSimpson (sampledMessage z) + mixInflow n u := fun z =>
    giniSimpson_mixUniform hn u (sampledMessage_isProbabilityVector hm z).2
  have hrefit : ∑ z : Fin m → Fin n, sampleWeight p z * giniSimpson (sampledMessage z) =
      (1 - 1 / m) * giniSimpson p := retrain_giniSimpson hp hm
  simp only [refitStep, hmix, mul_add, sum_add_distrib, ← sum_mul, htotal, one_mul,
    mul_left_comm (sampleWeight p _), ← mul_sum, hrefit, mixContraction]
  ring

/-- The contraction lies in `[0, 1)` for a rate in `[0, 1]` and at least one sample. -/
theorem mixContraction_mem (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ mixContraction m u ∧ mixContraction m u < 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hm1
  have hq1 : 1 - 1 / (m : ℝ) < 1 := by
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hs1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  refine ⟨mul_nonneg (sq_nonneg _) hq0, ?_⟩
  unfold mixContraction
  nlinarith [sq_nonneg (1 - u)]

/-- **`GS*` is a fixed point of the recursion**: `a GS* + c = GS*`. -/
theorem mixStationary_isFixed (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    mixContraction m u * mixStationary n m u + mixInflow n u = mixStationary n m u := by
  have h := (mixContraction_mem hm hu0 hu1).2
  have hd : 1 - mixContraction m u ≠ 0 := by linarith
  unfold mixStationary
  field_simp
  ring

/-- **`GS*` is the only fixed point of the recursion.** -/
theorem mixStationary_unique (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {x : ℝ}
    (hx : mixContraction m u * x + mixInflow n u = x) : x = mixStationary n m u := by
  have h := (mixContraction_mem hm hu0 hu1).2
  have hd : 1 - mixContraction m u ≠ 0 := by linarith
  unfold mixStationary
  rw [eq_div_iff hd]
  linarith

/-! ### `k` rounds -/

/-- **After `k` rounds the expected index is `GS* + a^k (GS(p₀) - GS*)`.** The start only needs
total mass `1`. -/
theorem mix_giniSimpson_iterate (hn : 0 < n) (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (k : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    refitExpect (mixUniform u) m k giniSimpson p =
      mixStationary n m u + mixContraction m u ^ k * (giniSimpson p - mixStationary n m u) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have htotal := sum_sampleWeight (b := m) hp
    have hfix := mixStationary_isFixed (n := n) hm hu0 hu1
    have hone := mixRound_giniSimpson hn hm u hp
    rw [refitExpect_succ]
    simp only [fun z => ih (sum_mixUniform hn u (sampledMessage_isProbabilityVector hm z).2)]
    simp only [refitStep] at hone
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, htotal, one_mul,
      mul_left_comm (sampleWeight p _), ← mul_sum, hone]
    rw [pow_succ]
    linear_combination (mixContraction m u ^ k) * hfix

/-- **The recursion** `E[GS_{k+1}] = a E[GS_k] + c`. -/
theorem mix_giniSimpson_succ (hn : 0 < n) (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (k : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    refitExpect (mixUniform u) m (k + 1) giniSimpson p =
      mixContraction m u * refitExpect (mixUniform u) m k giniSimpson p + mixInflow n u := by
  rw [mix_giniSimpson_iterate hn hm hu0 hu1 _ hp, mix_giniSimpson_iterate hn hm hu0 hu1 _ hp,
    pow_succ]
  linear_combination (-1 : ℝ) * mixStationary_isFixed (n := n) hm hu0 hu1

/-- **Geometric convergence**: `|E[GS_k] - GS*| = a^k |GS(p₀) - GS*|`. -/
theorem abs_mix_giniSimpson_sub (hn : 0 < n) (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (k : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    |refitExpect (mixUniform u) m k giniSimpson p - mixStationary n m u| =
      mixContraction m u ^ k * |giniSimpson p - mixStationary n m u| := by
  rw [mix_giniSimpson_iterate hn hm hu0 hu1 k hp, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (pow_nonneg (mixContraction_mem hm hu0 hu1).1 k)]

/-- **The expected index converges to `GS*`.** -/
theorem tendsto_mix_giniSimpson (hn : 0 < n) (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    Tendsto (fun k => refitExpect (mixUniform u) m k giniSimpson p) atTop
      (𝓝 (mixStationary n m u)) := by
  obtain ⟨ha0, ha1⟩ := mixContraction_mem hm hu0 hu1
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const
    (giniSimpson p - mixStationary n m u)).const_add (mixStationary n m u)
  rw [zero_mul, add_zero] at hlim
  exact hlim.congr fun k => (mix_giniSimpson_iterate hn hm hu0 hu1 k hp).symm

/-! ### When the stationary level is positive -/

/-- The denominator `1 - a` of `GS*` is positive. -/
theorem one_sub_mixContraction_pos (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < 1 - mixContraction m u := by
  linarith [(mixContraction_mem hm hu0 hu1).2]

/-- **No mixing, no diversity**: `GS* = 0` at `u = 0`. -/
theorem mixStationary_zero : mixStationary n m 0 = 0 := by
  simp [mixStationary, mixInflow]

/-- **`GS* > 0` exactly when the rate is positive**, for at least two names. -/
theorem mixStationary_pos_iff (hn : 2 ≤ n) (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < mixStationary n m u ↔ 0 < u := by
  have hden := one_sub_mixContraction_pos hm hu0 hu1
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
    linarith
  unfold mixStationary mixInflow
  constructor
  · intro h
    rcases hu0.lt_or_eq with hu | hu
    · exact hu
    · subst hu; simp at h
  · intro hu
    have : 0 < u * (2 - u) := mul_pos hu (by linarith)
    positivity

/-- **`GS*` is at most the diversity of the uniform distribution**, `1 - 1/n`. -/
theorem mixStationary_le (hn : 0 < n) (hm : 0 < m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    mixStationary n m u ≤ 1 - 1 / n := by
  have hden := one_sub_mixContraction_pos hm hu0 hu1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hnR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq1 : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  unfold mixStationary mixInflow
  rw [div_le_iff₀ hden]
  unfold mixContraction
  have hinflow_le : u * (2 - u) ≤ 1 - (1 - u) ^ 2 * (1 - 1 / m) := by
    nlinarith [sq_nonneg (1 - u), mul_le_mul_of_nonneg_left hq1 (sq_nonneg (1 - u))]
  nlinarith [mul_le_mul_of_nonneg_left hinflow_le hN]

/-! ### The mixing rate for a target diversity -/

/-- **The threshold mixing rate for a target diversity `g`**:
`u_g = 1 - √((N - g) / (N - g q))` with `N = 1 - 1/n` and `q = 1 - 1/m`. -/
noncomputable def mixRateFor (n m : ℕ) (g : ℝ) : ℝ :=
  1 - Real.sqrt (((1 - 1 / n) - g) / ((1 - 1 / n) - g * (1 - 1 / m)))

/-- **What mixing rate achieves a target diversity.** For a target `g` at most the uniform
diversity `1 - 1/n`, the stationary level reaches `g` exactly when the rate is at
least `u_g`. -/
theorem le_mixStationary_iff (hn : 2 ≤ n) (hm : 0 < m) {u g : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hg : g ≤ 1 - 1 / n) :
    g ≤ mixStationary n m u ↔ mixRateFor n m g ≤ u := by
  have hden := one_sub_mixContraction_pos hm hu0 hu1
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hm1
  have hq1 : 1 - 1 / (m : ℝ) < 1 := by
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  set N := 1 - 1 / (n : ℝ)
  set q := 1 - 1 / (m : ℝ)
  have hD : 0 < N - g * q := by nlinarith [mul_le_mul_of_nonneg_right hg hq0]
  have hR0 : 0 ≤ (N - g) / (N - g * q) := div_nonneg (by linarith) hD.le
  -- `g ≤ GS*` is `(1 - u)² ≤ R`.
  have step1 : g ≤ mixStationary n m u ↔ (1 - u) ^ 2 ≤ (N - g) / (N - g * q) := by
    unfold mixStationary mixInflow
    rw [le_div_iff₀ hden, le_div_iff₀ hD]
    unfold mixContraction
    constructor <;> intro h <;> nlinarith
  -- `(1 - u)² ≤ R` is `1 - √R ≤ u`.
  have step2 : (1 - u) ^ 2 ≤ (N - g) / (N - g * q) ↔ mixRateFor n m g ≤ u := by
    unfold mixRateFor
    rw [← Real.le_sqrt (by linarith) hR0]
    constructor <;> intro h <;> linarith
  exact step1.trans step2

/-! ### Example: two names, two samples, rate `1/2` -/

/-- **Example.** Two names, two samples, mixing rate `1/2`. The contraction is `1/8` and the
stationary diversity is `3/7`. From the collapsed start `(1, 0)` the expected index after `k`
rounds is `(3/7)(1 - (1/8)^k)`: mixing revives a collapsed model. This also checks that the
hypotheses of `mix_giniSimpson_iterate` hold in a nondegenerate case. -/
theorem mix_example (k : ℕ) :
    mixContraction 2 (1 / 2) = 1 / 8 ∧ mixStationary 2 2 (1 / 2) = 3 / 7 ∧
    refitExpect (mixUniform (1 / 2)) 2 k giniSimpson ![1, 0] = 3 / 7 * (1 - (1 / 8) ^ k) := by
  have ha : mixContraction 2 (1 / 2) = 1 / 8 := by norm_num [mixContraction]
  have hs : mixStationary 2 2 (1 / 2) = 3 / 7 := by
    norm_num [mixStationary, mixInflow, mixContraction]
  refine ⟨ha, hs, ?_⟩
  rw [mix_giniSimpson_iterate (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    (by simp [Fin.sum_univ_two]), ha, hs]
  norm_num [giniSimpson, Fin.sum_univ_two]
  ring

/-- **Example of the target rate.** With two names and two samples, the target `3/7` needs the
rate `1/2`, matching `mix_example`. It checks that `le_mixStationary_iff` has satisfiable
hypotheses. -/
theorem mixRateFor_example : mixRateFor 2 2 (3 / 7) = 1 / 2 ∧
    ((3 : ℝ) / 7 ≤ mixStationary 2 2 (1 / 2) ↔ mixRateFor 2 2 (3 / 7) ≤ 1 / 2) := by
  refine ⟨?_, le_mixStationary_iff le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩
  have h : ((1 - 1 / (2 : ℕ) : ℝ) - 3 / 7) / ((1 - 1 / (2 : ℕ)) - 3 / 7 * (1 - 1 / (2 : ℕ))) =
      (1 / 2) ^ 2 := by norm_num
  rw [mixRateFor, h, Real.sqrt_sq (by norm_num)]
  norm_num

end LeanInterp.BehaviorDynamics
