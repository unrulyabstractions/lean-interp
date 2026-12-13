import LeanInterp.QueerSpectral.Surround.Supply

/-!
# A finite world feeds the archive like a continent (merged model M3)

An environment is not a source of endless novelty. It holds finitely many modes. We describe it
by a **world law** `q` and its homozygosity `F_w = ∑ qᵢ²`, the chance that two draws from the
world agree. Each offspring of a training generation does one of three things. It takes a
never-seen label with probability `u`. It takes a label drawn from the world with probability `m`.
Otherwise it copies its parent, with probability `k = 1 - u - m`.

Two numbers then follow a closed affine recursion. `G` is the homozygosity of the archive. `C` is
the chance that a carrier agrees with an independent world draw. One generation sends

  `G' = k² (1/N + (1 - 1/N) G) + m² F_w + 2 m k C`,   `C' = k C + m F_w`.

Population genetics calls this an island fed by a continent. The fixed point is

  `C* = m F_w / (u + m)`,
  `G* = [k²/N + (m² + 2 m k · m/(u + m)) F_w] / [1 - k² (1 - 1/N)]`.

* With an empty world, `F_w = 0`, the fixed point is the supply fixed point at rate `u + m`
  (`continentFixed_zero_world`).
* **The world ceiling.** Without fresh labels, `G* - F_w = (1 - m)² (1 - F_w) / (N [1 - (1 - m)²
  (1 - 1/N)])` (`continentFixed_sub_world`). So the archive is never more diverse than the world
  (`world_le_continentFixed`). Interaction with a fixed environment can restore and spread what the
  world holds. It cannot exceed it.

## What is derived

Without fresh labels the recursion is derived from the refit chain. Mixing the refit with the
world law, `p' = (1 - m) p̂ + m q`, gives exactly the two lines above in expectation
(`refit_mixWorld_homozygosity`, `refit_mixWorld_overlap`). For the uniform world this recovers
the stationary diversity of `RefitMixing.lean` (`one_sub_continentFixed_uniform`). With fresh labels
the recursion is the model, as in `Supply.lean`.

## Main declarations

* `continentHomStep`, `continentCrossStep`, `continentCross`, `continentFixed`.
* `continentCrossStep_continentCross`, `continentHomStep_continentFixed`,
  `eq_continentFixed_of_step_eq` (LT3).
* `continentFixed_zero_world`, `continentFixed_no_fresh`, `continentFixed_sub_world`,
  `world_le_continentFixed` (LT3).
* `mixWorld`, `homozygosity`, `overlap`, `refit_mixWorld_homozygosity`, `refit_mixWorld_overlap`.
* `one_sub_continentFixed_uniform`.
* `ContinentHomozygosityConverges`: many rounds, proved in `ContinentChain.lean`.
* `continent_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

open Finset LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

/-! ### The recursion and its fixed point -/

/-- **One generation on the archive homozygosity** `G`, given the world agreement `C`:
`G' = k² (1/N + (1 - 1/N) G) + m² F_w + 2 m k C` with copy rate `k = 1 - u - m`. -/
noncomputable def continentHomStep (N u m Fw G C : ℝ) : ℝ :=
  (1 - u - m) ^ 2 * (1 / N + (1 - 1 / N) * G) + m ^ 2 * Fw + 2 * m * (1 - u - m) * C

/-- **One generation on the world agreement** `C`: `C' = k C + m F_w`. A copied carrier keeps
its agreement, a world draw agrees with chance `F_w`, and a fresh label never agrees. -/
noncomputable def continentCrossStep (u m Fw C : ℝ) : ℝ := (1 - u - m) * C + m * Fw

/-- **The stationary world agreement** `C* = m F_w / (u + m)`. -/
noncomputable def continentCross (u m Fw : ℝ) : ℝ := m * Fw / (u + m)

/-- **The stationary archive homozygosity**
`G* = [k²/N + (m² + 2 m k · m/(u + m)) F_w] / [1 - k² (1 - 1/N)]`. -/
noncomputable def continentFixed (N u m Fw : ℝ) : ℝ :=
  ((1 - u - m) ^ 2 / N + (m ^ 2 + 2 * m * (1 - u - m) * (m / (u + m))) * Fw) /
    (1 - (1 - u - m) ^ 2 * (1 - 1 / N))

/-- `C*` is the fixed point of the agreement step when `u + m ≠ 0`. -/
theorem continentCrossStep_continentCross {u m : ℝ} (h : u + m ≠ 0) (Fw : ℝ) :
    continentCrossStep u m Fw (continentCross u m Fw) = continentCross u m Fw := by
  unfold continentCrossStep continentCross
  field_simp
  ring

/-- `G*` is the fixed point of the homozygosity step at `C = C*`. -/
theorem continentHomStep_continentFixed {N u m : ℝ}
    (hD : 1 - (1 - u - m) ^ 2 * (1 - 1 / N) ≠ 0) (Fw : ℝ) :
    continentHomStep N u m Fw (continentFixed N u m Fw) (continentCross u m Fw) =
      continentFixed N u m Fw := by
  set G := continentFixed N u m Fw with hG
  have hGD : G * (1 - (1 - u - m) ^ 2 * (1 - 1 / N)) =
      (1 - u - m) ^ 2 / N + (m ^ 2 + 2 * m * (1 - u - m) * (m / (u + m))) * Fw := by
    rw [hG, continentFixed, div_mul_cancel₀ _ hD]
  unfold continentHomStep continentCross
  have hC : 2 * m * (1 - u - m) * (m * Fw / (u + m)) =
      2 * m * (1 - u - m) * (m / (u + m)) * Fw := by ring
  rw [hC]
  linear_combination (-1 : ℝ) * hGD

/-- **The fixed point is unique.** For a supply rate `u ≥ 0`, a world rate `m > 0` with
`u + m ≤ 1`, and `N > 0`, any pair `(G, C)` fixed by both steps is `(G*, C*)`. -/
theorem eq_continentFixed_of_step_eq {N u m Fw G C : ℝ} (hN : 0 < N) (hu : 0 ≤ u) (hm : 0 < m)
    (hum : u + m ≤ 1) (hC : continentCrossStep u m Fw C = C)
    (hG : continentHomStep N u m Fw G C = G) :
    C = continentCross u m Fw ∧ G = continentFixed N u m Fw := by
  have hsum : u + m ≠ 0 := by linarith
  have hc := supplyContraction_lt_one hN (u := u + m) (by linarith) hum
  have hD : 1 - (1 - u - m) ^ 2 * (1 - 1 / N) ≠ 0 := by
    unfold supplyContraction at hc
    rw [show 1 - (u + m) = 1 - u - m by ring] at hc
    linarith
  have hCeq : C = continentCross u m Fw := by
    unfold continentCrossStep at hC
    unfold continentCross
    rw [eq_div_iff hsum]
    linarith
  refine ⟨hCeq, ?_⟩
  have hfix := continentHomStep_continentFixed hD Fw
  rw [← hCeq] at hfix
  have hdiff : (1 - (1 - u - m) ^ 2 * (1 - 1 / N)) * (G - continentFixed N u m Fw) = 0 := by
    unfold continentHomStep at hG hfix
    linear_combination hfix - hG
  rcases mul_eq_zero.1 hdiff with h0 | h0
  · exact absurd h0 hD
  · linarith

/-! ### Special cases and the world ceiling -/

/-- **An empty world is extra supply.** At `F_w = 0`, `G*` is the supply fixed point at the rate
`u + m`: world draws that never agree act as fresh labels. -/
theorem continentFixed_zero_world {N u m : ℝ} (hN : N ≠ 0)
    (hD : N - (N - 1) * (1 - (u + m)) ^ 2 ≠ 0) :
    continentFixed N u m 0 = supplyFixed N (u + m) := by
  have hD' : 1 - (1 - u - m) ^ 2 * (1 - 1 / N) ≠ 0 := by
    intro h
    apply hD
    have : N * (1 - (1 - u - m) ^ 2 * (1 - 1 / N)) = N - (N - 1) * (1 - (u + m)) ^ 2 := by
      field_simp
      ring
    rw [← this, h, mul_zero]
  unfold continentFixed supplyFixed
  rw [mul_zero, add_zero, div_eq_div_iff hD' hD]
  field_simp
  ring

/-- **Without fresh labels**, `G* = [(1 - m)²/N + m(2 - m) F_w] / [1 - (1 - m)² (1 - 1/N)]`. -/
theorem continentFixed_no_fresh {N m : ℝ} (hm : m ≠ 0) (Fw : ℝ) :
    continentFixed N 0 m Fw =
      ((1 - m) ^ 2 / N + m * (2 - m) * Fw) / (1 - (1 - m) ^ 2 * (1 - 1 / N)) := by
  have hmm : m / (0 + m) = 1 := by rw [zero_add, div_self hm]
  unfold continentFixed
  rw [hmm, sub_zero]
  ring

/-- **The gap to the world** (LT3). Without fresh labels,
`G* - F_w = (1 - m)² (1 - F_w) / (N [1 - (1 - m)² (1 - 1/N)])`. -/
theorem continentFixed_sub_world {N m : ℝ} (hm : m ≠ 0)
    (hD : 1 - (1 - m) ^ 2 * (1 - 1 / N) ≠ 0) (Fw : ℝ) :
    continentFixed N 0 m Fw - Fw =
      (1 - m) ^ 2 * (1 - Fw) / (N * (1 - (1 - m) ^ 2 * (1 - 1 / N))) := by
  set D := 1 - (1 - m) ^ 2 * (1 - 1 / N) with hDdef
  set A := (1 - m) ^ 2 / N + m * (2 - m) * Fw with hA
  have hnum : A - Fw * D = (1 - m) ^ 2 * (1 - Fw) / N := by
    rw [hA, hDdef]
    ring
  have hsplit : A / D - Fw = (A - Fw * D) / D := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  rw [continentFixed_no_fresh hm, ← hDdef, ← hA, hsplit, hnum, div_div]

/-- **The world ceiling** (LT3). Without fresh labels, the archive homozygosity is at least the
world's: `F_w ≤ G*`. So the archive diversity `1 - G*` never exceeds the world diversity
`1 - F_w`. -/
theorem world_le_continentFixed {N m Fw : ℝ} (hN : 0 < N) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hFw : Fw ≤ 1) : Fw ≤ continentFixed N 0 m Fw := by
  have hc := supplyContraction_lt_one hN hm0 hm1
  have hD : 0 < 1 - (1 - m) ^ 2 * (1 - 1 / N) := by
    unfold supplyContraction at hc
    linarith
  have hgap := continentFixed_sub_world hm0.ne' hD.ne' Fw
  have hnonneg : 0 ≤ (1 - m) ^ 2 * (1 - Fw) / (N * (1 - (1 - m) ^ 2 * (1 - 1 / N))) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_pos hN hD).le
  linarith

/-! ### The recursion from the refit chain, without fresh labels -/

variable {n M : ℕ}

/-- **Refit, then mix with the world** at rate `m`: `p' = (1 - m) p + m q`. Each offspring keeps
its sampled label with probability `1 - m` and draws from the world law `q` otherwise. -/
noncomputable def mixWorld (m : ℝ) (q p : Fin n → ℝ) : Fin n → ℝ := fun i => (1 - m) * p i + m * q i

/-- **The homozygosity** `∑ pᵢ²`: the chance that two independent draws from `p` agree. -/
noncomputable def homozygosity (p : Fin n → ℝ) : ℝ := ∑ i, p i ^ 2

/-- **The overlap** `∑ pᵢ qᵢ`: the chance that a draw from `p` agrees with a draw from `q`. -/
noncomputable def overlap (p q : Fin n → ℝ) : ℝ := ∑ i, p i * q i

/-- The homozygosity is one minus the Gini-Simpson index. -/
theorem homozygosity_eq (p : Fin n → ℝ) : homozygosity p = 1 - giniSimpson p := by
  rw [giniSimpson, sub_sub_cancel, homozygosity]

/-- Mixing with the world splits the homozygosity into three agreements: two kept labels, one
kept and one world label, and two world labels. -/
theorem homozygosity_mixWorld (m : ℝ) (q p : Fin n → ℝ) :
    homozygosity (mixWorld m q p) =
      (1 - m) ^ 2 * homozygosity p + 2 * m * (1 - m) * overlap p q + m ^ 2 * homozygosity q := by
  have hsq : ∀ i, mixWorld m q p i ^ 2 =
      (1 - m) ^ 2 * p i ^ 2 + 2 * m * (1 - m) * (p i * q i) + m ^ 2 * q i ^ 2 := fun i => by
    simp only [mixWorld]
    ring
  simp only [homozygosity, overlap, hsq, sum_add_distrib, ← mul_sum]

/-- Mixing with the world moves the overlap toward the world homozygosity. -/
theorem overlap_mixWorld (m : ℝ) (q p : Fin n → ℝ) :
    overlap (mixWorld m q p) q = (1 - m) * overlap p q + m * homozygosity q := by
  have hterm : ∀ i, mixWorld m q p i * q i = (1 - m) * (p i * q i) + m * q i ^ 2 := fun i => by
    simp only [mixWorld]
    ring
  simp only [overlap, homozygosity, hterm, sum_add_distrib, ← mul_sum]

/-- **The refit raises the expected homozygosity**: `E[∑ p̂ᵢ²] = 1/M + (1 - 1/M) ∑ pᵢ²`. -/
theorem retrain_homozygosity {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hM : 0 < M) :
    ∑ z : Fin M → Fin n, sampleWeight p z * homozygosity (sampledMessage z) =
      1 / M + (1 - 1 / M) * homozygosity p := by
  have htotal := sum_sampleWeight (b := M) hp
  have hGS : ∑ z : Fin M → Fin n, sampleWeight p z * giniSimpson (sampledMessage z) =
      (1 - 1 / M) * giniSimpson p := retrain_giniSimpson hp hM
  simp only [homozygosity_eq, mul_sub, mul_one, sum_sub_distrib, htotal, hGS]
  ring

/-- **The refit keeps the expected overlap with a fixed law**: `E[∑ p̂ᵢ qᵢ] = ∑ pᵢ qᵢ`. -/
theorem retrain_overlap {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hM : 0 < M) (q : Fin n → ℝ) :
    ∑ z : Fin M → Fin n, sampleWeight p z * overlap (sampledMessage z) q = overlap p q := by
  have hmean : ∀ i, ∑ z : Fin M → Fin n, sampleWeight p z * sampledMessage z i = p i :=
    fun i => retrain_mean hp hM i
  simp only [overlap, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← hmean i, sum_mul]
  exact sum_congr rfl fun z _ => by ring

/-- **The homozygosity line, derived** (M3 with `u = 0`). One round of refitting on `M` samples
and mixing with the world law `q` at rate `m` sends the expected homozygosity to
`continentHomStep M 0 m F_w G C`, with `G` the homozygosity and `C` the overlap with `q`. -/
theorem refit_mixWorld_homozygosity {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hM : 0 < M)
    (m : ℝ) (q : Fin n → ℝ) :
    refitStep (mixWorld m q) M homozygosity p =
      continentHomStep M 0 m (homozygosity q) (homozygosity p) (overlap p q) := by
  have htotal := sum_sampleWeight (b := M) hp
  simp only [refitStep, homozygosity_mixWorld, mul_add, sum_add_distrib, ← sum_mul, htotal,
    one_mul, mul_left_comm (sampleWeight p _), ← mul_sum, retrain_homozygosity hp hM,
    retrain_overlap hp hM, continentHomStep, sub_zero]
  ring

/-- **The agreement line, derived** (M3 with `u = 0`). The expected overlap with the world after
one round is `continentCrossStep 0 m F_w C`. -/
theorem refit_mixWorld_overlap {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hM : 0 < M) (m : ℝ)
    (q : Fin n → ℝ) :
    refitStep (mixWorld m q) M (fun r => overlap r q) p =
      continentCrossStep 0 m (homozygosity q) (overlap p q) := by
  have htotal := sum_sampleWeight (b := M) hp
  simp only [refitStep, overlap_mixWorld, mul_add, sum_add_distrib, ← sum_mul, htotal, one_mul,
    mul_left_comm (sampleWeight p _), ← mul_sum, retrain_overlap hp hM, continentCrossStep,
    sub_zero]

/-- **The uniform world recovers `RefitMixing.lean`.** For the uniform law on `n` names,
`F_w = 1/n`, and the stationary diversity `1 - G*` is the library's `mixStationary n M u`. The
identity is pure algebra, so it needs no hypothesis on `n`. -/
theorem one_sub_continentFixed_uniform (hM : 0 < M) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) : 1 - continentFixed M 0 u (1 / n) = mixStationary n M u := by
  have hD := one_sub_mixContraction_pos hM hu0.le hu1
  rw [continentFixed_no_fresh hu0.ne', mixStationary, mixInflow]
  unfold mixContraction at hD ⊢
  rw [one_sub_div hD.ne']
  congr 1
  ring

/-! ### From one round to many -/

/-- **The derived chain converges to the continent fixed point.** Refit on `M ≥ 1` samples and
mix with a world law `q` at rate `m ∈ (0, 1]`, from any start law `p`. The expected homozygosity
after `t` rounds tends to `G*` with `u = 0`. `ContinentChain.lean` proves it
(`continentHomozygosityConverges`). -/
def ContinentHomozygosityConverges : Prop :=
  ∀ (n M : ℕ) (m : ℝ) (q p : Fin n → ℝ), 0 < M → 0 < m → m ≤ 1 → IsProbabilityVector q →
    IsProbabilityVector p →
    Filter.Tendsto (fun t => refitExpect (mixWorld m q) M t homozygosity p) Filter.atTop
      (nhds (continentFixed M 0 m (homozygosity q)))

/-! ### Sanity check -/

/-- **Sanity check** (non-degenerate case). A world of five equally likely modes has
`F_w = 1/5`. With `N = 100` carriers, world rate `m = 1/50` and no fresh labels, the hypotheses of
the ceiling hold and `F_w < G* < 1`: the archive is strictly less diverse than the world, yet not
collapsed. With fresh labels at rate `1/100`, the hypotheses of uniqueness hold. -/
theorem continent_hypotheses :
    (0 : ℝ) < 100 ∧ (0 : ℝ) < 1 / 50 ∧ (1 / 50 : ℝ) ≤ 1 ∧ (1 / 5 : ℝ) ≤ 1 ∧
      1 / 5 < continentFixed 100 0 (1 / 50) (1 / 5) ∧
      continentFixed 100 0 (1 / 50) (1 / 5) < 1 ∧
      (0 : ℝ) ≤ 1 / 100 ∧ (1 / 100 : ℝ) + 1 / 50 ≤ 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · rw [continentFixed_no_fresh (by norm_num)]
    norm_num
  · rw [continentFixed_no_fresh (by norm_num)]
    norm_num

end LeanInterp.QueerSpectral.Surround
