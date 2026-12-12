import LeanInterp.RLvsSFT.Budget
import LeanInterp.RLvsSFT.Limit

/-!
# Pass@k: RL cannot raise coverage

A verifier marks a finite set `C` of outputs as correct. **Pass@k** of a law `π` is the probability
that `k` independent samples from `π` contain at least one correct output. We define it as that
probability under the product law, and prove the closed form `1 − (1 − π(C))^k`. Here
`π(C) = ∑_{y ∈ C} π(y)` is the probability of a correct output, `successMass π C` in code. We write
`q ≪ π₀` (`AbsCont q π₀`) when `q(y) = 0` wherever `π₀(y) = 0`.

As `k → ∞`, pass@k tends to the **coverage** of `π`: `1` if `π` gives some correct output positive
probability, and `0` otherwise. Coverage depends only on the support. So:

* every law `q ≪ π₀` has pass@k at most the coverage of `π₀`, for every `k`;
* the KL-regularized RL optimum at any `β > 0` has exactly the coverage of `π₀`
  (`coverage_gibbsPolicy`); its limit as the KL penalty vanishes is absolutely continuous with
  respect to `π₀` (`argmaxCond_absCont`), so the first item bounds its pass@k by the coverage
  of `π₀`;
* with the correctness indicator as the reward, the RL optimum does not lower pass@k at any `k`.

The last item has a sharp limit. `RLvsSFT.PassAtKExample` shows that with one policy shared by two
prompts, RL raises pass@1 and lowers pass@6.

## Main declarations

* `passAtK`, `passAtK_eq`: the definition as a product-law probability and its closed form.
* `coverage`, `tendsto_passAtK`: pass@k tends to coverage.
* `passAtK_le_coverage_of_absCont`, `rl_passAtK_le_coverage`: no law `q ≪ π₀`, and no RL
  optimum, beats the base coverage at any `k`.
* `coverage_gibbsPolicy`: RL keeps the base coverage at every `β > 0`.
* `passAtK_le_mul`: pass@k is at most `k` times pass@1. Combined with `rl_successMass_le`, which
  bounds how much RL can raise pass@1, this bounds RL's pass@k at every finite `k`.
* `rl_correctReward_passAtK_mono`: the tilt by the correctness indicator does not lower pass@k.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.KLChain
  LeanInterp.Bridges

variable {Y : Type*} [Fintype Y]

open scoped Classical in
/-- **Pass@k.** The probability, under `k` independent draws from `p`, that at least one draw lies
in the set `C` of correct outputs. We sum the product law `∏ᵢ p(sᵢ)` over all sample tuples `s`
that contain a correct output. -/
noncomputable def passAtK (p : Y → ℝ) (C : Finset Y) (k : ℕ) : ℝ :=
  ∑ s : Fin k → Y, (∏ i, p (s i)) * (if ∃ i, s i ∈ C then 1 else 0)

open scoped Classical in
/-- **The closed form of pass@k**: `1 − (1 − p(C))^k`. All `k` draws miss `C` with probability
`(1 − p(C))^k`. -/
theorem passAtK_eq {p : Y → ℝ} (hp : IsProbabilityVector p) (C : Finset Y) (k : ℕ) :
    passAtK p C k = 1 - (1 - successMass p C) ^ k := by
  have miss : ∑ y, p y * (if y ∈ C then 0 else 1) = 1 - successMass p C := by
    have split : ∑ y, p y * (if y ∈ C then (0 : ℝ) else 1) =
        ∑ y, p y - ∑ y, p y * (if y ∈ C then 1 else 0) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [split, hp.2, successMass_eq_sum_indicator]
  have total : ∑ s : Fin k → Y, ∏ i, p (s i) = 1 := by
    rw [← Fintype.prod_sum (fun _ y => p y), hp.2, prod_const_one]
  have allMiss : ∑ s : Fin k → Y, ∏ i, p (s i) * (if s i ∈ C then 0 else 1) =
      (1 - successMass p C) ^ k := by
    rw [← Fintype.prod_sum (fun _ y => p y * (if y ∈ C then 0 else 1)), miss, prod_const,
      card_univ, Fintype.card_fin]
  have term : ∀ s : Fin k → Y, (∏ i, p (s i)) * (if ∃ i, s i ∈ C then 1 else 0) =
      ∏ i, p (s i) - ∏ i, p (s i) * (if s i ∈ C then 0 else 1) := fun s => by
    rw [prod_mul_distrib]
    by_cases h : ∃ i, s i ∈ C
    · obtain ⟨i, hi⟩ := h
      have hex : ∃ i, s i ∈ C := ⟨i, hi⟩
      have h0 : ∏ j, (if s j ∈ C then (0 : ℝ) else 1) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [hi])
      simp only [h0, hex, ↓reduceIte, mul_zero, sub_zero, mul_one]
    · have h1 : ∏ j, (if s j ∈ C then (0 : ℝ) else 1) = 1 :=
        prod_eq_one fun j _ => by
          have hj : s j ∉ C := fun hj => h ⟨j, hj⟩
          simp [hj]
      simp only [h1, h, ↓reduceIte, mul_zero, mul_one, sub_self]
  rw [passAtK, sum_congr rfl fun s _ => term s, sum_sub_distrib, total, allMiss]

/-- A probability of a set lies in `[0, 1]`. -/
theorem successMass_mem {p : Y → ℝ} (hp : IsProbabilityVector p) (C : Finset Y) :
    0 ≤ successMass p C ∧ successMass p C ≤ 1 := by
  refine ⟨sum_nonneg fun y _ => hp.1 y, ?_⟩
  rw [← hp.2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ C) fun y _ _ => hp.1 y

/-- Pass@k lies in `[0, 1]`. -/
theorem passAtK_mem {p : Y → ℝ} (hp : IsProbabilityVector p) (C : Finset Y) (k : ℕ) :
    0 ≤ passAtK p C k ∧ passAtK p C k ≤ 1 := by
  obtain ⟨h0, h1⟩ := successMass_mem hp C
  have hle : (1 - successMass p C) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hnn : 0 ≤ (1 - successMass p C) ^ k := pow_nonneg (by linarith) k
  rw [passAtK_eq hp]
  exact ⟨by linarith, by linarith⟩

/-- Pass@1 is the probability of `C`. -/
theorem passAtK_one {p : Y → ℝ} (hp : IsProbabilityVector p) (C : Finset Y) :
    passAtK p C 1 = successMass p C := by
  rw [passAtK_eq hp, pow_one]; ring

/-- **Pass@k is monotone in the success probability**, for every `k`. -/
theorem passAtK_le_passAtK {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (C : Finset Y) (h : successMass p C ≤ successMass q C) (k : ℕ) :
    passAtK p C k ≤ passAtK q C k := by
  rw [passAtK_eq hp, passAtK_eq hq]
  have hq1 := (successMass_mem hq C).2
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 - successMass q C)
    (by linarith : 1 - successMass q C ≤ 1 - successMass p C) k]

/-- **Pass@k is at most `k` times pass@1.** The proof uses Bernoulli's inequality
`(1 − x)^k ≥ 1 − k x`. -/
theorem passAtK_le_mul {p : Y → ℝ} (hp : IsProbabilityVector p) (C : Finset Y) (k : ℕ) :
    passAtK p C k ≤ k * successMass p C := by
  rw [passAtK_eq hp]
  have h1 := (successMass_mem hp C).2
  have := one_add_mul_le_pow (a := -successMass p C) (by linarith) k
  rw [← sub_eq_add_neg] at this
  linarith

open scoped Classical in
/-- **Coverage.** `1` if `p` gives some correct output positive probability, else `0`. It is the
limit of pass@k as `k → ∞` (`tendsto_passAtK`). -/
noncomputable def coverage (p : Y → ℝ) (C : Finset Y) : ℝ := if ∃ y ∈ C, p y ≠ 0 then 1 else 0

/-- The probability of `C` is positive exactly when coverage is `1`. -/
theorem successMass_pos_iff {p : Y → ℝ} (hp : IsProbabilityVector p) (C : Finset Y) :
    0 < successMass p C ↔ ∃ y ∈ C, p y ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [successMass, sum_eq_zero hc] at h
    exact lt_irrefl 0 h
  · rintro ⟨y, hy, hne⟩
    exact sum_pos' (fun z _ => hp.1 z) ⟨y, hy, (hp.1 y).lt_of_ne (Ne.symm hne)⟩

/-- **Pass@k tends to coverage** as the number of samples grows. -/
theorem tendsto_passAtK {p : Y → ℝ} (hp : IsProbabilityVector p) (C : Finset Y) :
    Tendsto (fun k => passAtK p C k) atTop (𝓝 (coverage p C)) := by
  simp only [passAtK_eq hp, coverage]
  split_ifs with h
  · have hpos := (successMass_pos_iff hp C).2 h
    have h1 := (successMass_mem hp C).2
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - successMass p C)
      (by linarith : 1 - successMass p C < 1)).const_sub 1
    simpa using this
  · have hzero : successMass p C = 0 := by
      have := (successMass_pos_iff hp C).not.2 h
      linarith [(successMass_mem hp C).1]
    simp [hzero]

/-- **A law that only uses the base's outputs cannot beat the base's coverage.** If `q ≪ π₀`,
then for every `k`, pass@k of `q` is at most the coverage of `π₀`. A law that puts no mass where
the base puts none cannot solve a prompt whose correct answers the base never produces. -/
theorem passAtK_le_coverage_of_absCont {ref q : Y → ℝ} (hq : IsProbabilityVector q)
    (hqr : AbsCont q ref) (C : Finset Y) (k : ℕ) : passAtK q C k ≤ coverage ref C := by
  unfold coverage
  split_ifs with h
  · exact (passAtK_mem hq C k).2
  · push Not at h
    have hzero : successMass q C = 0 := sum_eq_zero fun y hy => hqr y (h y hy)
    rw [passAtK_eq hq, hzero]
    simp

/-- **RL cannot raise pass@k above the base coverage**, at any `k`, any reward and any `β`. -/
theorem rl_passAtK_le_coverage {ref : Y → ℝ} (href : IsProbabilityVector ref) (r : Y → ℝ)
    (β : ℝ) (C : Finset Y) (k : ℕ) : passAtK (gibbsPolicy ref r β) C k ≤ coverage ref C :=
  passAtK_le_coverage_of_absCont (gibbsPolicy_isProbabilityVector_of_prob href r β)
    (gibbsPolicy_absCont href r β) C k

/-- **RL keeps the base coverage exactly**, at every KL weight. The Gibbs policy has the support of
the base model, so pass@k of the RL optimum and of the base tend to the same limit. -/
theorem coverage_gibbsPolicy {ref : Y → ℝ} (href : IsProbabilityVector ref) (r : Y → ℝ)
    (β : ℝ) (C : Finset Y) : coverage (gibbsPolicy ref r β) C = coverage ref C := by
  simp only [coverage, ne_eq, gibbsPolicy_eq_zero_iff href r β]

open scoped Classical in
/-- **With the correctness reward, RL does not lower pass@k at any `k`.** The tilt at strength `t`
is the Gibbs policy at KL weight `β = 1 / t`. Tilting the base by the indicator of `C` at any
strength `t ≥ 0` does not lower the probability of `C`, so it does not lower pass@k. -/
theorem rl_correctReward_passAtK_mono {ref : Y → ℝ} (href : IsProbabilityVector ref)
    (C : Finset Y) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    passAtK ref C k ≤ passAtK (tilt ref (fun y => if y ∈ C then 1 else 0) t) C k := by
  have hmono := tiltMean_mono href (fun y => if y ∈ C then (1 : ℝ) else 0) ht
  rw [tiltMean, tiltMean, tilt_zero _ _ href] at hmono
  refine passAtK_le_passAtK href (tilt_isProbabilityVector href _ t) C ?_ k
  rw [successMass_eq_sum_indicator, successMass_eq_sum_indicator]
  exact hmono

/-- **Sanity check: a base law with coverage `1` and pass@k strictly below `1`.** The base law
`(1/2, 1/2, 0)` with correct set `{1}` has coverage `1`, pass@1 `1/2` and pass@2 `3/4`. With
correct set `{2}`, its coverage is `0`, so no RL optimum ever solves it: pass@k is never negative,
so the bound `≤ 0` means pass@k is `0`. -/
theorem passAtK_sanity :
    coverage halfHalfZero {1} = 1 ∧ passAtK halfHalfZero {1} 1 = 1 / 2 ∧
    passAtK halfHalfZero {1} 2 = 3 / 4 ∧
    ∀ r β k, passAtK (gibbsPolicy halfHalfZero r β) {2} k ≤ 0 := by
  have href := halfHalfZero_isProbabilityVector
  have hmass : successMass halfHalfZero {1} = 1 / 2 := by simp [successMass, halfHalfZero]
  refine ⟨?_, ?_, ?_, fun r β k => ?_⟩
  · simp [coverage, halfHalfZero]
  · rw [passAtK_eq href, hmass]; norm_num
  · rw [passAtK_eq href, hmass]; norm_num
  · have h := rl_passAtK_le_coverage href r β {2} k
    have hc : coverage halfHalfZero {2} = 0 := by simp [coverage, halfHalfZero]
    rwa [hc] at h

end LeanInterp.RLvsSFT
