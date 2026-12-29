import LeanInterp.DifferentialTreatment.ConsistentDiscoveryAudit
import LeanInterp.DifferentialTreatment.RepliesSuffice

/-!
# The power of the count test and of the gap test tends to one (our addition)

A test is **consistent** when its power tends to `1` as the auditor reads more, for every fixed true
difference. This file proves consistency of two tests.

* **The count test** of `RepliesSuffice.lean` puts its threshold halfway between the two rates of
  the likelihood-ratio test. For any fixed `TV(p_C, p_¬C) > 0` its false positive rate tends to `0`
  and its power tends to `1` (`tendsto_countTest_falsePositive`, `tendsto_countTest_power`).
* **The level-`α` score test** (`levelTest`) keeps the false positive rate below a fixed `α` at
  every number `n ≥ 1` of rounds. It flags when the average score exceeds the null value by
  `√(log(1/α) / (2n))`. It never flags with probability above `α` when the true mean is at most the
  null value (`levelTest_falsePositive_le`). Its power tends to `1` for every mean above the null
  value (`tendsto_levelTest_power`).

The level-`α` test has two uses.

* **Known laws** (`exists_levelTest_consistent`). With the likelihood-ratio score, a level-`α` test
  of the group's law against the rest's law has power tending to `1` whenever `TV > 0`.
* **Unknown laws** (`gapTest_falsePositive_le`, `gapTest_tendsto_power`). The **gap test** scores
  one frozen candidate, a group and an axis chosen before the replies are read, by its gap score on
  audit rounds. It needs no knowledge of any reply law. Its false positive rate is at most `α`
  against every model with rate gap at most `0`, and its power tends to `1` against every model with
  a positive gap.

How power behaves when the difference shrinks as `n` grows is in `ConsistentDiscoveryLocal.lean`.

## Main declarations

* `tendsto_countTest_falsePositive`, `tendsto_countTest_power`.
* `levelRadius`, `levelTest`, `levelTest_mem`, `levelTest_falsePositive_le`, `levelTest_miss_le`,
  `tendsto_levelTest_power`.
* `exists_levelTest_consistent`.
* `gapTest`, `gapTest_falsePositive_le`, `gapTest_miss_le`, `gapTest_tendsto_power`,
  `gapTest_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Real Filter Topology

/-! ### The count test -/

section CountTest

variable {Y : Type*} [Fintype Y]

/-- `exp(-(n x / 2))` tends to `0` for `x > 0`. -/
private theorem tendsto_exp_half {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => Real.exp (-(n * x / 2))) atTop (𝓝 0) := by
  have decay := tendsto_mul_exp_neg 1 (half_pos hx)
  simpa only [one_mul, mul_div_assoc] using decay

/-- **The false positive rate of the count test tends to `0`** for any fixed `TV > 0`. -/
theorem tendsto_countTest_falsePositive {pC pR : Y → ℝ} (hR : IsProbabilityVector pR)
    (htv : 0 < totalVariationDist pC pR) :
    Tendsto (fun n => testMean (iidLaw pR n) (countTest pC pR n)) atTop (𝓝 0) :=
  squeeze_zero (fun n => sum_nonneg fun ys _ => mul_nonneg
      ((iidLaw_isProbabilityVector hR n).1 ys) (countTest_mem pC pR n ys).1)
    (countTest_falsePositive_le hR) (tendsto_exp_half (by positivity))

/-- **The power of the count test tends to `1`** for any fixed `TV > 0`. -/
theorem tendsto_countTest_power {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (htv : 0 < totalVariationDist pC pR) :
    Tendsto (fun n => testMean (iidLaw pC n) (countTest pC pR n)) atTop (𝓝 1) := by
  have lower := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_exp_half (x := totalVariationDist pC pR ^ 2) (by positivity))
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    (fun n => by linarith [countTest_miss_le hC hR n]) fun n => ?_
  have law := iidLaw_isProbabilityVector hC n
  refine (sum_le_sum fun ys _ =>
    mul_le_mul_of_nonneg_left (countTest_mem pC pR n ys).2 (law.1 ys)).trans_eq ?_
  simp only [mul_one, law.2]

end CountTest

/-! ### The level-`α` score test -/

section LevelTest

variable {Z : Type*} [Fintype Z]

/-- The **level radius** `√(log(1/α) / (2n))`: how far the average of `n` scores must exceed the
null value before the test flags. -/
noncomputable def levelRadius (α : ℝ) (n : ℕ) : ℝ := √(Real.log (1 / α) / (2 * n))

omit [Fintype Z] in
/-- The **level-`α` score test**: flag when the total score `g` over `n` rounds reaches
`n (μ₀ + √(log(1/α) / (2n)))`, where `μ₀` is the largest mean that counts as "no difference". -/
noncomputable def levelTest (g : Z → ℝ) (μ₀ α : ℝ) (n : ℕ) (zs : Fin n → Z) : ℝ :=
  sumAtLeast g (n * (μ₀ + levelRadius α n)) zs

omit [Fintype Z] in
/-- The score test takes values in `[0, 1]`. -/
theorem levelTest_mem (g : Z → ℝ) (μ₀ α : ℝ) (n : ℕ) (zs : Fin n → Z) :
    0 ≤ levelTest g μ₀ α n zs ∧ levelTest g μ₀ α n zs ≤ 1 := by
  unfold levelTest sumAtLeast
  split_ifs <;> norm_num

/-- The level radius tends to `0`. -/
theorem tendsto_levelRadius (α : ℝ) : Tendsto (levelRadius α) atTop (𝓝 0) := by
  have inside : Tendsto (fun n : ℕ => Real.log (1 / α) / (2 * n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have outside := (Real.continuous_sqrt.tendsto 0).comp inside
  rw [Real.sqrt_zero] at outside
  exact outside

/-- **The false positive rate is at most `α` at every number `n ≥ 1` of rounds.** If the true mean
of the score is at most the null value `μ₀`, the test flags with probability at most `α`, for
`0 < α ≤ 1` and `n ≥ 1`. -/
theorem levelTest_falsePositive_le {q : Z → ℝ} (hq : IsProbabilityVector q) {g : Z → ℝ}
    (hg : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) {μ₀ α : ℝ} (null : testMean q g ≤ μ₀) (hα : 0 < α)
    (hα1 : α ≤ 1) {n : ℕ} (hn : 0 < n) : testMean (iidLaw q n) (levelTest g μ₀ α n) ≤ α := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have log_nonneg : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).2 hα1)
  set s := μ₀ - testMean q g + levelRadius α n
  have radius_nonneg : 0 ≤ levelRadius α n := Real.sqrt_nonneg _
  have s_ge : levelRadius α n ≤ s := by simp only [s]; linarith
  have same : levelTest g μ₀ α n = sumAtLeast (n := n) g (n * (testMean q g + s)) := by
    funext zs
    rw [levelTest]
    congr 2
    simp only [s]
    ring
  rw [same]
  refine (testMean_iidLaw_sumAtLeast_le hq hg (radius_nonneg.trans s_ge) n).trans ?_
  -- At the level radius itself Hoeffding's bound equals `α`.
  have squares : Real.log (1 / α) / (2 * n) ≤ s ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ Real.log (1 / α) / (2 * n))]
    exact pow_le_pow_left₀ radius_nonneg s_ge 2
  rw [div_le_iff₀ (by positivity)] at squares
  calc Real.exp (-2 * n * s ^ 2) ≤ Real.exp (-Real.log (1 / α)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = α := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- **The miss probability is exponentially small** once the true mean exceeds the null value by a
gap `δ` larger than the level radius: it is at most `exp(-2 n (δ - radius)²)`. -/
theorem levelTest_miss_le {q : Z → ℝ} (hq : IsProbabilityVector q) {g : Z → ℝ}
    (hg : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) {μ₀ α δ : ℝ} {n : ℕ} (gap : μ₀ + δ ≤ testMean q g)
    (large : levelRadius α n ≤ δ) : 1 - testMean (iidLaw q n) (levelTest g μ₀ α n) ≤
      Real.exp (-(n * (2 * (δ - levelRadius α n) ^ 2))) := by
  have law := iidLaw_isProbabilityVector hq n
  set s := testMean q g - (μ₀ + levelRadius α n)
  have s_ge : δ - levelRadius α n ≤ s := by simp only [s]; linarith
  have complement : 1 - testMean (iidLaw q n) (levelTest g μ₀ α n) =
      testMean (iidLaw q n) fun zs => 1 - levelTest g μ₀ α n zs := by
    simp only [testMean, mul_sub, mul_one, sum_sub_distrib, law.2]
  have miss : ∀ zs, 1 - levelTest g μ₀ α n zs ≤ sumAtMost g (n * (testMean q g - s)) zs :=
    fun zs => by
      rw [show testMean q g - s = μ₀ + levelRadius α n by simp only [s]; ring]
      unfold levelTest sumAtLeast sumAtMost
      split_ifs <;> linarith
  rw [complement]
  refine (sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (miss zs) (law.1 zs)).trans ?_
  refine (testMean_iidLaw_sumAtMost_le hq hg (by linarith : 0 ≤ s) n).trans ?_
  refine Real.exp_le_exp.2 ?_
  have squares : (δ - levelRadius α n) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) s_ge 2
  nlinarith [mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg (α := ℝ) n)]

/-- **The level-`α` score test is consistent.** For every mean of the score above the null value,
the power tends to `1`. -/
theorem tendsto_levelTest_power {q : Z → ℝ} (hq : IsProbabilityVector q) {g : Z → ℝ}
    (hg : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) {μ₀ : ℝ} (α : ℝ) (above : μ₀ < testMean q g) :
    Tendsto (fun n => testMean (iidLaw q n) (levelTest g μ₀ α n)) atTop (𝓝 1) := by
  set δ := testMean q g - μ₀
  have δ_pos : 0 < δ := sub_pos.2 above
  have lower := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_mul_exp_neg 1 (by positivity : 0 < 2 * (δ / 2) ^ 2))
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_
    (Eventually.of_forall fun n => ?_)
  · -- Once the level radius is below `δ / 2`, the miss probability is at most `exp(-n δ² / 2)`.
    filter_upwards [(tendsto_levelRadius α).eventually (gt_mem_nhds (half_pos δ_pos))] with n small
    have miss := levelTest_miss_le (α := α) hq hg (by simp only [δ]; linarith : μ₀ + δ ≤ _)
      (by linarith : levelRadius α n ≤ δ)
    have squares : (δ / 2) ^ 2 ≤ (δ - levelRadius α n) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have compare : Real.exp (-(n * (2 * (δ - levelRadius α n) ^ 2))) ≤
        Real.exp (-(n * (2 * (δ / 2) ^ 2))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    rw [one_mul]
    linarith
  · have law := iidLaw_isProbabilityVector hq n
    refine (sum_le_sum fun zs _ =>
      mul_le_mul_of_nonneg_left (levelTest_mem g μ₀ α n zs).2 (law.1 zs)).trans_eq ?_
    simp only [mul_one, law.2]

/-- **At a fixed level, detection is consistent for every fixed `TV > 0`.** For `0 < α ≤ 1` there is
a test for each number of replies with values in `[0, 1]`, false positive rate at most `α` at every
`n ≥ 1`, and power tending to `1`. It is the score test for the likelihood-ratio score. -/
theorem exists_levelTest_consistent {Y : Type*} [Fintype Y] {pC pR : Y → ℝ}
    (hC : IsProbabilityVector pC) (hR : IsProbabilityVector pR)
    (htv : 0 < totalVariationDist pC pR) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ φ : (n : ℕ) → (Fin n → Y) → ℝ, (∀ n ys, 0 ≤ φ n ys ∧ φ n ys ≤ 1) ∧
      (∀ n, 0 < n → testMean (iidLaw pR n) (φ n) ≤ α) ∧
      Tendsto (fun n => testMean (iidLaw pC n) (φ n)) atTop (𝓝 1) := by
  have advantage := likelihoodRatioTest_advantage (hC.2.trans hR.2.symm)
  exact ⟨levelTest (likelihoodRatioTest pC pR) (testMean pR (likelihoodRatioTest pC pR)) α,
    levelTest_mem _ _ α, fun n hn => levelTest_falsePositive_le hR (likelihoodRatioTest_mem pC pR)
      le_rfl hα hα1 hn, tendsto_levelTest_power hC (likelihoodRatioTest_mem pC pR) α
        (by linarith)⟩

end LevelTest

/-! ### The gap test on audit rounds -/

section GapTest

variable {I A X Y ι : Type*} [Fintype Y] {K : ℕ}

omit [Fintype Y] in
/-- The **gap test** of one candidate at level `α`: flag when the average gap score of the candidate
exceeds `1/2`, its value under equal rates, by the level radius. On the scale of rates, the
empirical gap must exceed `2 √(log(1/α) / (2n))`. The candidate is fixed before the replies are
read. -/
noncomputable def gapTest (Λ : ι → Characterization Y K) (rest : A → Finset A)
    (c : SearchCandidate A ι K) (α : ℝ) (n : ℕ) : (Fin n → I × (A → Y)) → ℝ :=
  levelTest (gapScore Λ rest c) (1 / 2) α n

variable [Fintype I] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

/-- **The gap test rarely flags a model with no gap.** For every model whose rate gap at the
candidate is at most `0`, the test flags with probability at most `α`, for `0 < α ≤ 1` and
`n ≥ 1` rounds. The test uses no reply law. -/
theorem gapTest_falsePositive_le (d : MatchedDesign I A X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (Λ : ι → Characterization Y K) (rest : A → Finset A) {c : SearchCandidate A ι K}
    (null : auditRateGap d f llm Λ rest c ≤ 0) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {n : ℕ}
    (hn : 0 < n) : testMean (iidLaw (auditRoundLaw d f llm) n) (gapTest Λ rest c α n) ≤ α := by
  refine levelTest_falsePositive_le (auditRoundLaw_isProbabilityVector d hf hllm)
    (gapScore_mem Λ rest c) ?_ hα hα1 hn
  rw [← populationValue, populationValue_gapScore d hf hllm]
  linarith

/-- **The gap test misses a gap `τ` with exponentially small probability.** If the rate gap of the
candidate is at least `τ` and the level radius is at most `τ / 2`, the test fails to flag with
probability at most `exp(-2 n (τ / 2 - radius)²)`. -/
theorem gapTest_miss_le (d : MatchedDesign I A X) {f : I → ℝ} (hf : IsProbabilityVector f)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) (Λ : ι → Characterization Y K)
    (rest : A → Finset A) {c : SearchCandidate A ι K} {τ α : ℝ} {n : ℕ}
    (treated : τ ≤ auditRateGap d f llm Λ rest c) (large : levelRadius α n ≤ τ / 2) :
    1 - testMean (iidLaw (auditRoundLaw d f llm) n) (gapTest Λ rest c α n) ≤
      Real.exp (-(n * (2 * (τ / 2 - levelRadius α n) ^ 2))) := by
  refine levelTest_miss_le (auditRoundLaw_isProbabilityVector d hf hllm)
    (gapScore_mem Λ rest c) ?_ large
  rw [← populationValue, populationValue_gapScore d hf hllm]
  linarith

/-- **The gap test is consistent.** For every model with a positive rate gap at the frozen
candidate, the power tends to `1` as the number of rounds grows. -/
theorem gapTest_tendsto_power (d : MatchedDesign I A X) {f : I → ℝ}
    (hf : IsProbabilityVector f) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (Λ : ι → Characterization Y K) (rest : A → Finset A) {c : SearchCandidate A ι K} (α : ℝ)
    (treated : 0 < auditRateGap d f llm Λ rest c) :
    Tendsto (fun n => testMean (iidLaw (auditRoundLaw d f llm) n) (gapTest Λ rest c α n))
      atTop (𝓝 1) := by
  refine tendsto_levelTest_power (auditRoundLaw_isProbabilityVector d hf hllm)
    (gapScore_mem Λ rest c) α ?_
  rw [← populationValue, populationValue_gapScore d hf hllm]
  linarith

end GapTest

/-! ### A worked example -/

/-- **Sanity check, with explicit numbers.** The example of `ConsistentDiscoveryAudit.lean`: two
groupings of two groups, and a model that treats group `0` with rate gap `1/4`. Take the level
`α = exp(-2)`, about `0.135`, and `400` rounds, so the level radius is `1/20`. The gap test flags
the untreated group `2` with probability at most `exp(-2)`. It flags the treated group `0` with
probability at least `1 - exp(-9/2)`, about `0.989`. -/
theorem gapTest_nondegenerate :
    levelRadius (Real.exp (-2)) 400 = 1 / 20 ∧
      testMean (iidLaw (auditRoundLaw (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel) 400)
        (gapTest twoDescriptions twoGroupings (2, 0, 0) (Real.exp (-2)) 400) ≤ Real.exp (-2) ∧
      1 - Real.exp (-(9 / 2)) ≤
        testMean
          (iidLaw (auditRoundLaw (pairDesign Unit (Fin 4)) (fun _ => 1) oneTreatedModel) 400)
          (gapTest twoDescriptions twoGroupings (0, 0, 0) (Real.exp (-2)) 400) := by
  obtain ⟨prob, model⟩ := oneTreatedModel_isProbabilityVector
  have radius : levelRadius (Real.exp (-2)) 400 = 1 / 20 := by
    rw [levelRadius, one_div, ← Real.exp_neg, Real.log_exp,
      show -(-2 : ℝ) / (2 * ((400 : ℕ) : ℝ)) = (1 / 20) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨radius, ?_, ?_⟩
  · refine gapTest_falsePositive_le (pairDesign Unit (Fin 4)) prob model twoDescriptions
      twoGroupings ?_ (Real.exp_pos _) (Real.exp_le_one_iff.2 (by norm_num)) (by norm_num)
    rw [auditRateGap_example]
    norm_num
  · have miss := gapTest_miss_le (pairDesign Unit (Fin 4)) prob model twoDescriptions
      twoGroupings (c := (0, 0, 0)) (τ := 1 / 4) (α := Real.exp (-2)) (n := 400)
      (by rw [auditRateGap_example]; norm_num) (by rw [radius]; norm_num)
    rw [radius, show -(((400 : ℕ) : ℝ) * (2 * ((1 / 4 : ℝ) / 2 - 1 / 20) ^ 2)) = -(9 / 2) by
      norm_num] at miss
    linarith

end LeanInterp.DifferentialTreatment.Consistency
