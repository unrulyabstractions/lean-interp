import LeanInterp.Bridges.ExternalSLT
import LeanInterp.Homogenization.Examples

/-!
# Bridge: the Monte Carlo estimator of the default behavior (Rios-Sialer, Section 4.2.2, Eq. 9)

The paper estimates the default behavior `⟨B⟩(x_p)` by drawing `N` responses `y⁽¹⁾, …, y⁽ᴺ⁾`
from the model and averaging their score vectors (Eq. 9). It says the estimator "is unbiased
under the sampling distribution and converges at the standard `1/√N` Monte Carlo rate".

Every score lies in `[0, 1]`, so each axis is a bounded average, and the Hoeffding bound of
`Bridges/ExternalSLT.lean` applies axis by axis. We prove what the sentence says, and say
exactly which rate we get.

* **Unbiased**: the mean of the estimator is the default behavior (`integral_estimatedDefault`).
* **Per axis**: the estimate of axis `i` is off by at least `ε` with probability at most
  `2 exp(-2 N ε²)` (`estimatedDefault_deviation_le`).
* **All axes at once**: by a union bound, some axis is off by at least `ε` with probability at
  most `2 n exp(-2 N ε²)` (`estimatedDefault_supDeviation_le`).
* **Sample size**: `N ≥ log(2n/δ) / (2 ε²)` draws give confidence `1 - δ`
  (`estimatedDefault_confidence`).
* **Rate**: with probability at least `1 - δ`, every axis is within `√(log(2n/δ) / (2N))`
  (`estimatedDefault_rate`). The deviation shrinks like `1/√N`, with the constant above, which
  grows only like `√(log n)` in the number of axes.

The paper's one-line claim holds as stated for each fixed axis. For the whole vector it holds with
the extra `√(log n)` factor. The paper gives no constant.

## Main declarations

* `estimatedDefault`: Eq. 9.
* `integral_estimatedDefault`, `estimatedDefault_deviation_le`, `estimatedDefault_supDeviation_le`,
  `estimatedDefault_confidence`, `estimatedDefault_rate`.
* `evenSplit_estimator_example`: a non-degenerate instance with independent fair-coin draws.
-/

namespace LeanInterp.Bridges

open MeasureTheory ProbabilityTheory Real
open LeanInterp LeanInterp.Homogenization

variable {Y : Type*} [Finite Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

/-- **The Monte Carlo estimator** (Eq. 9). Axis `i` of the estimate is the average of axis `i` of
`B(y⁽ᵏ⁾)` over the first `N` draws `Z 0 ω, …, Z (N-1) ω`. -/
noncomputable def estimatedDefault (B : BehaviorCharacterization Y n) (Z : ℕ → Ω → Y) (N : ℕ)
    (ω : Ω) (i : Fin n) : ℝ :=
  sampleMean (fun y => B.score y i) Z N ω

/-- **The estimator is unbiased** (Section 4.2.2). For independent-or-not draws that each have the
law `P`, the mean of the estimate of axis `i` is axis `i` of the default behavior. -/
theorem integral_estimatedDefault (P : PMF Y) (B : BehaviorCharacterization Y n)
    {Z : ℕ → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hlaw : ∀ i, μ.map (Z i) = P.toMeasure)
    {N : ℕ} (hN : 0 < N) (i : Fin n) :
    ∫ ω, estimatedDefault B Z N ω i ∂μ = defaultBehavior P B i := by
  have := Fintype.ofFinite Y
  have hfm : Measurable fun y => B.score y i := measurable_of_finite _
  have hint : ∀ k, Integrable (fun ω => B.score (Z k ω) i) μ := fun k =>
    Integrable.of_bound ((hfm.comp (hZ k)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        have := B.score_mem (Z k ω) i
        constructor <;> linarith [this.1, this.2])
  have hk : ∀ k, ∫ ω, B.score (Z k ω) i ∂μ = defaultBehavior P B i := by
    intro k
    have h1 : ∫ ω, B.score (Z k ω) i ∂μ = ∫ y, B.score y i ∂(μ.map (Z k)) :=
      (integral_map (hZ k).aemeasurable hfm.aestronglyMeasurable).symm
    rw [h1, hlaw k, PMF.integral_eq_sum]
    simp only [smul_eq_mul, defaultBehavior, expectation_eq_sum]
  unfold estimatedDefault sampleMean
  rw [integral_div, MeasureTheory.integral_finsetSum _ fun k _ => hint k]
  simp only [hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- **Per-axis Hoeffding bound** (Section 4.2.2). With independent draws from `P`, the estimate of
axis `i` misses the default by at least `ε` with probability at most `2 exp(-2 N ε²)`. -/
theorem estimatedDefault_deviation_le (P : PMF Y) (B : BehaviorCharacterization Y n)
    {Z : ℕ → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (i : Fin n) :
    μ.real {ω | ε ≤ |estimatedDefault B Z N ω i - defaultBehavior P B i|} ≤
      2 * exp (-2 * N * ε ^ 2) :=
  abs_sampleMean_deviation_le P hZ hind hlaw (f := fun y => B.score y i)
    (fun y => B.score_mem y i) hN hε

/-- **Sup-norm Hoeffding bound** (Section 4.2.2). The probability that some axis of the estimate
misses the default by at least `ε` is at most `2 n exp(-2 N ε²)`. This is a union bound over the
`n` axes. -/
theorem estimatedDefault_supDeviation_le (P : PMF Y) (B : BehaviorCharacterization Y n)
    {Z : ℕ → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i, ε ≤ |estimatedDefault B Z N ω i - defaultBehavior P B i|} ≤
      2 * n * exp (-2 * N * ε ^ 2) := by
  have hset : {ω | ∃ i, ε ≤ |estimatedDefault B Z N ω i - defaultBehavior P B i|} =
      ⋃ i, {ω | ε ≤ |estimatedDefault B Z N ω i - defaultBehavior P B i|} := by
    ext ω; simp
  rw [hset]
  calc _ ≤ ∑ i : Fin n, μ.real {ω | ε ≤ |estimatedDefault B Z N ω i - defaultBehavior P B i|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, 2 * exp (-2 * N * ε ^ 2) :=
        Finset.sum_le_sum fun i _ => estimatedDefault_deviation_le P B hZ hind hlaw hN hε i
    _ = 2 * n * exp (-2 * N * ε ^ 2) := by simp; ring

/-- **Sample size for confidence `1 - δ`** (Section 4.2.2). If `N ≥ log(2n/δ) / (2 ε²)` then some
axis misses the default by at least `ε` with probability at most `δ`. -/
theorem estimatedDefault_confidence (P : PMF Y) (B : BehaviorCharacterization Y n) (hn : 0 < n)
    {Z : ℕ → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {N : ℕ} (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hsize : Real.log (2 * n / δ) / (2 * ε ^ 2) ≤ N) :
    μ.real {ω | ∃ i, ε ≤ |estimatedDefault B Z N ω i - defaultBehavior P B i|} ≤ δ := by
  refine (estimatedDefault_supDeviation_le P B hZ hind hlaw hN hε.le).trans ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log (2 * n / δ) ≤ 2 * ε ^ 2 * N := by
    rw [div_le_iff₀ (by positivity)] at hsize
    linarith
  have hexp : exp (-2 * N * ε ^ 2) ≤ exp (-Real.log (2 * n / δ)) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp
  calc 2 * n * exp (-2 * N * ε ^ 2) ≤ 2 * n * (2 * n / δ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = δ := by field_simp

/-- **The rate** (Section 4.2.2). With probability at least `1 - δ`, every axis of the estimate
is within `√(log(2n/δ) / (2N))` of the default behavior. The width is `O(1/√N)`. -/
theorem estimatedDefault_rate (P : PMF Y) (B : BehaviorCharacterization Y n) (hn : 0 < n)
    {Z : ℕ → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    μ.real {ω | ∃ i, Real.sqrt (Real.log (2 * n / δ) / (2 * N)) ≤
        |estimatedDefault B Z N ω i - defaultBehavior P B i|} ≤ δ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log (2 * n / δ) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hε : 0 < Real.sqrt (Real.log (2 * n / δ) / (2 * N)) := Real.sqrt_pos.2 (by positivity)
  refine estimatedDefault_confidence P B hn hZ hind hlaw hN hε hδ ?_
  rw [Real.sq_sqrt (by positivity)]
  have : Real.log (2 * n / δ) / (2 * (Real.log (2 * n / δ) / (2 * N))) = N := by field_simp
  exact this.le

section Sanity

/-- A fair coin with the score "heads" is a one-axis characterization on `Bool`. -/
theorem evenSplit_estimator_example :
    ∃ (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ) (Z : ℕ → (ℕ → Bool) → Bool),
      (∀ i, Measurable (Z i)) ∧ iIndepFun Z μ ∧
      (∀ i, μ.map (Z i) = (uniformResponses Bool).toMeasure) ∧
      (∫ ω, estimatedDefault evenSplit Z 100 ω 0 ∂μ = 1 / 2) ∧
      μ.real {ω | ∃ i, (1 / 5 : ℝ) ≤
          |estimatedDefault evenSplit Z 100 ω i - defaultBehavior (uniformResponses Bool)
            evenSplit i|} ≤ 2 * 1 * exp (-8) ∧
      2 * 1 * exp (-8 : ℝ) < 1 / 1000 := by
  obtain ⟨μ, hμ, Z, hZ, hind, hlaw⟩ := exists_iid_samples (uniformResponses Bool)
  refine ⟨μ, hμ, Z, hZ, hind, hlaw, ?_, ?_, ?_⟩
  · rw [integral_estimatedDefault _ evenSplit hZ hlaw (by norm_num)]
    exact evenSplit_default
  · have h := estimatedDefault_supDeviation_le (μ := μ) (uniformResponses Bool) evenSplit
      hZ hind hlaw (N := 100) (by norm_num) (ε := 1 / 5) (by norm_num)
    refine h.trans_eq ?_
    norm_num
  · have h1 : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h8 : (2.7 : ℝ) ^ 8 < exp 1 ^ 8 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h9 : exp 1 ^ 8 = exp 8 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h10 : (2000 : ℝ) < exp 8 := by
      rw [← h9]; linarith [show (2000 : ℝ) < 2.7 ^ 8 by norm_num]
    rw [Real.exp_neg, mul_one, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 8)]
    linarith

end Sanity

end LeanInterp.Bridges
