import LeanInterp.Common.Expectation
import LeanInterp.CausalAbstraction.Interchange
import LeanInterp.External.SLT.SubGaussian

/-!
# Bridge: estimating interchange intervention accuracy from samples (AI4SLT)

Geiger et al. (Definition 48) define the **interchange intervention accuracy** (IIA) as an
expected value: `E_{i ~ P}[1 if the translated low-level run matches the high-level run]`. In
practice nobody computes this expectation. One draws `n` interventions from `P` and reports the
fraction that match. This file bounds the error of that report.

The tool is a sub-Gaussian tail bound, taken from the statistical learning theory library AI4SLT
(see `LeanInterp/External/SLT/SubGaussian.lean`). A match score lies in `[0, 1]`, so it is
sub-Gaussian with proxy `1/4` once centered (Hoeffding's lemma). Hoeffding's inequality for
independent samples then gives the tail bound `exp(-2 n ε²)`. The inequality itself is Mathlib's
`measure_sum_ge_le_of_iIndepFun`. From AI4SLT we use the sub-Gaussian definition, not a proof.

## Main declarations

* `sampleMean_deviation_le`: for a score `f : ι → ℝ` with values in `[0, 1]` and independent
  samples `Z₀, …, Z_{n-1}` drawn from `P`, the sample mean exceeds `E_P[f]` by `ε` with probability
  at most `exp(-2 n ε²)`.
* `sampleMean_deviation_le_neg`: the same for the lower tail.
* `abs_sampleMean_deviation_le`: the two-sided bound `2 exp(-2 n ε²)`.
* `iia_sampleMean_deviation_le`: the two-sided bound for `interchangeInterventionAccuracy`.
* `exists_iid_samples`: sanity check. For every finite distribution `P` there are independent
  samples with law `P`, so the hypotheses of the bounds are satisfiable.
* `outputMatch_mem_Icc`: an output-match score lies in `[0, 1]`.
* `coin_example`: on independent fair-coin flips the bound is below `0.001`, so it has content.
-/

namespace LeanInterp.Bridges

open MeasureTheory ProbabilityTheory Real
open LeanInterp LeanInterp.External.SLT
open scoped NNReal

section Hoeffding

variable {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The centered score of one sample is sub-Gaussian.** If `Z i` has law `P` and the score `f`
takes values in `[0, 1]`, then `f (Z i) - E_P[f]` has a sub-Gaussian moment generating function
with proxy `1/4`. This is Hoeffding's lemma, in the form of AI4SLT's `IsSubGaussian`. -/
theorem centered_score_isSubGaussian (P : PMF ι) {Z : Ω → ι} (hZ : Measurable Z)
    (hlaw : μ.map Z = P.toMeasure) {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    IsSubGaussian (fun ω => f (Z ω) - expectation P f) (1 / 4) μ := by
  have hfm : Measurable f := measurable_of_finite f
  have := Fintype.ofFinite ι
  have hmean : μ[fun ω => f (Z ω)] = expectation P f := by
    have h1 : μ[fun ω => f (Z ω)] = ∫ x, f x ∂(μ.map Z) :=
      (integral_map hZ.aemeasurable hfm.aestronglyMeasurable).symm
    rw [h1, hlaw, PMF.integral_eq_sum, expectation_eq_sum]
    simp only [smul_eq_mul]
  have h := isSubGaussian_of_mem_Icc (μ := μ) (a := 0) (b := 1)
    (X := fun ω => f (Z ω)) (hfm.comp hZ).aemeasurable
    (Filter.Eventually.of_forall fun ω => hf (Z ω))
  rw [hmean] at h
  have hq : (((1 : ℝ) - 0) / 2) ^ 2 = 1 / 4 := by norm_num
  rwa [hq] at h

/-- The variance proxy `1/4` as a nonnegative real. -/
private noncomputable def quarter : ℝ≥0 := ⟨1 / 4, by norm_num⟩

/-- Extract the `ℝ≥0` proxy `1/4` from `centered_score_isSubGaussian`. -/
private theorem centered_score_hasSubgaussianMGF (P : PMF ι) {Z : Ω → ι} (hZ : Measurable Z)
    (hlaw : μ.map Z = P.toMeasure) {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun ω => f (Z ω) - expectation P f) quarter μ :=
  (centered_score_isSubGaussian P hZ hlaw hf).choose_spec

variable {n : ℕ}

/-- The sample mean of the score `f` over the draws `Z₀, …, Z_{n-1}`. -/
noncomputable def sampleMean (f : ι → ℝ) (Z : ℕ → Ω → ι) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, f (Z i ω)) / n

/-- **Upper tail of the sample mean (Hoeffding).** Let `Z₀, …, Z_{n-1}` be independent draws from
`P` and let the score `f` take values in `[0, 1]`. The sample mean of `f` exceeds the true mean
`E_P[f]` by at least `ε` with probability at most `exp(-2 n ε²)`. Uses Mathlib's Hoeffding
inequality with the sub-Gaussian proxy `1/4` of `centered_score_isSubGaussian`. -/
theorem sampleMean_deviation_le (P : PMF ι) {Z : ℕ → Ω → ι} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {f : ι → ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ sampleMean f Z n ω - expectation P f} ≤ exp (-2 * n * ε ^ 2) := by
  have hfm : Measurable f := measurable_of_finite f
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hind' : iIndepFun (fun i ω => f (Z i ω) - expectation P f) μ :=
    hind.comp (fun _ x => f x - expectation P f) fun _ => (hfm.sub_const _)
  have hH := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (μ := μ) hind'
    (c := quarter) (n := n)
    (fun i _ => centered_score_hasSubgaussianMGF P (hZ i) (hlaw i) hf) (ε := n * ε)
    (by positivity)
  have hset : {ω | ε ≤ sampleMean f Z n ω - expectation P f} =
      {ω | n * ε ≤ ∑ i ∈ Finset.range n, (f (Z i ω) - expectation P f)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleMean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [div_sub' hnR.ne', le_div_iff₀ hnR]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hH.trans (le_of_eq ?_)
  have hq : (quarter : ℝ) = 1 / 4 := rfl
  congr 1
  rw [hq]
  field_simp
  ring

/-- **Lower tail of the sample mean (Hoeffding).** The mirror image of `sampleMean_deviation_le`:
the sample mean falls below `E_P[f]` by at least `ε` with probability at most `exp(-2 n ε²)`. -/
theorem sampleMean_deviation_le_neg (P : PMF ι) {Z : ℕ → Ω → ι} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {f : ι → ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ expectation P f - sampleMean f Z n ω} ≤ exp (-2 * n * ε ^ 2) := by
  have := Fintype.ofFinite ι
  have hf' : ∀ i, (fun j => 1 - f j) i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨by linarith [(hf i).2], by linarith [(hf i).1]⟩
  have hexp : expectation P (fun j => 1 - f j) = 1 - expectation P f := by
    rw [expectation_eq_sum, expectation_eq_sum]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hone : ∑ i, (P i).toReal = 1 := by
      have := expectation_const P 1
      rw [expectation_eq_sum] at this
      simpa using this
    rw [hone]
  have hmean : ∀ ω, sampleMean (fun j => 1 - f j) Z n ω = 1 - sampleMean f Z n ω := by
    intro ω
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    field_simp
  have h := sampleMean_deviation_le P hZ hind hlaw hf' hn hε
  rw [hexp] at h
  simp only [hmean] at h
  have hset : {ω | ε ≤ expectation P f - sampleMean f Z n ω} =
      {ω | ε ≤ 1 - sampleMean f Z n ω - (1 - expectation P f)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact h

/-- **Two-sided deviation of the sample mean.** The sample mean of a `[0, 1]`-valued score is
within `ε` of the true mean except with probability at most `2 exp(-2 n ε²)`. -/
theorem abs_sampleMean_deviation_le (P : PMF ι) {Z : ℕ → Ω → ι} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {f : ι → ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |sampleMean f Z n ω - expectation P f|} ≤ 2 * exp (-2 * n * ε ^ 2) := by
  have hsub : {ω | ε ≤ |sampleMean f Z n ω - expectation P f|} ⊆
      {ω | ε ≤ sampleMean f Z n ω - expectation P f} ∪
        {ω | ε ≤ expectation P f - sampleMean f Z n ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.1 hω with h | h
    · right; linarith
    · left; exact h
  calc μ.real {ω | ε ≤ |sampleMean f Z n ω - expectation P f|}
      ≤ μ.real ({ω | ε ≤ sampleMean f Z n ω - expectation P f} ∪
          {ω | ε ≤ expectation P f - sampleMean f Z n ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ sampleMean f Z n ω - expectation P f} +
          μ.real {ω | ε ≤ expectation P f - sampleMean f Z n ω} := measureReal_union_le _ _
    _ ≤ exp (-2 * n * ε ^ 2) + exp (-2 * n * ε ^ 2) :=
        add_le_add (sampleMean_deviation_le P hZ hind hlaw hf hn hε)
          (sampleMean_deviation_le_neg P hZ hind hlaw hf hn hε)
    _ = 2 * exp (-2 * n * ε ^ 2) := by ring

end Hoeffding

section IIA

open CausalAbstraction

variable {VL : Type*} {ValL : VL → Type*} {VH : Type*} {ValH : VH → Type*}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [∀ X, Nonempty (ValH X)] in
/-- Output match is a score in `[0, 1]`: it is `1` on a match and `0` otherwise. -/
theorem outputMatch_mem_Icc (outputs : Set VH) (a : Option (TotalSetting ValH))
    (b : TotalSetting ValH) : outputMatch outputs a b ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold outputMatch
  split_ifs <;> norm_num

/-- **A sample bound for interchange intervention accuracy** (Geiger et al., Definition 48).
Draw `n` aligned interventions independently from `P`. The fraction whose translated low-level run
matches the high-level run is within `ε` of the interchange intervention accuracy, except with
probability at most `2 exp(-2 n ε²)`. For example, `n ≥ ln(2/δ) / (2 ε²)` samples give accuracy
`ε` with confidence `1 - δ`. -/
theorem iia_sampleMean_deviation_le (L : CausalModel ValL) (H : CausalModel ValH)
    (A : Alignment ValL ValH) (outputs : Set VH) (P : PMF ι) (low : ι → PartialSetting ValL)
    {Z : ℕ → Ω → ι} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hlaw : ∀ i, μ.map (Z i) = P.toMeasure) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |sampleMean (fun i => outputMatch outputs
        (A.tau (L.intervene (hard (low i))).solve)
        (H.intervene (hard ((A.interventionMap (low i)).getD 1))).solve) Z n ω -
          interchangeInterventionAccuracy L H A outputs P low|} ≤
      2 * exp (-2 * n * ε ^ 2) :=
  abs_sampleMean_deviation_le P hZ hind hlaw (fun _ => outputMatch_mem_Icc _ _ _) hn hε

end IIA

section Sanity

/-- **Sanity: the hypotheses are satisfiable.** For every distribution `P` on a measurable type
there is a probability space with independent samples `Z i` of law `P`: the infinite product of
`P` with itself, and its coordinates. So the bounds above are not vacuous. -/
theorem exists_iid_samples {ι : Type*} [MeasurableSpace ι] (P : PMF ι) :
    ∃ (μ : Measure (ℕ → ι)) (_ : IsProbabilityMeasure μ) (Z : ℕ → (ℕ → ι) → ι),
      (∀ i, Measurable (Z i)) ∧ iIndepFun Z μ ∧ ∀ i, μ.map (Z i) = P.toMeasure := by
  have : IsProbabilityMeasure P.toMeasure := inferInstance
  refine ⟨Measure.infinitePi fun _ : ℕ => P.toMeasure, inferInstance, fun i ω => ω i,
    fun i => measurable_pi_apply i, ?_, fun i => Measure.infinitePi_map_eval _ i⟩
  exact iIndepFun_infinitePi (P := fun _ : ℕ => P.toMeasure) (X := fun _ x => x)
    (fun _ => measurable_id)

/-- A fair coin: the uniform distribution on `Bool`. -/
private noncomputable def fairCoin : PMF Bool := uniformPMF Finset.univ Finset.univ_nonempty

/-- The score "heads": `1` on `true`, `0` on `false`. -/
private def heads (b : Bool) : ℝ := if b then 1 else 0

/-- **Sanity: the bound has content.** There are independent flips `Z i` of a fair coin, on a
probability space, such that the sample mean of the score "heads" over `100` flips is within `0.2`
of the true mean except with probability at most `2 exp(-8)`, which is below `0.001`. The
statement records that the flips are measurable, independent and have the fair-coin law, so the
bound cannot be met by a degenerate choice of samples. -/
theorem coin_example :
    ∃ (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ) (Z : ℕ → (ℕ → Bool) → Bool),
      (∀ i, Measurable (Z i)) ∧ iIndepFun Z μ ∧ (∀ i, μ.map (Z i) = fairCoin.toMeasure) ∧
      μ.real {ω | (1 / 5 : ℝ) ≤ |sampleMean heads Z 100 ω - expectation fairCoin heads|} ≤
        2 * exp (-8) ∧ 2 * exp (-8 : ℝ) < 1 / 1000 := by
  obtain ⟨μ, hμ, Z, hZ, hind, hlaw⟩ := exists_iid_samples fairCoin
  refine ⟨μ, hμ, Z, hZ, hind, hlaw, ?_, ?_⟩
  · have h := abs_sampleMean_deviation_le (μ := μ) fairCoin hZ hind hlaw (f := heads)
      (fun b => by cases b <;> simp [heads]) (n := 100) (by norm_num) (ε := 1 / 5) (by norm_num)
    convert h using 3
    norm_num
  · have h1 : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h8 : (2.7 : ℝ) ^ 8 < exp 1 ^ 8 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h9 : exp 1 ^ 8 = exp 8 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h10 : (2000 : ℝ) < exp 8 := by
      rw [← h9]; linarith [show (2000 : ℝ) < 2.7 ^ 8 by norm_num]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 8)]
    linarith

end Sanity

end LeanInterp.Bridges
