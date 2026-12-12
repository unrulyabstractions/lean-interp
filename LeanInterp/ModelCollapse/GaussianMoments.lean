import Mathlib

/-!
# The moment recursions of recursive Gaussian fitting

Shumailov et al., *The Curse of Recursion* (arXiv 2305.17493v3), Sections 4.2, 4.3 and
Appendix A.2, and Theorem 3.1 of the Nature 2024 version.

Generation `0` has the true mean `μ` and standard deviation `σ > 0`. Generation `i + 1` draws
`Mᵢ ≥ 2` samples from the generation `i` model and fits the sample mean `μᵢ₊₁` and the unbiased
sample variance `σᵢ₊₁²`. We do not build the Gaussian laws. We record the moments of the fitted
parameters and the per-step facts they obey (`FitMoments`):

* `E[(μᵢ₊₁ - μ)²] = E[(μᵢ - μ)²] + E[σᵢ²]/Mᵢ`: the sample mean is unbiased, and its conditional
  variance is `σᵢ²/Mᵢ`;
* `E[σᵢ₊₁²] = E[σᵢ²]`: the sample variance is unbiased;
* `E[σᵢ₊₁] = cᵢ E[σᵢ]` with `0 < cᵢ < 1`: the sample standard deviation is biased downwards. For
  Gaussian data `cᵢ = E[χ_{Mᵢ-1}]/√(Mᵢ - 1)`, where `χ_{M-1}` is the square root of a
  chi-squared variable with `M - 1` degrees of freedom. `cᵢ < 1` is the strict Jensen inequality;
* `E|μᵢ₊₁ - μ| ≤ E|μᵢ - μ| + E[σᵢ]/√Mᵢ`: the triangle inequality and the Cauchy-Schwarz bound
  on `|μᵢ₊₁ - μᵢ|` given `σᵢ`, which is at most `σᵢ/√Mᵢ` on average.

The first, second and fourth facts hold whenever the `Mᵢ` samples are independent draws from a
fitted law with finite variance. The third needs a constant `cᵢ`, which holds when the refits
stay in a location-scale family, as Gaussian refits do from any original law with finite positive
variance. We take all four as hypotheses and do not derive them from Gaussian laws in Lean.
The two-point chain of
`TwoPoint.lean` (two-point laws, two samples) satisfies all of them (`twoPointMoments`).

`O(2)` is the paper's notation for terms of second order in the `1/Mᵢ`.

## Results

* **Exact variance** (Section 4.2): `Var(Xⁿ) = σ² (1 + 1/M₀ + ⋯ + 1/M_{n-1})`
  (`sampleVariance_eq`). The paper states this up to `O(2)` terms. The remainder is `0`.
* **Exact risk** (Eq. 4): `E[R] = E[(μₙ - μ)² + (σₙ - σ)²] = σ² ∑_{i<n} 1/Mᵢ + 2σ²(1 - ∏_{i<n} cᵢ)`
  (`risk_eq`). It lies between `σ² ∑ 1/Mᵢ` and `σ² ∑ 1/Mᵢ + 2σ²` (`risk_bounds`).
* **Divergence** (Eq. 4, Theorem 3.1): if `Mᵢ ≤ C(i + 1)` the risk tends to infinity
  (`tendsto_risk_atTop`). The risk stays bounded exactly when `∑ 1/Mᵢ < ∞`
  (`bddAbove_risk_iff`). The risk is positive after one step (`risk_pos`).
* **Rate.** Eq. 4 gives the leading term `(3/2) σ² ∑ 1/Mᵢ`. For a constant sample size the exact
  risk divided by that term tends to `2/3` (`tendsto_risk_div_paperLeading`). The `O(2)`
  remainder grows with `n`, so Eq. 4 describes `n ≪ M` and overstates the slope for large `n`.
* **Collapse in mean, not in variance** (Theorem 3.1): `E[σₙ] → 0` (`tendsto_sdMean`) while
  `E[σₙ²] = σ²` for every `n` (`varMean_eq`), when every `cᵢ ≤ c < 1`. Informally, Markov's
  inequality then gives `σₙ → 0` in probability; we do not state that in Lean.
* **Bounded mean distance** (Section 4.2): `E|μₙ - μ| ≤ σ/(√2 (1 - c))` for every `n` when every
  `cᵢ ≤ c < 1` (`absErr_le`), while `E[(μₙ - μ)²] → ∞` for a constant sample size
  (`tendsto_meanSqErr`).
* **Noisy model** (Eq. 15): the exact recursion of the mean part (`noisy_meanSqErr_eq`).
* **Appendix A.2**: the per-step lower bound of Eq. 24, without its term `E‖εᵢ₊₁‖² ≥ 0`, is
  positive exactly when
  `M Tr Σ > 4 K² N` (`altBound_pos_iff`). There `N` is the dimension, `Tr Σ` the trace of the
  true covariance, and `K` the constant of the noise bound `‖εᵢ₊₁‖ ≤ K/Mᵢ`.
-/

namespace LeanInterp.ModelCollapse

open Finset Filter Topology

/-- **The moments of recursive mean-and-variance fitting** (Section 4.2). Each field is the
expectation of one quantity at generation `i`. The fields after `absErr` are hypotheses: the
per-step facts of the sample mean and the unbiased sample variance listed in the module
docstring. Note that `varMean i` is the mean of the fitted variance `E[σᵢ²]`, not the variance
of the fitted mean. -/
structure FitMoments where
  /-- The true standard deviation `σ` of generation `0`. -/
  sigma : ℝ
  /-- The sample size `Mᵢ` used to fit generation `i + 1`. -/
  size : ℕ → ℕ
  /-- The factor `cᵢ` with `E[σᵢ₊₁] = cᵢ E[σᵢ]`. -/
  sdFactor : ℕ → ℝ
  /-- `E[(μᵢ - μ)²]`, the mean squared error of the fitted mean. -/
  meanSqErr : ℕ → ℝ
  /-- `E[σᵢ²]`, the mean of the fitted variance. -/
  varMean : ℕ → ℝ
  /-- `E[σᵢ]`, the mean of the fitted standard deviation. -/
  sdMean : ℕ → ℝ
  /-- `E|μᵢ - μ|`, the mean absolute error of the fitted mean. -/
  absErr : ℕ → ℝ
  /-- The true standard deviation is positive. -/
  sigma_pos : 0 < sigma
  /-- Every sample has at least two points (Section 4, `Mᵢ ≥ 2`). -/
  two_le_size : ∀ i, 2 ≤ size i
  /-- The standard deviation factor is positive. -/
  sdFactor_pos : ∀ i, 0 < sdFactor i
  /-- The sample standard deviation is biased downwards (strict Jensen). -/
  sdFactor_lt_one : ∀ i, sdFactor i < 1
  /-- Generation `0` has the true mean. -/
  meanSqErr_zero : meanSqErr 0 = 0
  /-- Generation `0` has the true variance. -/
  varMean_zero : varMean 0 = sigma ^ 2
  /-- Generation `0` has the true standard deviation. -/
  sdMean_zero : sdMean 0 = sigma
  /-- Generation `0` has the true mean. -/
  absErr_zero : absErr 0 = 0
  /-- The sample mean is unbiased with conditional variance `σᵢ²/Mᵢ`. -/
  meanSqErr_succ : ∀ i, meanSqErr (i + 1) = meanSqErr i + varMean i / size i
  /-- The sample variance is unbiased. -/
  varMean_succ : ∀ i, varMean (i + 1) = varMean i
  /-- The sample standard deviation shrinks by the factor `cᵢ` on average. -/
  sdMean_succ : ∀ i, sdMean (i + 1) = sdFactor i * sdMean i
  /-- The triangle inequality and the Cauchy-Schwarz bound on one step of the mean. -/
  absErr_succ_le : ∀ i, absErr (i + 1) ≤ absErr i + sdMean i / Real.sqrt (size i)

namespace FitMoments

variable (F : FitMoments)

/-- **The variance of a sample at generation `n`**: `Var(Xⁿ) = E[σₙ²] + Var(μₙ)`, by the law of
total variance. The fitted mean is unbiased, so `Var(μₙ) = E[(μₙ - μ)²]`. -/
def sampleVariance (n : ℕ) : ℝ := F.varMean n + F.meanSqErr n

/-- **The risk** `E[R] = E[(μₙ - μ)² + (σₙ - σ)²]` of Eq. 4, the expected squared
Wasserstein-2 distance between `N(μ, σ²)` and `N(μₙ, σₙ²)`, with the square expanded. -/
def risk (n : ℕ) : ℝ := F.meanSqErr n + (F.varMean n - 2 * F.sigma * F.sdMean n + F.sigma ^ 2)

/-- **The leading term of Eq. 4**: `(3/2) σ² (1/M₀ + ⋯ + 1/M_{n-1})`. -/
noncomputable def paperLeading (n : ℕ) : ℝ :=
  3 / 2 * F.sigma ^ 2 * ∑ i ∈ range n, 1 / (F.size i : ℝ)

/-- The sample sizes are positive reals. -/
theorem size_pos (i : ℕ) : (0 : ℝ) < F.size i := by
  have := F.two_le_size i
  exact_mod_cast (by omega : 0 < F.size i)

/-- **The fitted variance is unbiased at every generation**: `E[σₙ²] = σ²`. -/
theorem varMean_eq (n : ℕ) : F.varMean n = F.sigma ^ 2 := by
  induction n with
  | zero => exact F.varMean_zero
  | succ n ih => rw [F.varMean_succ, ih]

/-- **The mean squared error of the fitted mean**: `E[(μₙ - μ)²] = σ² ∑_{i<n} 1/Mᵢ`. -/
theorem meanSqErr_eq (n : ℕ) :
    F.meanSqErr n = F.sigma ^ 2 * ∑ i ∈ range n, 1 / (F.size i : ℝ) := by
  induction n with
  | zero => simp [F.meanSqErr_zero]
  | succ n ih =>
    rw [F.meanSqErr_succ, ih, F.varMean_eq, sum_range_succ]
    ring

/-- **The exact variance of a sample** (Section 4.2): `Var(Xⁿ) = σ² (1 + ∑_{i<n} 1/Mᵢ)`. The
paper gives this formula up to `O(2)` terms. It is exact. -/
theorem sampleVariance_eq (n : ℕ) :
    F.sampleVariance n = F.sigma ^ 2 * (1 + ∑ i ∈ range n, 1 / (F.size i : ℝ)) := by
  rw [sampleVariance, F.varMean_eq, F.meanSqErr_eq]
  ring

/-- **A constant sample size** (Section 4.2): `Var(Xⁿ) = σ² (1 + n/M)`. -/
theorem sampleVariance_const {M : ℕ} (hM : ∀ i, F.size i = M) (n : ℕ) :
    F.sampleVariance n = F.sigma ^ 2 * (1 + n / M) := by
  rw [F.sampleVariance_eq]
  simp only [hM, sum_const, card_range, nsmul_eq_mul]
  ring

/-- **The mean of the fitted standard deviation**: `E[σₙ] = σ ∏_{i<n} cᵢ`. -/
theorem sdMean_eq (n : ℕ) : F.sdMean n = F.sigma * ∏ i ∈ range n, F.sdFactor i := by
  induction n with
  | zero => simp [F.sdMean_zero]
  | succ n ih =>
    rw [F.sdMean_succ, ih, prod_range_succ]
    ring

/-- The product of the standard deviation factors lies in `(0, 1]`. -/
theorem prod_sdFactor_mem (n : ℕ) :
    0 < ∏ i ∈ range n, F.sdFactor i ∧ ∏ i ∈ range n, F.sdFactor i ≤ 1 :=
  ⟨prod_pos fun i _ => F.sdFactor_pos i,
    prod_le_one₀ (fun i _ => (F.sdFactor_pos i).le) fun i _ => (F.sdFactor_lt_one i).le⟩

/-- **The exact risk** (Eq. 4):
`E[R] = σ² ∑_{i<n} 1/Mᵢ + 2σ² (1 - ∏_{i<n} cᵢ)`. -/
theorem risk_eq (n : ℕ) :
    F.risk n = F.sigma ^ 2 * ∑ i ∈ range n, 1 / (F.size i : ℝ) +
      2 * F.sigma ^ 2 * (1 - ∏ i ∈ range n, F.sdFactor i) := by
  rw [risk, F.meanSqErr_eq, F.varMean_eq, F.sdMean_eq]
  ring

/-- **Bounds on the risk**: `σ² ∑ 1/Mᵢ ≤ E[R] ≤ σ² ∑ 1/Mᵢ + 2σ²`. -/
theorem risk_bounds (n : ℕ) :
    F.sigma ^ 2 * ∑ i ∈ range n, 1 / (F.size i : ℝ) ≤ F.risk n ∧
      F.risk n ≤ F.sigma ^ 2 * ∑ i ∈ range n, 1 / (F.size i : ℝ) + 2 * F.sigma ^ 2 := by
  obtain ⟨h0, h1⟩ := F.prod_sdFactor_mem n
  have hs : 0 ≤ F.sigma ^ 2 := sq_nonneg _
  rw [F.risk_eq]
  constructor <;> nlinarith

/-- **The risk is positive after one generation** (Section 4.2): "the expected distance after
`n` steps remains non-zero". -/
theorem risk_pos {n : ℕ} (hn : 0 < n) : 0 < F.risk n := by
  have hsum : 0 < ∑ i ∈ range n, 1 / (F.size i : ℝ) :=
    sum_pos (fun i _ => by have := F.size_pos i; positivity) (nonempty_range_iff.2 hn.ne')
  have := F.sigma_pos
  exact lt_of_lt_of_le (by positivity) (F.risk_bounds n).1

/-- **The risk diverges for sample sizes that grow at most linearly** (Eq. 4, Theorem 3.1). If
`Mᵢ ≤ C (i + 1)` for every `i`, then `E[R] → ∞`. A constant size is the case `C = M`. -/
theorem tendsto_risk_atTop {C : ℝ} (hC : ∀ i, (F.size i : ℝ) ≤ C * (i + 1)) :
    Tendsto F.risk atTop atTop := by
  have hC0 : 0 < C := by
    have h := hC 0
    have := F.size_pos 0
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    linarith
  have hterm : ∀ i : ℕ, 1 / C * (1 / ((i : ℝ) + 1)) ≤ 1 / (F.size i : ℝ) := fun i => by
    rw [div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (F.size_pos i) (hC i)
  have hharm : Tendsto (fun n => F.sigma ^ 2 * (1 / C) *
      ∑ i ∈ range n, (1 / ((i : ℝ) + 1))) atTop atTop :=
    Tendsto.const_mul_atTop (by have := F.sigma_pos; positivity)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine tendsto_atTop_mono (fun n => ?_) hharm
  calc F.sigma ^ 2 * (1 / C) * ∑ i ∈ range n, (1 / ((i : ℝ) + 1))
      = F.sigma ^ 2 * ∑ i ∈ range n, 1 / C * (1 / ((i : ℝ) + 1)) := by
        rw [mul_assoc, mul_sum]
    _ ≤ F.sigma ^ 2 * ∑ i ∈ range n, 1 / (F.size i : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (sq_nonneg _)
    _ ≤ F.risk n := (F.risk_bounds n).1

/-- **The risk stays bounded exactly when `∑ 1/Mᵢ` converges** (Section 4.2). The paper says the
sample size must grow superlinearly. Growth at most linear makes the sum diverge
(`tendsto_risk_atTop`), and the exact criterion is the summability of `1/Mᵢ`. -/
theorem bddAbove_risk_iff :
    BddAbove (Set.range F.risk) ↔ Summable fun i => 1 / (F.size i : ℝ) := by
  have hnn : ∀ i, 0 ≤ 1 / (F.size i : ℝ) := fun i => by have := F.size_pos i; positivity
  have hs : 0 < F.sigma ^ 2 := by have := F.sigma_pos; positivity
  constructor
  · rintro ⟨B, hB⟩
    refine summable_of_sum_range_le hnn (c := B / F.sigma ^ 2) fun n => ?_
    rw [le_div_iff₀ hs, mul_comm]
    exact (F.risk_bounds n).1.trans (hB ⟨n, rfl⟩)
  · intro hsum
    refine ⟨F.sigma ^ 2 * ∑' i, 1 / (F.size i : ℝ) + 2 * F.sigma ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := hsum.sum_le_tsum (range n) fun i _ => hnn i
    have := (F.risk_bounds n).2
    nlinarith

/-- **The rate of Eq. 4 for a constant sample size.** With `Mᵢ = M` for every `i`, the exact
risk divided by the paper's leading term `(3/2) σ² n/M` tends to `2/3`. The mean contributes
`σ² n/M`. The standard deviation contributes `2σ²(1 - ∏ cᵢ) ≤ 2σ²`, which stays bounded. -/
theorem tendsto_risk_div_paperLeading {M : ℕ} (hM : ∀ i, F.size i = M) :
    Tendsto (fun n => F.risk n / F.paperLeading n) atTop (𝓝 (2 / 3)) := by
  have hMpos : (0 : ℝ) < M := hM 0 ▸ F.size_pos 0
  have hs : 0 < F.sigma ^ 2 := by have := F.sigma_pos; positivity
  have hsum : ∀ n, ∑ i ∈ range n, 1 / (F.size i : ℝ) = n / M := fun n => by
    simp only [hM, sum_const, card_range, nsmul_eq_mul]
    ring
  -- `E[R]/L = 2/3 + (4/3) M (1 - ∏ cᵢ) / n` for `n ≥ 1`.
  set d : ℕ → ℝ := fun n => 1 - ∏ i ∈ range n, F.sdFactor i
  have hd : ∀ n, 0 ≤ d n ∧ d n ≤ 1 := fun n => by
    obtain ⟨h0, h1⟩ := F.prod_sdFactor_mem n
    exact ⟨by simp only [d]; linarith, by simp only [d]; linarith⟩
  have hform : ∀ n : ℕ, 0 < n → F.risk n / F.paperLeading n = 2 / 3 + 4 / 3 * M * d n / n := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hσ : F.sigma ≠ 0 := F.sigma_pos.ne'
    rw [F.risk_eq, paperLeading, hsum]
    simp only [d]
    field_simp
    ring
  have hsmall : Tendsto (fun n : ℕ => 4 / 3 * M * d n / n) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => 4 / 3 * M / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hupper
    · have := (hd n).1
      positivity
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 := (hd n).2
      rw [div_le_div_iff_of_pos_right hnR]
      nlinarith
  have hlim : Tendsto (fun n : ℕ => 2 / 3 + 4 / 3 * M * d n / n) atTop (𝓝 (2 / 3)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsmall
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hform n hn).symm

/-- If `cᵢ ≤ c` for every `i`, then `E[σₙ] ≤ σ cⁿ`. -/
theorem sdMean_le_pow {c : ℝ} (hc : ∀ i, F.sdFactor i ≤ c) (n : ℕ) :
    F.sdMean n ≤ F.sigma * c ^ n := by
  rw [F.sdMean_eq]
  refine mul_le_mul_of_nonneg_left ?_ F.sigma_pos.le
  calc ∏ i ∈ range n, F.sdFactor i ≤ ∏ _i ∈ range n, c :=
        prod_le_prod₀ (fun i _ => (F.sdFactor_pos i).le) fun i _ => hc i
    _ = c ^ n := by rw [prod_const, card_range]

/-- The mean of the fitted standard deviation is nonnegative. -/
theorem sdMean_nonneg (n : ℕ) : 0 ≤ F.sdMean n := by
  rw [F.sdMean_eq]
  exact mul_nonneg F.sigma_pos.le (F.prod_sdFactor_mem n).1.le

/-- **The fitted standard deviation collapses in mean** (Theorem 3.1). If `cᵢ ≤ c < 1` for every
`i`, then `E[σₙ] ≤ σ cⁿ → 0`. Informally, Markov's inequality then gives `σₙ → 0` in
probability. Yet `E[σₙ²] = σ²` at every generation (`varMean_eq`). -/
theorem tendsto_sdMean {c : ℝ} (hc : ∀ i, F.sdFactor i ≤ c) (hc1 : c < 1) :
    Tendsto F.sdMean atTop (𝓝 0) := by
  have hc0 : 0 ≤ c := (F.sdFactor_pos 0).le.trans (hc 0)
  have hupper : Tendsto (fun n => F.sigma * c ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul F.sigma
  exact squeeze_zero F.sdMean_nonneg (F.sdMean_le_pow hc) hupper

/-- **The mean squared error of the fitted mean diverges** for a constant sample size. -/
theorem tendsto_meanSqErr {M : ℕ} (hM : ∀ i, F.size i = M) :
    Tendsto F.meanSqErr atTop atTop := by
  have hMpos : (0 : ℝ) < M := hM 0 ▸ F.size_pos 0
  have hs : 0 < F.sigma ^ 2 := by have := F.sigma_pos; positivity
  have heq : F.meanSqErr = fun n : ℕ => F.sigma ^ 2 / M * n := by
    funext n
    rw [F.meanSqErr_eq]
    simp only [hM, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [heq]
  exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop

/-- **The mean absolute error of the fitted mean stays bounded** (Section 4.2). If `cᵢ ≤ c < 1`
for every `i`, then `E|μₙ - μ| ≤ σ / (√2 (1 - c))` at every generation. The increments have
`E|μᵢ₊₁ - μᵢ| ≤ σ cⁱ/√2`, a convergent geometric series. -/
theorem absErr_le {c : ℝ} (hc : ∀ i, F.sdFactor i ≤ c) (hc1 : c < 1) (n : ℕ) :
    F.absErr n ≤ F.sigma / (Real.sqrt 2 * (1 - c)) := by
  have hc0 : 0 ≤ c := (F.sdFactor_pos 0).le.trans (hc 0)
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have hstep : ∀ i, F.sdMean i / Real.sqrt (F.size i) ≤ F.sigma * c ^ i / Real.sqrt 2 := by
    intro i
    have hsd : F.sdMean i ≤ F.sigma * c ^ i := F.sdMean_le_pow hc i
    have hsd0 : 0 ≤ F.sdMean i := F.sdMean_nonneg i
    have hroot : Real.sqrt 2 ≤ Real.sqrt (F.size i) :=
      Real.sqrt_le_sqrt (by exact_mod_cast F.two_le_size i)
    calc F.sdMean i / Real.sqrt (F.size i) ≤ F.sdMean i / Real.sqrt 2 :=
          div_le_div_of_nonneg_left hsd0 hsqrt2 hroot
      _ ≤ F.sigma * c ^ i / Real.sqrt 2 := div_le_div_of_nonneg_right hsd hsqrt2.le
  have hsum : ∀ n, F.absErr n ≤ ∑ i ∈ range n, F.sigma * c ^ i / Real.sqrt 2 := by
    intro n
    induction n with
    | zero => simp [F.absErr_zero]
    | succ n ih =>
      rw [sum_range_succ]
      linarith [F.absErr_succ_le n, hstep n]
  have hgeom : ∑ i ∈ range n, c ^ i ≤ 1 / (1 - c) := by
    rw [geom_sum_eq hc1.ne, le_div_iff₀ (by linarith)]
    have hpow : 0 ≤ c ^ n := pow_nonneg hc0 n
    have hne : c - 1 ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff_of_neg (by linarith)]
    nlinarith
  calc F.absErr n ≤ ∑ i ∈ range n, F.sigma * c ^ i / Real.sqrt 2 := hsum n
    _ = F.sigma / Real.sqrt 2 * ∑ i ∈ range n, c ^ i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ F.sigma / Real.sqrt 2 * (1 / (1 - c)) :=
        mul_le_mul_of_nonneg_left hgeom (by have := F.sigma_pos; positivity)
    _ = F.sigma / (Real.sqrt 2 * (1 - c)) := by
        have : 1 - c ≠ 0 := by linarith
        field_simp

/-- **Bounded in mean, unbounded in mean square** (Section 4.2). For a constant sample size and
`cᵢ ≤ c < 1`, the mean absolute error of the fitted mean stays below a constant while its mean
squared error tends to infinity. The divergence of Eq. 4 is a divergence of second moments. -/
theorem absErr_bounded_meanSqErr_unbounded {M : ℕ} (hM : ∀ i, F.size i = M) {c : ℝ}
    (hc : ∀ i, F.sdFactor i ≤ c) (hc1 : c < 1) :
    (∀ n, F.absErr n ≤ F.sigma / (Real.sqrt 2 * (1 - c))) ∧ Tendsto F.meanSqErr atTop atTop :=
  ⟨F.absErr_le hc hc1, F.tendsto_meanSqErr hM⟩

end FitMoments

/-- **A moment sequence that satisfies every hypothesis of `FitMoments`**: `σ = 1`, two samples
per generation, `cᵢ = 1/2`. It checks that the hypotheses are consistent with `σ > 0` and
`cᵢ < 1`. It is not the moment sequence of a random chain: `absErr = 0` while `meanSqErr > 0`.
The two-point chain gives a realized example (`twoPointMoments`). -/
noncomputable def exampleMoments : FitMoments where
  sigma := 1
  size := fun _ => 2
  sdFactor := fun _ => 1 / 2
  meanSqErr := fun n => n / 2
  varMean := fun _ => 1
  sdMean := fun n => (1 / 2) ^ n
  absErr := fun _ => 0
  sigma_pos := one_pos
  two_le_size := fun _ => le_rfl
  sdFactor_pos := fun _ => by norm_num
  sdFactor_lt_one := fun _ => by norm_num
  meanSqErr_zero := by simp
  varMean_zero := by norm_num
  sdMean_zero := by simp
  absErr_zero := rfl
  meanSqErr_succ := fun i => by push_cast; ring
  varMean_succ := fun _ => rfl
  sdMean_succ := fun i => by rw [pow_succ]; ring
  absErr_succ_le := fun i => by
    simp only [zero_add]
    positivity

/-- **Sanity check for `FitMoments`**: in `exampleMoments` the risk is `n/2 + 2(1 - 2⁻ⁿ)`. -/
theorem exampleMoments_risk (n : ℕ) :
    exampleMoments.risk n = n / 2 + 2 * (1 - (1 / 2) ^ n) := by
  rw [FitMoments.risk_eq]
  simp only [exampleMoments, sum_const, card_range, nsmul_eq_mul, prod_const]
  ring

/-! ### The noisy model and the alternative assumption -/

/-- **The mean part of Eq. 15** (Section 4.3). Let `aᵢ = E‖μᵢ - μ‖²` and `eᵢ = E‖εᵢ‖²`. Under
Assumptions 1 to 3 of Section 4.3 (the noise `ε` has conditional mean `0`, is a function of the
data, and is uncorrelated with the sample mean) the cross terms vanish and
`a_{i+1} = aᵢ + e_{i+1} + Tr Σ / Mᵢ`. Then
`aₙ = Tr Σ ∑_{i<n} 1/Mᵢ + ∑_{i<n} e_{i+1}`. The paper bounds the risk below by `aₙ`. -/
theorem noisy_meanSqErr_eq (a e : ℕ → ℝ) (size : ℕ → ℕ) (trace : ℝ) (h0 : a 0 = 0)
    (hstep : ∀ i, a (i + 1) = a i + e (i + 1) + trace / size i) (n : ℕ) :
    a n = trace * ∑ i ∈ range n, 1 / (size i : ℝ) + ∑ i ∈ range n, e (i + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hstep, ih, sum_range_succ, sum_range_succ]
    ring

/-- **Sanity check for `noisy_meanSqErr_eq`**: its hypotheses hold with nonzero noise,
`eᵢ = 1`, two samples per step and `Tr Σ = 2`, where `aₙ = 2n`. -/
theorem noisy_example (n : ℕ) :
    (2 * n : ℝ) = 2 * ∑ _i ∈ range n, (1 / 2 : ℝ) + ∑ _i ∈ range n, (1 : ℝ) := by
  have h := noisy_meanSqErr_eq (fun k => (2 * k : ℝ)) (fun _ => 1) (fun _ => 2) 2 (by simp)
    (fun i => by push_cast; ring) n
  simpa using h

/-- **When the bound of Appendix A.2 says something.** Eq. 24 bounds the per-step increase of
`E‖μᵢ - μ‖²` from below by `E‖εᵢ₊₁‖² + Tr Σ / M - 2K √N √(Tr Σ) / (M √M)`. We study the part
without the term `E‖εᵢ₊₁‖² ≥ 0`, which is the whole bound in the worst case `ε = 0`. For
positive `M`, `Tr Σ`, `K` and `N` this part is positive exactly when `M Tr Σ > 4 K² N`.
Here `T` stands for `Tr Σ`, `N` is the dimension and
`K` bounds the noise, `‖εᵢ₊₁‖ ≤ K/Mᵢ`. For smaller samples the bound is negative and gives no
information. The paper writes the second term as `O(3/2)`. -/
theorem altBound_pos_iff {M T K N : ℝ} (hM : 0 < M) (hT : 0 < T) (hK : 0 < K) (hN : 0 < N) :
    0 < T / M - 2 * K * Real.sqrt N * Real.sqrt T / (M * Real.sqrt M) ↔ 4 * K ^ 2 * N < M * T := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hrw : T / M - 2 * K * Real.sqrt N * Real.sqrt T / (M * Real.sqrt M) =
      Real.sqrt T * (Real.sqrt M * Real.sqrt T - 2 * K * Real.sqrt N) / (M * Real.sqrt M) := by
    have hTsq : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT.le).symm
    field_simp
    nth_rewrite 1 [hTsq]
    ring
  rw [hrw, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left hsT, sub_pos]
  have hlhs : 0 ≤ 2 * K * Real.sqrt N := by positivity
  have hrhs : 0 ≤ Real.sqrt M * Real.sqrt T := by positivity
  rw [← sq_lt_sq₀ hlhs hrhs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN.le, Real.sq_sqrt hM.le,
    Real.sq_sqrt hT.le]
  constructor <;> intro h <;> linarith

end LeanInterp.ModelCollapse
