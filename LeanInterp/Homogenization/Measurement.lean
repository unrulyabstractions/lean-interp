import LeanInterp.Homogenization.AxisCovariance
import LeanInterp.Homogenization.PopulationsVariance

/-!
# Measuring the mean squared deviance from samples (Rios-Sialer, Section 4.2.2)

Section 4.2.2 estimates the default behavior from `N` sampled responses (Eq. 9) and says that the
statistics of the deviance are "estimated analogously". The deviance is measured from the default
behavior, which the sampler does not know. This file shows how to estimate the **mean squared
deviance** `E[∂²]` (`meanSqDeviance`, Appendix B.9.1) without knowing the default. Here
`RMS(v) = √((1/n) ∑ᵢ vᵢ²)` is the root mean square of the `n` entries of `v` (Eq. 8), and the
deviance of a response is the `RMS` of its offset from the default.

The key fact is a **pairwise identity**. Draw two responses `y` and `y'` independently from the
model. Half the mean squared distance between their score vectors is the mean squared deviance:
`E[∂²] = (1/2) E[RMS(B(y) − B(y'))²]`. The default behavior has dropped out.

Two consequences follow for `N` independent draws.

* The **pairwise U-statistic** is an average over all pairs of distinct draws. It averages
  `(1/2) RMS(B(yᵢ) − B(yⱼ))²` over the ordered pairs `i ≠ j`. For `N ≥ 2` it is an exactly
  unbiased estimate of `E[∂²]`.
* The **plug-in estimate** measures each draw from the sample mean and averages the squared
  deviances. It equals `(1 − 1/N)` times the U-statistic on every sample, so its mean is
  `(1 − 1/N) E[∂²]`. Multiplying by `N/(N − 1)` removes the bias. This is Bessel's correction.

Every statement holds for any real score function `s`. The noise model of
`MeasurementNoise.lean` uses scores outside `[0, 1]`.

## Main declarations

* `meanSqDevianceOf`: `E[∂²]` for any score function, with `meanSqDeviance_eq_meanSqDevianceOf`.
* `expectation_pair_rms_sq`, `meanSqDeviance_eq_half_pair`: the pairwise identity.
* `iidPMF`: the law of `N` independent draws, with `expectation_iidPMF_pair`.
* `pairUStatistic`, `expectation_pairUStatistic`, `expectation_pairUStatistic_score`.
* `plugInMeanSqDeviance`, `plugInMeanSqDeviance_eq`, `expectation_plugInMeanSqDeviance`.

The two-response sanity check `twoDraw_example` is in `MeasurementBinary.lean`.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Ω : Type*} {n : ℕ}

/-! ### The mean squared deviance of any score function -/

/-- The square of the dimension-normalized norm is the mean square, for every `n`. At `n = 0` both
sides are `0`. -/
theorem rms_sq_eq_mean (v : Fin n → ℝ) : rms v ^ 2 = (∑ i, v i ^ 2) / n := by
  rw [rms_eq, Real.sq_sqrt (div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n))]

/-- **The mean squared deviance of a score function** `s` under `P`. Each outcome `ω` is scored
by the vector `s ω`. Its deviance is the dimension-normalized distance from the mean score
`meanVec P s`. We average the squared deviance. -/
noncomputable def meanSqDevianceOf (P : PMF Ω) (s : Ω → Fin n → ℝ) : ℝ :=
  expectation P fun ω => rms (fun i => s ω i - meanVec P s i) ^ 2

/-- For a behavior characterization the general definition is the paper's `E[∂²]`. -/
theorem meanSqDeviance_eq_meanSqDevianceOf {Y : Type*} [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) : meanSqDeviance P B = meanSqDevianceOf P B.score :=
  rfl

/-- The variance of a real function, `E[(f − E f)²] = E[f²] − (E f)²`, written as a covariance of
`f` with itself. -/
theorem covariance_self_eq [Finite Ω] (P : PMF Ω) (f : Ω → ℝ) :
    covariance P f f = expectation P (fun ω => f ω ^ 2) - expectation P f ^ 2 := by
  rw [covariance_eq_sub]
  simp only [sq]

/-- **The mean squared deviance is the average variance of the axes** (Eq. B.29 for any
score function). -/
theorem meanSqDevianceOf_eq_sum_covariance [Finite Ω] (P : PMF Ω) (s : Ω → Fin n → ℝ) :
    meanSqDevianceOf P s = (∑ i, covariance P (fun ω => s ω i) (fun ω => s ω i)) / n := by
  have hsq : ∀ ω, rms (fun i => s ω i - meanVec P s i) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, (s ω i - meanVec P s i) * (s ω i - meanVec P s i) := fun ω => by
    rw [rms_sq_eq_mean, div_eq_inv_mul]
    simp only [sq]
  unfold meanSqDevianceOf
  simp only [hsq]
  rw [expectation_const_mul, expectation_sum_fin, inv_mul_eq_div]
  rfl

/-! ### The pairwise identity -/

/-- **One axis of the pairwise identity.** For two independent draws `a, b` from `P`,
`E[(f a − f b)²] = 2 Var[f]`. -/
theorem expectation_pair_sq_sub [Finite Ω] (P : PMF Ω) (f : Ω → ℝ) :
    expectation P (fun a => expectation P fun b => (f a - f b) ^ 2) = 2 * covariance P f f := by
  have inner : ∀ a, expectation P (fun b => (f a - f b) ^ 2) =
      (f a ^ 2 + (-2 * expectation P f) * f a) + expectation P (fun b => f b ^ 2) := fun a => by
    have hflip : (fun b => (f a - f b) ^ 2) = fun b => (f b - f a) ^ 2 :=
      funext fun b => by ring
    rw [hflip, expectation_sq_sub]
    ring
  simp only [inner]
  rw [expectation_add', expectation_add', expectation_const_mul, expectation_const,
    covariance_self_eq]
  ring

/-- **The pairwise identity for any score function.** For two independent draws `a, b` from
`P`, the mean of `RMS(s a − s b)²` is twice the mean squared deviance. -/
theorem expectation_pair_rms_sq [Finite Ω] (P : PMF Ω) (s : Ω → Fin n → ℝ) :
    expectation P (fun a => expectation P fun b => rms (fun i => s a i - s b i) ^ 2) =
      2 * meanSqDevianceOf P s := by
  have hsq : ∀ a b, rms (fun i => s a i - s b i) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, (s a i - s b i) ^ 2 := fun a b => by
    rw [rms_sq_eq_mean, div_eq_inv_mul]
  simp only [hsq, expectation_const_mul, expectation_sum_fin]
  rw [meanSqDevianceOf_eq_sum_covariance]
  simp only [expectation_pair_sq_sub, ← mul_sum]
  ring

/-- **The pairwise identity** (our addition to Section 4.2.2). For two responses `y, y'` drawn
independently from `P`, `E[∂²] = (1/2) E[RMS(B(y) − B(y'))²]`. The right side does not mention
the default behavior. -/
theorem meanSqDeviance_eq_half_pair {Y : Type*} [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) :
    meanSqDeviance P B = (1 / 2) * expectation P
      (fun y => expectation P fun y' => rms (fun i => B.score y i - B.score y' i) ^ 2) := by
  rw [expectation_pair_rms_sq, meanSqDeviance_eq_meanSqDevianceOf]
  ring

/-! ### Independent draws -/

/-- The weights `∏ₖ P(yₖ)` of `N` independent draws add up to `1`. -/
theorem sum_prod_pmf [Fintype Ω] (P : PMF Ω) (N : ℕ) :
    ∑ ys : Fin N → Ω, ∏ k, P (ys k) = 1 := by
  rw [← Fintype.piFinset_univ, sum_prod_piFinset univ fun _ y => P y]
  have h1 : ∑ y, P y = 1 := by simpa using P.tsum_coe
  simp [h1]

/-- **The law of `N` independent draws from `P`.** A sample is a tuple `ys : Fin N → Ω`. Its
probability is the product `∏ₖ P(yₖ)`. -/
noncomputable def iidPMF [Fintype Ω] (P : PMF Ω) (N : ℕ) : PMF (Fin N → Ω) :=
  PMF.ofFintype (fun ys => ∏ k, P (ys k)) (sum_prod_pmf P N)

/-- **Independent draws factor products.** The mean of `∏ₖ hₖ(yₖ)` is `∏ₖ E[hₖ]`. -/
theorem expectation_iidPMF_prod [Fintype Ω] (P : PMF Ω) (N : ℕ) (h : Fin N → Ω → ℝ) :
    expectation (iidPMF P N) (fun ys => ∏ k, h k (ys k)) = ∏ k, expectation P (h k) := by
  simp only [expectation_eq_sum, iidPMF, PMF.ofFintype_apply, ENNReal.toReal_prod]
  rw [← sum_prod_piFinset univ fun k y => (P y).toReal * h k y, Fintype.piFinset_univ]
  exact sum_congr rfl fun ys _ => by rw [prod_mul_distrib]

/-- **Two different draws are independent.** For `i ≠ j`, the mean of `f(yᵢ) g(yⱼ)` is
`E[f] E[g]`. -/
theorem expectation_iidPMF_mul [Fintype Ω] (P : PMF Ω) {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (f g : Ω → ℝ) :
    expectation (iidPMF P N) (fun ys => f (ys i) * g (ys j)) =
      expectation P f * expectation P g := by
  classical
  -- `h k` is `f` at draw `i`, `g` at draw `j`, and `1` elsewhere, so the product factors.
  let h : Fin N → Ω → ℝ := fun k y => (if k = i then f y else 1) * (if k = j then g y else 1)
  have hprod : ∀ ys : Fin N → Ω, ∏ k, h k (ys k) = f (ys i) * g (ys j) := fun ys => by
    simp only [h, prod_mul_distrib, Fintype.prod_ite_eq']
  have hmean : ∀ k, expectation P (h k) =
      (if k = i then expectation P f else 1) * (if k = j then expectation P g else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [h, hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [h, hki]
      · simp [h, hki, hkj, expectation_const]
  simp only [← hprod]
  rw [expectation_iidPMF_prod, prod_congr rfl fun k _ => hmean k, prod_mul_distrib,
    Fintype.prod_ite_eq', Fintype.prod_ite_eq']

/-- **The pair of draws `i ≠ j` has the product law.** The mean of any `G(yᵢ, yⱼ)` is the mean
of `G` over two independent draws from `P`. -/
theorem expectation_iidPMF_pair [Fintype Ω] (P : PMF Ω) {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (G : Ω → Ω → ℝ) :
    expectation (iidPMF P N) (fun ys => G (ys i) (ys j)) =
      expectation P (fun a => expectation P fun b => G a b) := by
  classical
  -- Write `G` as a sum of indicator products, so the factoring lemma applies.
  let ind : Ω → Ω → ℝ := fun a y => if y = a then 1 else 0
  have hsplit : (fun ys : Fin N → Ω => G (ys i) (ys j)) =
      fun ys => ∑ a, ∑ b, G a b * (ind a (ys i) * ind b (ys j)) := funext fun ys => by
    simp [ind, mul_ite]
  have hind : ∀ a, expectation P (ind a) = (P a).toReal := fun a => by
    simp [ind, expectation_eq_sum]
  have hterm : ∀ a b, expectation (iidPMF P N) (fun ys => G a b * (ind a (ys i) * ind b (ys j))) =
      (P a).toReal * ((P b).toReal * G a b) := fun a b => by
    rw [expectation_const_mul, expectation_iidPMF_mul P hij, hind, hind]
    ring
  rw [hsplit, expectation_finset_sum]
  simp only [expectation_finset_sum (iidPMF P N), hterm]
  simp only [expectation_eq_sum, mul_sum]

/-! ### The pairwise U-statistic -/

/-- **The pairwise U-statistic** on a sample `y₁, …, y_N`. Average `(1/2) RMS(s(yᵢ) − s(yⱼ))²`
over the `N (N − 1)` ordered pairs with `i ≠ j`. For `N ≤ 1` there is no pair. Lean divides by
zero to get `0`, so the statistic is then `0`. -/
noncomputable def pairUStatistic (s : Ω → Fin n → ℝ) (N : ℕ) (ys : Fin N → Ω) : ℝ :=
  (∑ i, ∑ j ∈ univ.erase i, rms (fun a => s (ys i) a - s (ys j) a) ^ 2 / 2) / (N * (N - 1))

/-- **The U-statistic is exactly unbiased** for `N ≥ 2` independent draws: its mean is the mean
squared deviance of `s`. -/
theorem expectation_pairUStatistic [Fintype Ω] (P : PMF Ω) (s : Ω → Fin n → ℝ) {N : ℕ}
    (hN : 2 ≤ N) : expectation (iidPMF P N) (pairUStatistic s N) = meanSqDevianceOf P s := by
  have hterm : ∀ i j : Fin N, j ∈ univ.erase i →
      expectation (iidPMF P N) (fun ys => rms (fun a => s (ys i) a - s (ys j) a) ^ 2 / 2) =
        meanSqDevianceOf P s := fun i j hj => by
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    simp only [div_eq_mul_inv _ (2 : ℝ), mul_comm _ (2 : ℝ)⁻¹, expectation_const_mul]
    rw [expectation_iidPMF_pair P hij fun a b => rms (fun k => s a k - s b k) ^ 2,
      expectation_pair_rms_sq]
    ring
  have hcard : ∀ i : Fin N, ((univ.erase i).card : ℝ) = N - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  -- Each of the `N (N − 1)` pair terms has mean `E[∂²]`.
  have hsum : ∑ i : Fin N, ∑ j ∈ univ.erase i,
      expectation (iidPMF P N) (fun ys => rms (fun a => s (ys i) a - s (ys j) a) ^ 2 / 2) =
        N * (N - 1) * meanSqDevianceOf P s := by
    rw [sum_congr rfl fun i _ => sum_congr rfl (hterm i)]
    simp only [sum_const, nsmul_eq_mul, hcard, card_univ, Fintype.card_fin]
    ring
  unfold pairUStatistic
  simp only [div_eq_mul_inv _ ((N : ℝ) * (N - 1)), mul_comm _ ((N : ℝ) * (N - 1))⁻¹,
    expectation_const_mul, expectation_finset_sum]
  rw [hsum]
  field_simp

/-- **The U-statistic estimates `E[∂²]` without bias** (our addition to Section 4.2.2). Score
`N ≥ 2` independent responses with `B`. The mean of the U-statistic is `E[∂²]`. -/
theorem expectation_pairUStatistic_score {Y : Type*} [Fintype Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) {N : ℕ} (hN : 2 ≤ N) :
    expectation (iidPMF P N) (pairUStatistic B.score N) = meanSqDeviance P B :=
  expectation_pairUStatistic P B.score hN

/-! ### The plug-in estimate and Bessel's correction -/

/-- **The sample mean of the scores**, axis by axis: Eq. 9 for a score function. -/
noncomputable def sampleMeanScore (s : Ω → Fin n → ℝ) (N : ℕ) (ys : Fin N → Ω) : Fin n → ℝ :=
  fun a => (∑ k, s (ys k) a) / N

/-- **The plug-in estimate of `E[∂²]`.** Measure each draw from the sample mean, square the
deviance, and average over the `N` draws. -/
noncomputable def plugInMeanSqDeviance (s : Ω → Fin n → ℝ) (N : ℕ) (ys : Fin N → Ω) : ℝ :=
  (∑ k, rms (fun a => s (ys k) a - sampleMeanScore s N ys a) ^ 2) / N

/-- The scalar identity behind Bessel's correction: the squared distances from the sample mean
add up to the sum of all squared pairwise differences over `2N`. -/
theorem sum_sq_sub_mean {N : ℕ} (x : Fin N → ℝ) :
    ∑ k, (x k - (∑ l, x l) / N) ^ 2 = (∑ i, ∑ j, (x i - x j) ^ 2) / (2 * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The sum over ordered pairs `i ≠ j` of a pairwise squared distance is the sum over all pairs:
the diagonal terms vanish. -/
theorem sum_erase_rms_sq {N : ℕ} (s : Ω → Fin n → ℝ) (ys : Fin N → Ω) :
    ∑ i, ∑ j ∈ univ.erase i, rms (fun a => s (ys i) a - s (ys j) a) ^ 2 / 2 =
      ∑ i, ∑ j, rms (fun a => s (ys i) a - s (ys j) a) ^ 2 / 2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase univ _ (mem_univ i)]
  simp [rms]

/-- **The plug-in bias, sample by sample.** On every sample the plug-in estimate is `(1 − 1/N)`
times the U-statistic. Multiplying by `N/(N − 1)` (Bessel's correction) gives the U-statistic. -/
theorem plugInMeanSqDeviance_eq (s : Ω → Fin n → ℝ) (N : ℕ) (ys : Fin N → Ω) :
    plugInMeanSqDeviance s N ys = (1 - 1 / N) * pairUStatistic s N ys := by
  set T : ℝ := ∑ a, ∑ i, ∑ j, (s (ys i) a - s (ys j) a) ^ 2 with hT
  have hplug : plugInMeanSqDeviance s N ys = T / (2 * n * N ^ 2) := by
    unfold plugInMeanSqDeviance sampleMeanScore
    simp only [rms_sq_eq_mean, ← sum_div]
    rw [sum_comm]
    simp only [sum_sq_sub_mean, ← sum_div]
    rw [hT]
    field_simp
  have hswap : ∑ i, ∑ j, ∑ a, (s (ys i) a - s (ys j) a) ^ 2 = T := by
    rw [hT]
    calc _ = ∑ i, ∑ a, ∑ j, (s (ys i) a - s (ys j) a) ^ 2 :=
          sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_comm
  have hpair : (∑ i, ∑ j, rms (fun a => s (ys i) a - s (ys j) a) ^ 2 / 2) = T / (2 * n) := by
    simp only [rms_sq_eq_mean, ← sum_div]
    rw [hswap]
    ring
  unfold pairUStatistic
  rw [hplug, sum_erase_rms_sq, hpair]
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hT0 : T = 0 := by
      rw [hT]
      refine sum_eq_zero fun a _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have : i = j := Fin.ext (by omega)
      simp [this]
    simp [hT0]
  · have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp

/-- **The plug-in estimate is biased by the factor `1 − 1/N`** (our addition to Section 4.2.2).
For `N ≥ 1` independent draws its mean is `(1 − 1/N) E[∂²]`. -/
theorem expectation_plugInMeanSqDeviance [Fintype Ω] (P : PMF Ω) (s : Ω → Fin n → ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    expectation (iidPMF P N) (plugInMeanSqDeviance s N) = (1 - 1 / N) * meanSqDevianceOf P s := by
  have hfun : plugInMeanSqDeviance s N = fun ys => (1 - 1 / N) * pairUStatistic s N ys :=
    funext (plugInMeanSqDeviance_eq s N)
  rw [hfun, expectation_const_mul]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
  · rw [expectation_pairUStatistic P s h]

/-- **The plug-in estimate of `E[∂²]` is biased** for a behavior characterization: its mean is
`(1 − 1/N) E[∂²]`. -/
theorem expectation_plugInMeanSqDeviance_score {Y : Type*} [Fintype Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) {N : ℕ} (hN : 1 ≤ N) :
    expectation (iidPMF P N) (plugInMeanSqDeviance B.score N) =
      (1 - 1 / N) * meanSqDeviance P B :=
  expectation_plugInMeanSqDeviance P B.score hN

end LeanInterp.Homogenization
