import LeanInterp.Homogenization.Deviance
import LeanInterp.Homogenization.Profile

/-!
# Deviance as variance (Rios-Sialer, Appendix B.9.1, Eqs. B.29 and B.30)

Appendix B.9 carries the default behavior from one model to a population of agents. Its results
are stated in variances, so B.9.1 first ties the deviance to the variance of the axis scores.

The **orientation** of a response `y` is `B(y) - ⟨B⟩`. It has mean zero, so its mean squared
length is a sum of variances. The deviance is its dimension-normalized length `√(∑ᵢ vᵢ² / n)`.
So the mean square of the deviance is the average variance of the axes (Eq. B.29).

A characterization is **one-hot** when every response scores `1` on exactly one axis and `0` on
the others, as a choice of name does in a naming game. Then the default behavior is a
probability vector and equals its own profile. Then `n E[∂²]` is the Gini-Simpson index
`1 - ∑ ⟨B_i⟩²` (Eq. B.30). Under a one-hot characterization the two symptoms of homogenization,
the profile entropy and the mean deviance, vanish together.

## Main declarations

* `meanSqDeviance`, `axisVariance`: `E[∂²]` and `Var[B_i]`.
* `meanSqDeviance_eq_variance_add_sq`, `meanSqDeviance_eq_avg_axisVariance`: Eq. B.29.
* `devianceVariance_le_meanSqDeviance`, `meanSqDeviance_le_expectedDeviance`: the chain
  `Var[∂] ≤ E[∂²] ≤ E[∂]` stated below Eq. B.29.
* `IsOneHot`, `IsOneHot.defaultBehavior_isProbabilityVector`, `IsOneHot.profile_defaultBehavior`.
* `giniSimpson`, `IsOneHot.meanSqDeviance_eq`: Eq. B.30.
* `giniSimpson_le_shannonEntropy`, `shannonEntropy_le_sqrt_giniSimpson`: the two diversity orders
  bound each other.
* `IsOneHot.symptoms_vanish_together`: the profile entropy tends to `0` exactly when the mean
  deviance does.
-/

namespace LeanInterp.Homogenization

open Finset Filter Topology Real

variable {Y : Type*} [Finite Y] {n : ℕ}

/-! ### Eq. B.29: the mean square of the deviance is the average axis variance -/

/-- **The mean square of the deviance**, `E[∂²]`, over the responses of `P`, measured from the
default behavior of `P` itself. -/
noncomputable def meanSqDeviance (P : PMF Y) (B : BehaviorCharacterization Y n) : ℝ :=
  expectation P fun y => localDeviance P B y ^ 2

/-- **The variance of axis `i`**, `Var[B_i(y)]`, under the responses of `P`. -/
noncomputable def axisVariance (P : PMF Y) (B : BehaviorCharacterization Y n) (i : Fin n) : ℝ :=
  expectation P fun y => (B.score y i - defaultBehavior P B i) ^ 2

omit [Finite Y] in
/-- **First half of Eq. B.29**: `E[∂²] = Var[∂] + E[∂]²`. This is the definition of the
variance, read backwards. -/
theorem meanSqDeviance_eq_variance_add_sq (P : PMF Y) (B : BehaviorCharacterization Y n) :
    meanSqDeviance P B = devianceVariance P B + expectedDeviance P B ^ 2 := by
  unfold meanSqDeviance devianceVariance
  ring

/-- Expectation passes through a finite sum over the axes. -/
theorem expectation_sum_fin (P : PMF Y) (f : Y → Fin n → ℝ) :
    expectation P (fun y => ∑ i, f y i) = ∑ i, expectation P fun y => f y i := by
  have := Fintype.ofFinite Y
  simp only [expectation_eq_sum, mul_sum]
  exact sum_comm

/-- **Second half of Eq. B.29**: `E[∂²] = (1/n) ∑ᵢ Var[B_i]`, for at least one axis. The squared
deviance is the mean of the squared orientation entries, and each entry has mean zero. -/
theorem meanSqDeviance_eq_avg_axisVariance (P : PMF Y) (B : BehaviorCharacterization Y n)
    (hn : 0 < n) : meanSqDeviance P B = (∑ i, axisVariance P B i) / n := by
  have hsq : ∀ y, localDeviance P B y ^ 2 =
      (∑ i, (B.score y i - defaultBehavior P B i) ^ 2) / n := fun y => by
    rw [localDeviance, deviance, rms_sq hn]
    rfl
  unfold meanSqDeviance axisVariance
  simp only [hsq, div_eq_mul_inv]
  rw [show (fun y => (∑ i, (B.score y i - defaultBehavior P B i) ^ 2) * (n : ℝ)⁻¹) =
      fun y => (n : ℝ)⁻¹ * ∑ i, (B.score y i - defaultBehavior P B i) ^ 2 from
      funext fun y => mul_comm _ _, expectation_const_mul, expectation_sum_fin, mul_comm]

omit [Finite Y] in
/-- **`Var[∂] ≤ E[∂²]`** (below Eq. B.29): the squared mean is nonnegative. -/
theorem devianceVariance_le_meanSqDeviance (P : PMF Y) (B : BehaviorCharacterization Y n) :
    devianceVariance P B ≤ meanSqDeviance P B := by
  rw [meanSqDeviance_eq_variance_add_sq]
  nlinarith [sq_nonneg (expectedDeviance P B)]

/-- **`E[∂²] ≤ E[∂]`** (below Eq. B.29): the deviance lies in `[0, 1]`, so `∂² ≤ ∂`. -/
theorem meanSqDeviance_le_expectedDeviance (P : PMF Y) (B : BehaviorCharacterization Y n) :
    meanSqDeviance P B ≤ expectedDeviance P B :=
  expectation_mono' P fun y => by
    have h := localDeviance_mem_Icc P B y
    nlinarith [h.1, h.2]

/-- `E[∂]² ≤ E[∂²]`: the variance is nonnegative. -/
theorem sq_expectedDeviance_le_meanSqDeviance (P : PMF Y) (B : BehaviorCharacterization Y n) :
    expectedDeviance P B ^ 2 ≤ meanSqDeviance P B := by
  rw [meanSqDeviance_eq_variance_add_sq]
  linarith [devianceVariance_nonneg P B]

/-! ### One-hot characterizations -/

/-- **One-hot characterization** (Appendix B.9.1). Every response scores `1` on exactly one axis
and `0` on all the others, as a choice of name does with one axis per name. -/
def IsOneHot (B : BehaviorCharacterization Y n) : Prop :=
  ∀ y, ∃ i, B.score y = Pi.single i 1

omit [Finite Y] in
/-- Under a one-hot characterization the scores of a response add up to `1`. -/
theorem IsOneHot.sum_score {B : BehaviorCharacterization Y n} (hB : IsOneHot B) (y : Y) :
    ∑ i, B.score y i = 1 := by
  obtain ⟨j, hj⟩ := hB y
  simp [hj]

omit [Finite Y] in
/-- Under a one-hot characterization every score is `0` or `1`, so it equals its square. -/
theorem IsOneHot.score_sq {B : BehaviorCharacterization Y n} (hB : IsOneHot B) (y : Y)
    (i : Fin n) : B.score y i ^ 2 = B.score y i := by
  obtain ⟨j, hj⟩ := hB y
  rw [hj]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **The default behavior of a one-hot characterization is a probability vector**
(Appendix B.9.1): its entries lie in `[0, 1]` and add up to `1`. -/
theorem IsOneHot.defaultBehavior_isProbabilityVector {B : BehaviorCharacterization Y n}
    (hB : IsOneHot B) (P : PMF Y) : IsProbabilityVector (defaultBehavior P B) := by
  refine ⟨fun i => (defaultBehavior_mem_Icc P B i).1, ?_⟩
  have h := expectation_sum_fin P fun y i => B.score y i
  simp only [hB.sum_score, expectation_const] at h
  exact h.symm

/-- **A one-hot default behavior equals its own behavior profile** (Appendix B.9.1): it already
adds up to `1`, so normalizing changes nothing. -/
theorem IsOneHot.profile_defaultBehavior {B : BehaviorCharacterization Y n} (hB : IsOneHot B)
    (P : PMF Y) : profile (defaultBehavior P B) = defaultBehavior P B := by
  funext i
  rw [profile, (hB.defaultBehavior_isProbabilityVector P).2, div_one]

/-- Each axis of a one-hot characterization is a binary score. A binary score with mean `μ` has
variance `μ (1 - μ)`. -/
theorem IsOneHot.axisVariance_eq {B : BehaviorCharacterization Y n} (hB : IsOneHot B)
    (P : PMF Y) (i : Fin n) :
    axisVariance P B i = defaultBehavior P B i * (1 - defaultBehavior P B i) := by
  unfold axisVariance
  rw [expectation_sq_sub]
  simp only [hB.score_sq]
  change defaultBehavior P B i - 2 * defaultBehavior P B i * defaultBehavior P B i +
    defaultBehavior P B i ^ 2 = _
  ring

/-! ### Eq. B.30: the Gini-Simpson index -/

/-- **The Gini-Simpson index** `1 - ∑ᵢ pᵢ²` of a vector: for a probability vector, the chance
that two independent draws differ. The sum `∑ pᵢ²` is the inverse of the Hill number of order
two (`hillNumber` with `q = 2`). -/
def giniSimpson (p : Fin n → ℝ) : ℝ := 1 - ∑ i, p i ^ 2

/-- For a probability vector the Gini-Simpson index is `∑ pᵢ (1 - pᵢ)`. -/
theorem giniSimpson_eq_sum {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    giniSimpson p = ∑ i, p i * (1 - p i) := by
  unfold giniSimpson
  simp only [mul_sub, mul_one, sum_sub_distrib, hp, sq]

/-- **Eq. B.30**: under a one-hot characterization, `n E[∂²] = 1 - ∑ᵢ ⟨B_i⟩²`, the Gini-Simpson
index of the default behavior. It extends Appendix B.3.1 from one binary axis to `n` axes. -/
theorem IsOneHot.meanSqDeviance_eq {B : BehaviorCharacterization Y n} (hB : IsOneHot B)
    (P : PMF Y) (hn : 0 < n) :
    n * meanSqDeviance P B = giniSimpson (defaultBehavior P B) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [meanSqDeviance_eq_avg_axisVariance P B hn, mul_div_cancel₀ _ hnR,
    giniSimpson_eq_sum (hB.defaultBehavior_isProbabilityVector P).2]
  exact sum_congr rfl fun i _ => hB.axisVariance_eq P i

/-! ### The two diversity orders bound each other -/

/-- For `x ≥ 0`, `-x ln x ≤ 2 √x`. Write `x = s²`. Then `-x ln x = 2 s (-s ln s) ≤ 2 s`,
because `-s ln s ≤ 1 - s ≤ 1`. -/
theorem negMulLog_le_two_sqrt {x : ℝ} (h0 : 0 ≤ x) : negMulLog x ≤ 2 * √x := by
  set s := √x with hs
  have hs0 : 0 ≤ s := sqrt_nonneg x
  have hx : x = s ^ 2 := (sq_sqrt h0).symm
  rw [hx, negMulLog, log_pow]
  have hsl : -(s * log s) ≤ 1 := by
    have := negMulLog_le_one_sub_self hs0
    rw [negMulLog] at this
    linarith
  push_cast
  nlinarith [hsl]

/-- **`-x ln x ≤ 2 √(2 x (1 - x))` on `[0, 1]`.** Below `1/2` use `-x ln x ≤ 2 √x`; above it use
`-x ln x ≤ 1 - x ≤ √(1 - x)`. -/
theorem negMulLog_le_sqrt_gini {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    negMulLog x ≤ 2 * √(2 * x * (1 - x)) := by
  rcases le_total x (1 / 2) with hx | hx
  · calc negMulLog x ≤ 2 * √x := negMulLog_le_two_sqrt h0
      _ ≤ 2 * √(2 * x * (1 - x)) := by
          gcongr
          nlinarith
  · have h1x : 0 ≤ 1 - x := by linarith
    calc negMulLog x ≤ 1 - x := negMulLog_le_one_sub_self h0
      _ = √((1 - x) ^ 2) := (sqrt_sq h1x).symm
      _ ≤ √(1 - x) := sqrt_le_sqrt (by nlinarith)
      _ ≤ √(2 * x * (1 - x)) := sqrt_le_sqrt (by nlinarith)
      _ ≤ 2 * √(2 * x * (1 - x)) := by nlinarith [sqrt_nonneg (2 * x * (1 - x))]

/-- **The Gini-Simpson index is at most the Shannon entropy**, for a probability vector:
`pᵢ (1 - pᵢ) ≤ -pᵢ ln pᵢ` term by term, from `ln p ≤ p - 1`. -/
theorem giniSimpson_le_shannonEntropy {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    giniSimpson p ≤ shannonEntropy p := by
  rw [giniSimpson_eq_sum hp.2, shannonEntropy]
  refine sum_le_sum fun i _ => ?_
  have h0 := hp.1 i
  rcases h0.lt_or_eq with hpos | hzero
  · have hlog := log_le_sub_one_of_pos hpos
    rw [negMulLog]
    nlinarith [mul_le_mul_of_nonneg_left hlog h0]
  · rw [← hzero]; simp

/-- **The Shannon entropy is at most `2 n √(2 GS)`**, for a probability vector on `n` entries.
Each term `pᵢ (1 - pᵢ)` is at most the whole index. So entropy is small when the index is. -/
theorem shannonEntropy_le_sqrt_giniSimpson {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    shannonEntropy p ≤ 2 * n * √(2 * giniSimpson p) := by
  have hterm : ∀ i, p i * (1 - p i) ≤ giniSimpson p := fun i => by
    rw [giniSimpson_eq_sum hp.2]
    exact single_le_sum (f := fun j => p j * (1 - p j))
      (fun j _ => mul_nonneg (hp.1 j) (by linarith [hp.le_one j])) (mem_univ i)
  rw [shannonEntropy]
  calc ∑ i, negMulLog (p i) ≤ ∑ _i : Fin n, 2 * √(2 * giniSimpson p) := by
        refine sum_le_sum fun i _ => (negMulLog_le_sqrt_gini (hp.1 i) (hp.le_one i)).trans ?_
        exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith [hterm i])) (by norm_num)
    _ = 2 * n * √(2 * giniSimpson p) := by simp; ring

/-- **Under a one-hot characterization the two symptoms vanish together** (Appendix B.9.1).
Let `P a` be a family of response distributions and `l` a limit along its index, such as
`a → ∞`. Along `l`, the profile entropy of the default behavior
(Eq. 14) tends to `0` exactly when the expected deviance (Eq. 15) does. The proof goes through
`n E[∂²] = GS` (Eq. B.30), `GS ≤ H ≤ 2 n √(2 GS)` and `E[∂]² ≤ E[∂²] ≤ E[∂]`. -/
theorem IsOneHot.symptoms_vanish_together {ι : Type*} {l : Filter ι}
    {B : BehaviorCharacterization Y n} (hB : IsOneHot B) (hn : 0 < n) (P : ι → PMF Y) :
    Tendsto (fun a => profileEntropy (defaultBehavior (P a) B)) l (𝓝 0) ↔
      Tendsto (fun a => expectedDeviance (P a) B) l (𝓝 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hprob := fun a => hB.defaultBehavior_isProbabilityVector (P a)
  have hH : ∀ a, profileEntropy (defaultBehavior (P a) B) =
      shannonEntropy (defaultBehavior (P a) B) := fun a => by
    rw [profileEntropy, hB.profile_defaultBehavior]
  have hGS : ∀ a, giniSimpson (defaultBehavior (P a) B) = n * meanSqDeviance (P a) B :=
    fun a => (hB.meanSqDeviance_eq (P a) hn).symm
  simp only [hH]
  constructor
  · intro h
    -- `n E[∂]² ≤ n E[∂²] = GS ≤ H`, so `E[∂]² → 0`.
    have hsq : Tendsto (fun a => expectedDeviance (P a) B ^ 2) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h.div_const (n : ℝ)) (fun a => sq_nonneg _)
        fun a => ?_
      have h1 := sq_expectedDeviance_le_meanSqDeviance (P a) B
      have h2 := giniSimpson_le_shannonEntropy (hprob a)
      rw [hGS a] at h2
      rw [le_div_iff₀ hnR]
      nlinarith
    have hsqrt := hsq.sqrt
    simp only [sqrt_zero] at hsqrt
    refine hsqrt.congr fun a => ?_
    exact sqrt_sq (expectedDeviance_mem_Icc (P a) B).1
  · intro h
    -- `H ≤ 2 n √(2 GS) = 2 n √(2 n E[∂²]) ≤ 2 n √(2 n E[∂])`.
    have hbound : Tendsto (fun a => 2 * n * √(2 * (n * expectedDeviance (P a) B))) l
        (𝓝 (2 * n * √(2 * (n * 0)))) :=
      ((h.const_mul (n : ℝ)).const_mul 2).sqrt.const_mul _
    simp only [mul_zero, sqrt_zero] at hbound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun a => shannonEntropy_nonneg (hprob a)) fun a => ?_
    refine (shannonEntropy_le_sqrt_giniSimpson (hprob a)).trans ?_
    rw [hGS a]
    gcongr
    exact meanSqDeviance_le_expectedDeviance (P a) B

/-! ### Sanity check -/

/-- The identity characterization on two names: response `i` scores `1` on axis `i`. -/
noncomputable def twoNames : BehaviorCharacterization (Fin 2) 2 where
  score y := Pi.single y 1
  score_mem y i := by
    by_cases h : i = y
    · subst h; simp
    · simp [h]

/-- The two-name characterization is one-hot, so the theorems above apply to it. -/
theorem twoNames_isOneHot : IsOneHot twoNames := fun y => ⟨y, rfl⟩

end LeanInterp.Homogenization
