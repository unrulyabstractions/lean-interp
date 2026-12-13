import LeanInterp.DifferentialTreatment.Covert
import LeanInterp.DifferentialTreatment.Selection

/-!
# Bridge: curation as coherent combination (steganography, result T5, finite core)

A curator juxtaposes `k` archives. Each archive carries the same faint code with amplitude `a`,
plus noise. The curator reads one statistic per archive and adds them up. Whether the code
survives the sum depends on **alignment**: whether the curator reads every archive in the
direction of the code.

We model one archive as a pair `(s, y)`. The sign `s` says whether the curator's reading is
aligned with the code; it is aligned with chance `(1 + ρ) / 2`, so the mean sign is `ρ`. The
noise `y` has law `p`, and the noise statistic `g(y)` has mean `0` and variance `σ²`. The
archive's statistic is `±a + g(y)` (`alignedStat`). Archives are independent (`alignLaw`).

* **Independent archives add means and variances** (`mean_combined`, `variance_combined`). For any
  per-archive statistic with mean `μ` and variance `v`, the sum over `k` archives has mean `k μ` and
  variance `k v`. So the ratio `mean² / variance` grows by the factor `k` (`snr_combined`).
* **Alignment sets the mean** (`curation_mean`, `curation_variance`). The sum has mean `k ρ a` and
  variance `k (σ² + (1 - ρ²) a²)`.
* **Aligned juxtaposition multiplies the signal-to-noise ratio by `k`** (`aligned_snr`). With
  `ρ = 1` the ratio is `k a² / σ²`, `k` times one archive's.
* **Misaligned juxtaposition does not** (`misaligned_mean`). With `ρ = 0` the mean is `0` for every
  `k`, and the code only adds to the variance. Coherent signal grows like `k`; incoherent signal
  grows like `√k`, like noise (`curation_secondMoment`).

These are exact identities on finite laws. The threshold statements of T5a and T5b need random
matrix theory and are not formalized.

## Main declarations

* `variance`, `combined`, `sum_iidLaw_mul_prod_apply`, `sum_iidLaw_mul_pair`.
* `mean_combined`, `secondMoment_combined`, `variance_combined`, `snr_combined`.
* `alignLaw`, `alignedStat`, `alignStat_mean`, `alignStat_variance`.
* `curation_mean`, `curation_variance`, `curation_secondMoment`, `aligned_snr`,
  `misaligned_mean`, `curation_nondegenerate`.
-/

namespace LeanInterp.Bridges.KLChainSteganography

open Finset LeanInterp LeanInterp.DifferentialTreatment

variable {Z : Type*} [Fintype Z]

/-! ### Sums of independent statistics -/

/-- The **variance** of a statistic `h` under a law `r`: `E[h²] - E[h]²`. -/
noncomputable def variance (r h : Z → ℝ) : ℝ := testMean r (fun z => h z ^ 2) - testMean r h ^ 2

/-- The **combined statistic** of `k` archives: the sum of one statistic per archive. -/
def combined (h : Z → ℝ) {k : ℕ} (zs : Fin k → Z) : ℝ := ∑ j, h (zs j)

/-- Under independent archives the mean of a product of per-archive factors is the product of
their means. -/
theorem sum_iidLaw_mul_prod_apply (r : Z → ℝ) {k : ℕ} (g : Fin k → Z → ℝ) :
    ∑ zs, iidLaw r k zs * ∏ i, g i (zs i) = ∏ i, ∑ z, r z * g i z := by
  rw [Fintype.prod_sum]
  simp only [iidLaw, prod_mul_distrib]

/-- **Two different archives are independent**: for `j ≠ j'`,
`E[h(z_j) h(z_{j'})] = E[h]²`. -/
theorem sum_iidLaw_mul_pair {r : Z → ℝ} (hr : ∑ z, r z = 1) {k : ℕ} {j j' : Fin k}
    (hjj : j ≠ j') (h : Z → ℝ) :
    ∑ zs, iidLaw r k zs * (h (zs j) * h (zs j')) = testMean r h ^ 2 := by
  set g : Fin k → Z → ℝ := fun i z => (if i = j then h z else 1) * (if i = j' then h z else 1)
  have pointwise : ∀ zs : Fin k → Z, ∏ i, g i (zs i) = h (zs j) * h (zs j') := fun zs => by
    simp only [g, prod_mul_distrib, Fintype.prod_ite_eq']
  have each : ∀ i, ∑ z, r z * g i z =
      (if i = j then testMean r h else 1) * (if i = j' then testMean r h else 1) := fun i => by
    by_cases hi : i = j
    · subst hi
      simp [g, hjj, testMean]
    · by_cases hi' : i = j'
      · subst hi'
        simp [g, hi, testMean]
      · simp [g, hi, hi', hr]
  simp only [← pointwise, sum_iidLaw_mul_prod_apply, each, prod_mul_distrib,
    Fintype.prod_ite_eq', sq]

/-- **Means add over archives**: the combined statistic has mean `k E[h]`. -/
theorem mean_combined {r : Z → ℝ} (hr : ∑ z, r z = 1) (k : ℕ) (h : Z → ℝ) :
    testMean (iidLaw r k) (combined h) = k * testMean r h := by
  have each : ∀ j : Fin k, ∑ zs, iidLaw r k zs * h (zs j) = testMean r h := fun j =>
    sum_iidLaw_mul_apply hr j h
  calc testMean (iidLaw r k) (combined h) = ∑ j, ∑ zs, iidLaw r k zs * h (zs j) := by
        simp only [testMean, combined, mul_sum]
        exact sum_comm
    _ = k * testMean r h := by
        simp only [each, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The combined statistic's second moment: `k E[h²] + (k² - k) E[h]²`. -/
theorem secondMoment_combined {r : Z → ℝ} (hr : ∑ z, r z = 1) (k : ℕ) (h : Z → ℝ) :
    testMean (iidLaw r k) (fun zs => combined h zs ^ 2) =
      k * testMean r (fun z => h z ^ 2) + ((k : ℝ) ^ 2 - k) * testMean r h ^ 2 := by
  have entry : ∀ j j' : Fin k, ∑ zs, iidLaw r k zs * (h (zs j) * h (zs j')) =
      testMean r h ^ 2 +
        if j = j' then testMean r (fun z => h z ^ 2) - testMean r h ^ 2 else 0 := fun j j' => by
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte, add_sub_cancel, ← sq]
      exact sum_iidLaw_mul_apply hr j fun z => h z ^ 2
    · simp only [hjj, ↓reduceIte, add_zero]
      exact sum_iidLaw_mul_pair hr hjj h
  have expand : ∀ zs : Fin k → Z, combined h zs ^ 2 = ∑ j, ∑ j', h (zs j) * h (zs j') :=
    fun zs => by rw [combined, sq, sum_mul_sum]
  calc testMean (iidLaw r k) (fun zs => combined h zs ^ 2)
      = ∑ j, ∑ j', ∑ zs, iidLaw r k zs * (h (zs j) * h (zs j')) := by
        simp only [testMean, expand, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
    _ = k * testMean r (fun z => h z ^ 2) + ((k : ℝ) ^ 2 - k) * testMean r h ^ 2 := by
        simp only [entry, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        ring

/-- **Variances add over archives**: the combined statistic has variance `k Var[h]`. -/
theorem variance_combined {r : Z → ℝ} (hr : ∑ z, r z = 1) (k : ℕ) (h : Z → ℝ) :
    variance (iidLaw r k) (combined h) = k * variance r h := by
  rw [variance, variance, secondMoment_combined hr, mean_combined hr]
  ring

/-- **The signal-to-noise ratio grows by `k`.** For `k ≥ 1` independent archives, the ratio
`mean² / variance` of the combined statistic is `k` times one archive's. -/
theorem snr_combined {r : Z → ℝ} (hr : ∑ z, r z = 1) {k : ℕ} (hk : 0 < k) (h : Z → ℝ) :
    testMean (iidLaw r k) (combined h) ^ 2 / variance (iidLaw r k) (combined h) =
      k * (testMean r h ^ 2 / variance r h) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [mean_combined hr, variance_combined hr]
  rcases eq_or_ne (variance r h) 0 with hv | hv
  · simp [hv]
  · field_simp

/-! ### The alignment model -/

variable {Y : Type*} [Fintype Y]

/-- The law of one archive: the alignment sign `s` is `true` with chance `(1 + ρ) / 2`, and the
noise `y` has law `p`, independently. -/
noncomputable def alignLaw (ρ : ℝ) (p : Y → ℝ) (z : Bool × Y) : ℝ :=
  coin ((1 + ρ) / 2) z.1 * p z.2

/-- The curator's statistic on one archive: the code `+a` if the reading is aligned, `-a` if it
is reversed, plus the noise statistic `g(y)`. -/
def alignedStat (a : ℝ) (g : Y → ℝ) (z : Bool × Y) : ℝ := (if z.1 then a else -a) + g z.2

/-- A sum over the noise of `c p(y) (d + g(y))` is `c d`, when `g` has mean `0` under `p`. -/
private theorem sum_affine {p g : Y → ℝ} (hp : ∑ y, p y = 1) (hg : ∑ y, p y * g y = 0)
    (c d : ℝ) : ∑ y, c * p y * (d + g y) = c * d := by
  have split : ∀ y, c * p y * (d + g y) = c * d * p y + c * (p y * g y) := fun y => by ring
  simp only [split, sum_add_distrib, ← mul_sum, hp, hg]
  ring

/-- A sum over the noise of `c p(y) (d + g(y))²` is `c (d² + σ²)`, when `g` has mean `0` and
second moment `σ²` under `p`. -/
private theorem sum_affine_sq {p g : Y → ℝ} (hp : ∑ y, p y = 1) (hg : ∑ y, p y * g y = 0)
    {σ2 : ℝ} (hg2 : ∑ y, p y * g y ^ 2 = σ2) (c d : ℝ) :
    ∑ y, c * p y * (d + g y) ^ 2 = c * (d ^ 2 + σ2) := by
  have split : ∀ y, c * p y * (d + g y) ^ 2 =
      c * d ^ 2 * p y + 2 * c * d * (p y * g y) + c * (p y * g y ^ 2) := fun y => by ring
  simp only [split, sum_add_distrib, ← mul_sum, hp, hg, hg2]
  ring

/-- The archive law has total mass `1` when the noise law does. -/
theorem sum_alignLaw (ρ : ℝ) {p : Y → ℝ} (hp : ∑ y, p y = 1) : ∑ z, alignLaw ρ p z = 1 := by
  simp only [alignLaw, Fintype.sum_prod_type, Fintype.sum_bool, coin, ↓reduceIte,
    Bool.false_eq_true, ← mul_sum, hp]
  ring

/-- One archive's statistic has mean `ρ a`. -/
theorem alignStat_mean (ρ a : ℝ) {p g : Y → ℝ} (hp : ∑ y, p y = 1)
    (hg : ∑ y, p y * g y = 0) : testMean (alignLaw ρ p) (alignedStat a g) = ρ * a := by
  simp only [testMean, alignLaw, alignedStat, Fintype.sum_prod_type, Fintype.sum_bool, coin,
    ↓reduceIte, Bool.false_eq_true, sum_affine hp hg]
  ring

/-- One archive's statistic has variance `σ² + (1 - ρ²) a²`. -/
theorem alignStat_variance (ρ a : ℝ) {p g : Y → ℝ} (hp : ∑ y, p y = 1)
    (hg : ∑ y, p y * g y = 0) {σ2 : ℝ} (hg2 : ∑ y, p y * g y ^ 2 = σ2) :
    variance (alignLaw ρ p) (alignedStat a g) = σ2 + (1 - ρ ^ 2) * a ^ 2 := by
  rw [variance, alignStat_mean ρ a hp hg]
  simp only [testMean, alignLaw, alignedStat, Fintype.sum_prod_type, Fintype.sum_bool, coin,
    ↓reduceIte, Bool.false_eq_true, sum_affine_sq hp hg hg2]
  ring

/-- **Alignment sets the combined mean** (T5): `k` archives give mean `k ρ a`. -/
theorem curation_mean (ρ a : ℝ) {p g : Y → ℝ} (hp : ∑ y, p y = 1)
    (hg : ∑ y, p y * g y = 0) (k : ℕ) :
    testMean (iidLaw (alignLaw ρ p) k) (combined (alignedStat a g)) = k * (ρ * a) := by
  rw [mean_combined (sum_alignLaw ρ hp), alignStat_mean ρ a hp hg]

/-- **The combined variance** (T5): `k (σ² + (1 - ρ²) a²)`. -/
theorem curation_variance (ρ a : ℝ) {p g : Y → ℝ} (hp : ∑ y, p y = 1)
    (hg : ∑ y, p y * g y = 0) {σ2 : ℝ} (hg2 : ∑ y, p y * g y ^ 2 = σ2) (k : ℕ) :
    variance (iidLaw (alignLaw ρ p) k) (combined (alignedStat a g)) =
      k * (σ2 + (1 - ρ ^ 2) * a ^ 2) := by
  rw [variance_combined (sum_alignLaw ρ hp), alignStat_variance ρ a hp hg hg2]

/-- **Coherent and incoherent energy** (T5). The combined statistic has second moment
`k (σ² + (1 - ρ²) a²) + (k ρ a)²`. With no noise, aligned archives (`ρ = 1`) give `k² a²` and
misaligned archives (`ρ = 0`) give `k a²`: coherent signal adds in amplitude, incoherent signal
adds in power, like noise. -/
theorem curation_secondMoment (ρ a : ℝ) {p g : Y → ℝ} (hp : ∑ y, p y = 1)
    (hg : ∑ y, p y * g y = 0) {σ2 : ℝ} (hg2 : ∑ y, p y * g y ^ 2 = σ2) (k : ℕ) :
    testMean (iidLaw (alignLaw ρ p) k) (fun zs => combined (alignedStat a g) zs ^ 2) =
      k * (σ2 + (1 - ρ ^ 2) * a ^ 2) + (k * (ρ * a)) ^ 2 := by
  have var := curation_variance ρ a hp hg hg2 k
  rw [variance, curation_mean ρ a hp hg] at var
  linarith

/-- **Aligned juxtaposition multiplies the signal-to-noise ratio by `k`** (T5a with `ρ = 1`). With
noise variance `σ² > 0`, the combined ratio `mean² / variance` is `k a² / σ²`, which is `k` times
the ratio `a² / σ²` of one aligned archive. -/
theorem aligned_snr (a : ℝ) {p g : Y → ℝ} (hp : ∑ y, p y = 1) (hg : ∑ y, p y * g y = 0)
    {σ2 : ℝ} (hσ : σ2 ≠ 0) (hg2 : ∑ y, p y * g y ^ 2 = σ2) {k : ℕ} (hk : 0 < k) :
    testMean (iidLaw (alignLaw 1 p) k) (combined (alignedStat a g)) ^ 2 /
        variance (iidLaw (alignLaw 1 p) k) (combined (alignedStat a g)) =
      k * (a ^ 2 / σ2) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [curation_mean 1 a hp hg, curation_variance 1 a hp hg hg2]
  simp only [one_pow, sub_self, zero_mul, add_zero, one_mul]
  field_simp

/-- **Misaligned juxtaposition does not lift the code** (T5b with `ρ = 0`). The combined mean is
`0` for every number `k` of archives, and the code only adds `k a²` to the variance. -/
theorem misaligned_mean (a : ℝ) {p g : Y → ℝ} (hp : ∑ y, p y = 1) (hg : ∑ y, p y * g y = 0)
    {σ2 : ℝ} (hg2 : ∑ y, p y * g y ^ 2 = σ2) (k : ℕ) :
    testMean (iidLaw (alignLaw 0 p) k) (combined (alignedStat a g)) = 0 ∧
      variance (iidLaw (alignLaw 0 p) k) (combined (alignedStat a g)) = k * (σ2 + a ^ 2) := by
  refine ⟨by rw [curation_mean 0 a hp hg]; ring, ?_⟩
  rw [curation_variance 0 a hp hg hg2]
  ring

/-- **Sanity check.** Fair coin noise with statistic `±1` has mean `0` and variance `1`, so it meets
every hypothesis with `σ² = 1`. Four aligned archives with amplitude `1` reach signal-to-noise
ratio `4`, while four misaligned archives have mean `0`. -/
theorem curation_nondegenerate :
    ∑ y, coin (1 / 2) y = 1 ∧ ∑ y, coin (1 / 2) y * (if y then (1 : ℝ) else -1) = 0 ∧
      ∑ y, coin (1 / 2) y * (if y then (1 : ℝ) else -1) ^ 2 = 1 ∧
      testMean (iidLaw (alignLaw 1 (coin (1 / 2))) 4)
          (combined (alignedStat 1 fun y => if y then 1 else -1)) ^ 2 /
        variance (iidLaw (alignLaw 1 (coin (1 / 2))) 4)
          (combined (alignedStat 1 fun y => if y then 1 else -1)) = 4 ∧
      testMean (iidLaw (alignLaw 0 (coin (1 / 2))) 4)
          (combined (alignedStat 1 fun y => if y then 1 else -1)) = 0 := by
  have hp : ∑ y, coin (1 / 2) y = 1 := by norm_num [coin]
  have hg : ∑ y, coin (1 / 2) y * (if y then (1 : ℝ) else -1) = 0 := by norm_num [coin]
  have hg2 : ∑ y, coin (1 / 2) y * (if y then (1 : ℝ) else -1) ^ 2 = 1 := by norm_num [coin]
  refine ⟨hp, hg, hg2, ?_, (misaligned_mean 1 hp hg hg2 4).1⟩
  rw [aligned_snr 1 hp hg one_ne_zero hg2 (by norm_num)]
  norm_num

end LeanInterp.Bridges.KLChainSteganography
