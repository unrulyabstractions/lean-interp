import LeanInterp.Bridges.KLChainDifferentialTreatment
import LeanInterp.KLChain.Binary

/-!
# Bridge: a hidden signal is a covert difference (steganography, results T1 and T8)

A **hidden signal in plain sight** is a coding practice inside an archive. A **warden** (the
dominant gaze, an archive's classifier) reads documents and tests them against a **cover law**
`P_C`, the law of documents that carry no code. Documents that carry the code follow the
**stego law** `P_S`. Cachin calls the code `ε`-secure when `D(P_C ‖ P_S) ≤ ε`. This is the
mathematics of covert differential treatment in `DifferentialTreatment`: the cover plays the
rest group's reply law, the stego law plays the treated group's, and the warden plays the auditor.

We transport the library's detection bounds to this reading.

* **Cachin's bound** (`cachin_iid`, `cachin_minDocs`). A warden that reads `n` independent
  documents, with false alarm `α` and power `π`, satisfies `kl(α ‖ π) ≤ n D(P_C ‖ P_S)`. So a
  code with divergence at most `ε` needs `n ≥ kl(α ‖ π) / ε` documents to be caught.
* **A likelihood-ratio budget gives order `1 / ε²`.** If every document's likelihood ratio lies in
  `[e^{-ε}, e^ε]` (`IsEpsCovert`), then every `[0, 1]` test moves by at most
  `(e^ε - 1) / (e^ε + 1) = tanh(ε / 2)` (`testShift_le_of_isEpsCovert`, `tanh_half_eq`). The
  symmetric divergence is at most `2 ε tanh(ε / 2)` (`symmetricKL_le_of_isEpsCovert`), so
  `D ≤ ε (e^ε - 1)` (`klDiv_le_eps_mul_expm1_of_isEpsCovert`), sharper than the library's
  `(e^ε - 1)²`. The warden then needs `kl(α ‖ π) ≤ n ε (e^ε - 1)` (`cachin_covert_minDocs`).
* **Legible together, opaque one by one** (T8). Under the budget, the posterior odds that one
  record carries the code stay within `e^{±ε}` of the prior odds
  (`posteriorOdds_le_of_isEpsCovert`, `le_posteriorOdds_of_isEpsCovert`). For a person with `k`
  records the factor becomes `e^{kε}` (`posteriorOdds_iid_le`). Per-record opacity does not
  give opacity over time.

The sharp bound `D ≤ ε tanh(ε / 2)` for the one-sided divergence is stated as the open
proposition `KLTanhBound`.

## Main declarations

* `absCont_iidLaw`, `cachin_iid`, `cachin_minDocs`.
* `testShift_le_of_isEpsCovert`, `totalVariationDist_le_tanh_of_isEpsCovert`, `tanh_half_eq`.
* `symmetricKL_le_of_isEpsCovert`, `klDiv_le_eps_mul_expm1_of_isEpsCovert`,
  `cachin_covert_minDocs`, `KLTanhBound`.
* `posteriorOdds`, `posteriorOdds_le_of_isEpsCovert`, `le_posteriorOdds_of_isEpsCovert`,
  `posteriorOdds_iid_le`.
* `steganography_nondegenerate`: the library's running example meets every hypothesis, and the
  new bounds are strictly sharper than the old ones there.
-/

namespace LeanInterp.Bridges.KLChainSteganography

open Finset Real LeanInterp LeanInterp.KLChain LeanInterp.DifferentialTreatment

variable {Y : Type*} [Fintype Y]

/-! ### Cachin's bound for `n` documents -/

omit [Fintype Y] in
/-- **Absolute continuity passes to `n` independent documents.** If the stego law puts weight
wherever the cover law does, the same holds for the laws of `n` documents. -/
theorem absCont_iidLaw {p q : Y → ℝ} (hpq : AbsCont p q) (n : ℕ) :
    AbsCont (iidLaw p n) (iidLaw q n) := by
  rw [← seqLaw_const_eq_iidLaw, ← seqLaw_const_eq_iidLaw]
  exact absCont_seqLaw (fun _ _ => hpq) n

/-- **Cachin's bound for a warden that reads `n` documents** (T1a). Let a test `φ` read `n`
independent documents. Its false alarm is its mean `α` under the cover law and its power is its
mean `π` under the stego law. Then `kl(α ‖ π) ≤ n D(P_C ‖ P_S)`. The divergence runs from the cover
to the stego law, as in Cachin's definition. We assume the stego law puts weight wherever the cover
law does. -/
theorem cachin_iid {pC pS : Y → ℝ} (hC : IsProbabilityVector pC) (hS : IsProbabilityVector pS)
    (hCS : AbsCont pC pS) (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys)
    (hφ1 : ∀ ys, φ ys ≤ 1) :
    binaryKL (testMean (iidLaw pC n) φ) (testMean (iidLaw pS n) φ) ≤ n * klDiv pC pS := by
  rw [← klDiv_iidLaw_of_absCont hC.2 hCS n]
  exact binaryKL_le_klDiv (iidLaw_isProbabilityVector hC n) (iidLaw_isProbabilityVector hS n)
    (absCont_iidLaw hCS n) hφ0 hφ1

/-- **An `ε`-secure code needs `n ≥ kl(α ‖ π) / ε` documents** (T1a). If `D(P_C ‖ P_S) ≤ ε`, every
warden with false alarm `α` and power `π` on `n` documents has `kl(α ‖ π) ≤ n ε`. -/
theorem cachin_minDocs {pC pS : Y → ℝ} (hC : IsProbabilityVector pC)
    (hS : IsProbabilityVector pS) (hCS : AbsCont pC pS) {ε : ℝ} (secure : klDiv pC pS ≤ ε)
    (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    binaryKL (testMean (iidLaw pC n) φ) (testMean (iidLaw pS n) φ) ≤ n * ε :=
  (cachin_iid hC hS hCS n hφ0 hφ1).trans
    (mul_le_mul_of_nonneg_left secure (Nat.cast_nonneg n))

/-! ### A likelihood-ratio budget: tests move by at most `tanh(ε / 2)` -/

/-- A test and its complement: `E_r[1 - φ] = 1 - E_r[φ]` for a probability vector `r`. -/
theorem testMean_one_sub {r : Y → ℝ} (hr : IsProbabilityVector r) (φ : Y → ℝ) :
    testMean r (fun y => 1 - φ y) = 1 - testMean r φ := by
  simp only [testMean, mul_sub, mul_one, sum_sub_distrib, hr.2]

/-- **Under a likelihood-ratio budget a test moves by at most `(e^ε - 1) / (e^ε + 1)`** (T1c, T8).
Write `a` for the test's mean under `p` and `b` for its mean under `q`. The budget gives
`a ≤ e^ε b` and, for the complementary test, `1 - b ≤ e^ε (1 - a)`. Adding the two gives
`(a - b)(e^ε + 1) ≤ e^ε - 1`. The bound is `tanh(ε / 2)` (`tanh_half_eq`). -/
theorem testShift_le_of_isEpsCovert {ε : ℝ} {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (covert : IsEpsCovert ε p q) {φ : Y → ℝ}
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∀ y, φ y ≤ 1) :
    testMean p φ - testMean q φ ≤ (exp ε - 1) / (exp ε + 1) := by
  have up := power_le_exp_mul_falsePositive covert hφ0
  have covert' : IsEpsCovert ε q p := fun y => ⟨(covert y).2, (covert y).1⟩
  have down := power_le_exp_mul_falsePositive covert' fun y => sub_nonneg.2 (hφ1 y)
  rw [testMean_one_sub hq, testMean_one_sub hp] at down
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The budget bounds total variation by `(e^ε - 1) / (e^ε + 1)`.** The likelihood-ratio test
attains the total variation, and it is a `[0, 1]` test. This sharpens
`totalVariationDist_le_of_isEpsCovert`, whose bound is `(e^ε - 1) / 2`. -/
theorem totalVariationDist_le_tanh_of_isEpsCovert {ε : ℝ} {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (covert : IsEpsCovert ε p q) :
    totalVariationDist p q ≤ (exp ε - 1) / (exp ε + 1) := by
  rw [← likelihoodRatioTest_advantage (hp.2.trans hq.2.symm)]
  exact testShift_le_of_isEpsCovert hp hq covert (fun y => (likelihoodRatioTest_mem p q y).1)
    fun y => (likelihoodRatioTest_mem p q y).2

/-- The bound `(e^ε - 1) / (e^ε + 1)` is the hyperbolic tangent of `ε / 2`. -/
theorem tanh_half_eq (ε : ℝ) : (exp ε - 1) / (exp ε + 1) = Real.tanh (ε / 2) := by
  have half : exp ε = exp (ε / 2) * exp (ε / 2) := by rw [← Real.exp_add, add_halves]
  have pos := Real.exp_pos (ε / 2)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, half, Real.exp_neg]
  field_simp

/-! ### The divergence under a budget -/

omit [Fintype Y] in
/-- Under a budget, a positive second law forces a positive first law. -/
theorem _root_.LeanInterp.DifferentialTreatment.IsEpsCovert.pos_of_pos {ε : ℝ} {p q : Y → ℝ}
    (covert : IsEpsCovert ε p q) (hq : ∀ y, 0 < q y) (y : Y) : 0 < p y :=
  pos_of_mul_pos_right ((hq y).trans_le (covert y).2) (Real.exp_pos ε).le

omit [Fintype Y] in
/-- Under a budget each log likelihood ratio lies in `[-ε, ε]`, for positive laws. -/
theorem _root_.LeanInterp.DifferentialTreatment.IsEpsCovert.abs_log_div_le {ε : ℝ} {p q : Y → ℝ}
    (covert : IsEpsCovert ε p q) (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (y : Y) :
    |Real.log (p y / q y)| ≤ ε := by
  have upper : Real.log (p y / q y) ≤ ε := by
    rw [Real.log_le_iff_le_exp (div_pos (hp y) (hq y)), div_le_iff₀ (hq y)]
    exact (covert y).1
  have lower : Real.log (q y / p y) ≤ ε := by
    rw [Real.log_le_iff_le_exp (div_pos (hq y) (hp y)), div_le_iff₀ (hp y)]
    exact (covert y).2
  rw [← inv_div, Real.log_inv] at lower
  exact abs_le.2 ⟨by linarith, upper⟩

/-- **The symmetric divergence under a budget is at most `2 ε tanh(ε / 2)`.** For positive
probability vectors, `D(p ‖ q) + D(q ‖ p) = ∑ (p - q) log(p / q)`. Each log ratio is at most `ε`
in size, so the sum is at most `ε ∑ |p - q| = 2 ε TV(p, q)`, and the total variation is at most
`tanh(ε / 2)`. The bound is attained by the pair `(e^ε, 1) / (1 + e^ε)` and `(1, e^ε) / (1 + e^ε)`
(not proved here). -/
theorem symmetricKL_le_of_isEpsCovert {ε : ℝ} {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < q y) (covert : IsEpsCovert ε p q) :
    klDiv p q + klDiv q p ≤ 2 * ε * ((exp ε - 1) / (exp ε + 1)) := by
  have ppos := covert.pos_of_pos hpos
  have hε := covert.nonneg hp.2 hq.2
  have term : ∀ y, p y * Real.log (p y / q y) + q y * Real.log (q y / p y) ≤
      ε * |p y - q y| := fun y => by
    have flip : q y * Real.log (q y / p y) = -(q y * Real.log (p y / q y)) := by
      rw [← inv_div, Real.log_inv, mul_neg]
    rw [flip, ← sub_eq_add_neg, ← sub_mul]
    calc (p y - q y) * Real.log (p y / q y)
        ≤ |(p y - q y) * Real.log (p y / q y)| := le_abs_self _
      _ = |p y - q y| * |Real.log (p y / q y)| := abs_mul _ _
      _ ≤ |p y - q y| * ε :=
          mul_le_mul_of_nonneg_left (covert.abs_log_div_le ppos hpos y) (abs_nonneg _)
      _ = ε * |p y - q y| := mul_comm _ _
  have total : klDiv p q + klDiv q p ≤ ε * ∑ y, |p y - q y| := by
    rw [klDiv, klDiv, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun y _ => term y
  have tv := totalVariationDist_le_tanh_of_isEpsCovert hp hq covert
  have twice : ∑ y, |p y - q y| = 2 * totalVariationDist p q := by
    rw [totalVariationDist]
    ring
  rw [twice] at total
  nlinarith

/-- **Under a budget the divergence is at most `ε (e^ε - 1)`**, about `ε²` for small `ε`. This is
sharper than `klDiv_le_of_isEpsCovert`, whose bound is `(e^ε - 1)²`, since `ε ≤ e^ε - 1`. The
reverse divergence is nonnegative, so `D(p ‖ q)` is at most the symmetric divergence, and
`2 tanh(ε / 2) ≤ e^ε - 1`. -/
theorem klDiv_le_eps_mul_expm1_of_isEpsCovert {ε : ℝ} {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < q y)
    (covert : IsEpsCovert ε p q) : klDiv p q ≤ ε * (exp ε - 1) := by
  have hε := covert.nonneg hp.2 hq.2
  have symmetric := symmetricKL_le_of_isEpsCovert hp hq hpos covert
  have reverse := klDiv_nonneg hq.1 (covert.pos_of_pos hpos) (hq.2.trans hp.2.symm)
  have expm1 : 0 ≤ exp ε - 1 := by linarith [Real.one_le_exp hε]
  have halved : 2 * ((exp ε - 1) / (exp ε + 1)) ≤ exp ε - 1 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.one_le_exp hε]
  nlinarith

/-- **A likelihood-ratio budget needs order `1 / ε²` documents** (T1c). If every document's
likelihood ratio between cover and stego lies in `[e^{-ε}, e^ε]` and the stego law is positive,
every warden with false alarm `α` and power `π` on `n` documents has
`kl(α ‖ π) ≤ n ε (e^ε - 1)`. -/
theorem cachin_covert_minDocs {pC pS : Y → ℝ} (hC : IsProbabilityVector pC)
    (hS : IsProbabilityVector pS) (hpos : ∀ y, 0 < pS y) {ε : ℝ} (covert : IsEpsCovert ε pC pS)
    (n : ℕ) {φ : (Fin n → Y) → ℝ} (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    binaryKL (testMean (iidLaw pC n) φ) (testMean (iidLaw pS n) φ) ≤ n * (ε * (exp ε - 1)) :=
  cachin_minDocs hC hS (absCont_of_ne_zero fun y => (hpos y).ne')
    (klDiv_le_eps_mul_expm1_of_isEpsCovert hC hS hpos covert) n hφ0 hφ1

/-- **Open: the sharp divergence bound under a budget.** For `ε`-covert positive probability
vectors, `D(p ‖ q) ≤ ε tanh(ε / 2)`. The extremal pair of `symmetricKL_le_of_isEpsCovert` would
attain it. We prove only `D(p ‖ q) ≤ 2 ε tanh(ε / 2)`, a factor `2` weaker. -/
def KLTanhBound : Prop :=
  ∀ {Z : Type} [Fintype Z] (ε : ℝ) (p q : Z → ℝ), IsProbabilityVector p →
    IsProbabilityVector q → (∀ z, 0 < q z) → IsEpsCovert ε p q →
    klDiv p q ≤ ε * Real.tanh (ε / 2)

/-! ### Legible together, opaque one by one (T8) -/

/-- The **posterior odds** that a record carries the code, after seeing the output `z`. The prior
probability that it carries the code is `prior`. The record's law is `p₁` if it carries the code and
`p₀` if not. By Bayes' rule the posterior odds are the prior odds `prior / (1 - prior)` times the
likelihood ratio `p₁(z) / p₀(z)`. -/
noncomputable def posteriorOdds (prior : ℝ) (p₁ p₀ : Y → ℝ) (z : Y) : ℝ :=
  prior * p₁ z / ((1 - prior) * p₀ z)

omit [Fintype Y] in
/-- The posterior odds are the prior odds times the likelihood ratio. -/
theorem posteriorOdds_eq (prior : ℝ) (p₁ p₀ : Y → ℝ) (z : Y) :
    posteriorOdds prior p₁ p₀ z = prior / (1 - prior) * (p₁ z / p₀ z) :=
  mul_div_mul_comm _ _ _ _

omit [Fintype Y] in
/-- **One record moves the odds up by at most `e^ε`** (T8). If the release `p₁` (the record
carries the code) and `p₀` (it does not) are `ε`-covert, the posterior odds after any output of
positive probability are at most `e^ε` times the prior odds, for every prior in `[0, 1)`. -/
theorem posteriorOdds_le_of_isEpsCovert {ε : ℝ} {p₁ p₀ : Y → ℝ} (covert : IsEpsCovert ε p₁ p₀)
    {prior : ℝ} (hprior0 : 0 ≤ prior) (hprior1 : prior < 1) {z : Y} (hz : 0 < p₀ z) :
    posteriorOdds prior p₁ p₀ z ≤ exp ε * (prior / (1 - prior)) := by
  have ratio : p₁ z / p₀ z ≤ exp ε := by
    rw [div_le_iff₀ hz]
    exact (covert z).1
  rw [posteriorOdds_eq, mul_comm (exp ε)]
  exact mul_le_mul_of_nonneg_left ratio (div_nonneg hprior0 (by linarith))

omit [Fintype Y] in
/-- **One record moves the odds down by at most `e^ε`** (T8): the posterior odds are at least
`e^{-ε}` times the prior odds. -/
theorem le_posteriorOdds_of_isEpsCovert {ε : ℝ} {p₁ p₀ : Y → ℝ} (covert : IsEpsCovert ε p₁ p₀)
    {prior : ℝ} (hprior0 : 0 ≤ prior) (hprior1 : prior < 1) {z : Y} (hz : 0 < p₀ z) :
    exp (-ε) * (prior / (1 - prior)) ≤ posteriorOdds prior p₁ p₀ z := by
  have ratio : exp (-ε) ≤ p₁ z / p₀ z := by
    rw [le_div_iff₀ hz, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε)]
    exact (covert z).2
  rw [posteriorOdds_eq, mul_comm (exp (-ε))]
  exact mul_le_mul_of_nonneg_left ratio (div_nonneg hprior0 (by linarith))

omit [Fintype Y] in
/-- **A person with `k` records: the factor grows to `e^{kε}`** (T8 composition). If each record
of a person is released independently through `ε`-covert laws, the posterior odds after all `k`
records are at most `e^{kε}` times the prior odds. The same holds for a group of `k` people whose
records follow the same pair of laws and are judged jointly. Per-record opacity does not protect
a person over time, nor a group as a whole. -/
theorem posteriorOdds_iid_le {ε : ℝ} {p₁ p₀ : Y → ℝ} (h₁ : ∀ y, 0 ≤ p₁ y)
    (h₀ : ∀ y, 0 ≤ p₀ y) (covert : IsEpsCovert ε p₁ p₀) (k : ℕ) {prior : ℝ} (hprior0 : 0 ≤ prior)
    (hprior1 : prior < 1) {zs : Fin k → Y} (hz : 0 < iidLaw p₀ k zs) :
    posteriorOdds prior (iidLaw p₁ k) (iidLaw p₀ k) zs ≤ exp (k * ε) * (prior / (1 - prior)) :=
  posteriorOdds_le_of_isEpsCovert (covert.iidLaw h₁ h₀ k) hprior0 hprior1 hz

/-! ### Sanity checks -/

/-- **Sanity check.** The library's running example, cover `(1/2, 1/2)` and stego `(1/4, 3/4)`,
is `log 2`-covert. It meets every hypothesis of the bounds above. The likelihood-ratio test moves
by `1/4`, below the new bound `1/3 = (2 - 1)/(2 + 1)`, which is strictly below the old bound
`1/2 = (2 - 1)/2`. The new divergence bound `log 2 · (2 - 1)` is strictly below the old
`(2 - 1)² = 1`. A prior of `1/2` and the output `1` give posterior odds `3/2`, within `e^{log 2}`
times the prior odds `1`. -/
theorem steganography_nondegenerate :
    IsProbabilityVector evenLaw ∧ IsProbabilityVector skewLaw ∧ AbsCont evenLaw skewLaw ∧
      IsEpsCovert (Real.log 2) evenLaw skewLaw ∧
      totalVariationDist evenLaw skewLaw = 1 / 4 ∧
      (exp (Real.log 2) - 1) / (exp (Real.log 2) + 1) = 1 / 3 ∧
      Real.log 2 * (exp (Real.log 2) - 1) < (exp (Real.log 2) - 1) ^ 2 ∧
      posteriorOdds (1 / 2) skewLaw evenLaw 1 = 3 / 2 := by
  have two : exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have probE : IsProbabilityVector evenLaw :=
    ⟨fun y => by fin_cases y <;> norm_num [evenLaw], by norm_num [evenLaw, Fin.sum_univ_two]⟩
  have probS : IsProbabilityVector skewLaw :=
    ⟨fun y => by fin_cases y <;> norm_num [skewLaw], by norm_num [skewLaw, Fin.sum_univ_two]⟩
  refine ⟨probE, probS, absCont_of_ne_zero fun y => by fin_cases y <;> norm_num [skewLaw],
    fun y => ?_, ?_, by rw [two]; norm_num, ?_, ?_⟩
  · rw [two]
    fin_cases y <;> norm_num [skewLaw, evenLaw]
  · simp only [totalVariationDist, Fin.sum_univ_two, evenLaw, skewLaw]
    norm_num [abs_of_pos, abs_of_neg]
  · rw [two]
    have := Real.log_two_lt_d9
    norm_num
    linarith
  · norm_num [posteriorOdds, skewLaw, evenLaw]

end LeanInterp.Bridges.KLChainSteganography
