import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Information measures on finite distributions

This file is the one home for the information measures that the papers of this repository
use on a finite set of outcomes. A distribution is a vector `p : A → ℝ` on a finite type `A`.
It is a **probability vector** when its entries are nonnegative and sum to `1`.

* **Shannon entropy** `H(p) = -∑ p(a) ln p(a)`, in nats. It measures how unpredictable `p`
  is. We build it on Mathlib's `Real.negMulLog x = -x ln x`. On two outcomes it is Mathlib's
  binary entropy `Real.binEntropy`.
* **Tsallis entropy** `H_t(p) = (1 - ∑ p(a)^t) / (t - 1)`, a one-parameter family that tends to
  Shannon entropy as `t → 1` (proved in `TextMagnitude.EntropyLimit`).
* **KL divergence** `D(p ‖ q) = ∑ p(a) ln (p(a) / q(a))`. It measures how badly `q`
  approximates `p`. We prove Gibbs' inequality `D ≥ 0` from Mathlib's `klFun`, the same
  integrand behind Mathlib's measure-theoretic `InformationTheory.klDiv`. KL fails the
  triangle inequality.
* **Jensen-Shannon divergence** `JS(p, q)`: the average KL divergence from `p` and `q` to their
  midpoint, or equally the entropy of the midpoint minus the average entropy. Its square root
  is a metric (proved in `Wanderings.JensenShannon`).
* **Total variation** `TV(p, q) = ½ ∑ |p(a) - q(a)|`, a metric.

Two papers use these. Rios-Sialer (*Wanderings*, Section 6) asks which of KL, total variation
and Jensen-Shannon can measure the size of a gap. Bradley and Vigneaux (Proposition 3.10 and
Remark 3.11) write the magnitude of a language model with Tsallis and Shannon entropies.

Main declarations:

* `IsProbabilityVector`, `uniformVector`, `IsProbabilityVector.toPMF`: probability vectors are
  exactly Mathlib's probability mass functions `PMF` on a finite type.
* `shannonEntropy`, `shannonEntropy_nonneg`, `shannonEntropy_two_eq_binEntropy`,
  `shannonEntropy_le_log_card`.
* `tsallisEntropy`, `sub_one_mul_tsallisEntropy`.
* `klDiv`, `klDiv_eq_sum_klFun`, `klDiv_nonneg`, `klDiv_eq_zero_iff`,
  `klDiv_uniform`, `klDiv_not_triangle`.
* `jsDivergence`, `jsDivergence_nonneg`, `jsDivergence_eq_zero_iff`,
  `jsDivergence_eq_shannonEntropy`, `jsDivergence_eq_klDiv_midpoint`.
* `totalVariationDist` and its metric properties.
-/

noncomputable section

namespace LeanInterp

open Real Finset

variable {A : Type*} [Fintype A]

/-! ### Probability vectors -/

/-- A **probability vector**: nonnegative entries that add up to `1`. -/
def IsProbabilityVector (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Each entry of a probability vector is at most `1`. -/
theorem IsProbabilityVector.le_one {p : A → ℝ} (hp : IsProbabilityVector p) (a : A) :
    p a ≤ 1 := by
  rw [← hp.2]
  exact single_le_sum (fun b _ => hp.1 b) (mem_univ a)

/-- A vector with total mass `1` lives on a nonempty set: on the empty set every sum is `0`. -/
theorem nonempty_of_sum_eq_one {p : A → ℝ} (total : ∑ a, p a = 1) : Nonempty A := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at total

/-- A probability vector lives on a nonempty set. -/
theorem IsProbabilityVector.nonempty {p : A → ℝ} (hp : IsProbabilityVector p) : Nonempty A :=
  nonempty_of_sum_eq_one hp.2

/-- **A probability vector as a Mathlib `PMF`.** The shared `LeanInterp.DStoch` and
`LeanInterp.expectation` work with `PMF`; this moves a probability vector there. -/
def IsProbabilityVector.toPMF {p : A → ℝ} (hp : IsProbabilityVector p) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hp.1 a, hp.2, ENNReal.ofReal_one])

/-- The `PMF` of a probability vector gives back its entries. -/
theorem IsProbabilityVector.toPMF_toReal {p : A → ℝ} (hp : IsProbabilityVector p) (a : A) :
    (hp.toPMF a).toReal = p a := by
  rw [IsProbabilityVector.toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 a)]

/-- The entries of a Mathlib `PMF` on a finite type form a probability vector. -/
theorem isProbabilityVector_pmf (P : PMF A) : IsProbabilityVector fun a => (P a).toReal := by
  refine ⟨fun a => ENNReal.toReal_nonneg, ?_⟩
  have total : ∑ a, P a = 1 := by simpa only [tsum_fintype] using P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ => P.apply_ne_top a, total, ENNReal.toReal_one]

/-- **Probability vectors are exactly the `PMF`s** on a finite type, read in `ℝ`. -/
theorem isProbabilityVector_iff_exists_pmf (p : A → ℝ) :
    IsProbabilityVector p ↔ ∃ P : PMF A, ∀ a, (P a).toReal = p a := by
  refine ⟨fun hp => ⟨hp.toPMF, hp.toPMF_toReal⟩, ?_⟩
  rintro ⟨P, hP⟩
  have entries : (fun a => (P a).toReal) = p := funext hP
  exact entries ▸ isProbabilityVector_pmf P

/-- **The uniform distribution** `u(a) = 1 / n` on a set of `n` outcomes. -/
def uniformVector (A : Type*) [Fintype A] : A → ℝ := fun _ => 1 / (Fintype.card A : ℝ)

/-- The uniform distribution on a nonempty finite set is a probability vector. -/
theorem uniformVector_isProbabilityVector [Nonempty A] :
    IsProbabilityVector (uniformVector A) := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun _ => by unfold uniformVector; positivity, ?_⟩
  change ∑ _a : A, 1 / (Fintype.card A : ℝ) = 1
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn]

/-- Each uniform weight is positive. -/
theorem uniformVector_pos [Nonempty A] (a : A) : 0 < uniformVector A a := by
  have : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  unfold uniformVector
  positivity

/-! ### Shannon and Tsallis entropy -/

/-- **The Shannon entropy** `H(q) = -∑_s q(s) ln q(s)` in nats, with the usual convention
`0 ln 0 = 0`. It uses Mathlib's `Real.negMulLog x = -x ln x`. -/
def shannonEntropy (q : A → ℝ) : ℝ := ∑ s, negMulLog (q s)

/-- The Shannon entropy of a probability vector is nonnegative: each term `-q ln q` is
nonnegative on `[0, 1]`. -/
theorem shannonEntropy_nonneg {q : A → ℝ} (hq : IsProbabilityVector q) :
    0 ≤ shannonEntropy q :=
  sum_nonneg fun s _ => negMulLog_nonneg (hq.1 s) (hq.le_one s)

/-- **On two outcomes, Shannon entropy is Mathlib's binary entropy**:
`H(p, 1 - p) = Real.binEntropy p`. -/
theorem shannonEntropy_two_eq_binEntropy (p : ℝ) :
    shannonEntropy ![p, 1 - p] = binEntropy p := by
  rw [shannonEntropy, Fin.sum_univ_two, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rfl

/-- **The `t`-logarithmic (Tsallis) entropy** `H_t(q) = (1 - ∑_s q(s)^t) / (t - 1)` of a
vector `q` on a finite set. At `t = 1` the formula divides by zero, and Lean's convention
`a / 0 = 0` makes it `0`. -/
def tsallisEntropy (t : ℝ) (q : A → ℝ) : ℝ :=
  (1 - ∑ s, q s ^ t) / (t - 1)

/-- For `t ≠ 1`, `(t - 1) H_t(q) = 1 - ∑ q(s)^t`. -/
theorem sub_one_mul_tsallisEntropy {t : ℝ} (ht : t ≠ 1) (q : A → ℝ) :
    (t - 1) * tsallisEntropy t q = 1 - ∑ s, q s ^ t := by
  unfold tsallisEntropy
  field_simp [sub_ne_zero.2 ht]

/-! ### KL divergence -/

/-- **KL divergence** between two finite distributions `p` and `q`:
`D(p ‖ q) = ∑_a p(a) ln (p(a) / q(a))`. Terms with `p(a) = 0` vanish because `Real.log 0 = 0`
in Mathlib. The formula is meant for `q` with full support. Where `q(a) = 0 < p(a)` the true
value is `∞`, but this formula gives a finite number. Mathlib's `InformationTheory.klDiv` on
measures handles that case. The theorems below assume `q > 0`. -/
def klDiv (p q : A → ℝ) : ℝ := ∑ a, p a * Real.log (p a / q a)

/-- A distribution has KL divergence zero from itself. -/
@[simp] theorem klDiv_self (p : A → ℝ) : klDiv p p = 0 := by
  refine sum_eq_zero fun a _ => ?_
  rcases eq_or_ne (p a) 0 with h | h
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

/-- One term of KL divergence through Mathlib's `klFun x = x ln x + 1 - x`:
`q klFun(p / q) = p ln (p / q) + q - p` when `q ≠ 0`. -/
theorem mul_klFun_div {x y : ℝ} (hy : y ≠ 0) :
    y * InformationTheory.klFun (x / y) = x * Real.log (x / y) + y - x := by
  rw [InformationTheory.klFun_apply]
  field_simp

/-- **KL divergence as an `f`-divergence.** When `q > 0` and `p` and `q` have the same total
mass, `D(p ‖ q) = ∑_a q(a) klFun(p(a) / q(a))`, with Mathlib's `klFun x = x ln x + 1 - x`.
This is the finite form of Mathlib's `InformationTheory.klDiv_eq_integral_klFun`. -/
theorem klDiv_eq_sum_klFun {p q : A → ℝ} (hq : ∀ a, 0 < q a) (mass : ∑ a, p a = ∑ a, q a) :
    klDiv p q = ∑ a, q a * InformationTheory.klFun (p a / q a) := by
  simp only [fun a => mul_klFun_div (x := p a) (hq a).ne', sum_sub_distrib, sum_add_distrib,
    mass, add_sub_cancel_right]
  rfl

/-- **Gibbs' inequality.** KL divergence is nonnegative when `p ≥ 0`, `q > 0`, and both have
the same total mass. Each term `q klFun(p / q)` is nonnegative by Mathlib's `klFun_nonneg`. -/
theorem klDiv_nonneg {p q : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (mass : ∑ a, p a = ∑ a, q a) : 0 ≤ klDiv p q := by
  rw [klDiv_eq_sum_klFun hq mass]
  exact sum_nonneg fun a _ =>
    mul_nonneg (hq a).le (InformationTheory.klFun_nonneg (div_nonneg (hp a) (hq a).le))

/-- **KL divergence vanishes only between equal distributions** (same hypotheses as Gibbs'
inequality). Each term `q klFun(p / q)` must vanish, so `p / q = 1` by Mathlib's
`klFun_eq_zero_iff`. -/
theorem klDiv_eq_zero_iff {p q : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (mass : ∑ a, p a = ∑ a, q a) : klDiv p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ klDiv_self p⟩
  have ratio_nonneg : ∀ a, 0 ≤ p a / q a := fun a => div_nonneg (hp a) (hq a).le
  have terms := (sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (hq a).le (InformationTheory.klFun_nonneg (ratio_nonneg a))).1
    ((klDiv_eq_sum_klFun hq mass).symm.trans h)
  funext a
  have term := terms a (mem_univ a)
  have klFun_zero := (mul_eq_zero.1 term).resolve_left (hq a).ne'
  have ratio := (InformationTheory.klFun_eq_zero_iff (ratio_nonneg a)).1 klFun_zero
  exact (div_eq_one_iff_eq (hq a).ne').1 ratio

/-- `x ln (x / y) = x ln x - x ln y` for `x ≥ 0` and `y > 0`. Both sides vanish at `x = 0`. -/
theorem mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [Real.log_div hx.ne' hy.ne', mul_sub]

/-- **KL divergence to the uniform distribution is the entropy deficit**:
`D(q ‖ u) = ln n - H(q)` for a probability vector `q` on `n` outcomes. -/
theorem klDiv_uniform {q : A → ℝ} (hq : IsProbabilityVector q) :
    klDiv q (uniformVector A) = Real.log (Fintype.card A) - shannonEntropy q := by
  have := hq.nonempty
  have term : ∀ a, q a * Real.log (q a / uniformVector A a) =
      q a * Real.log (Fintype.card A) - negMulLog (q a) := fun a => by
    rw [mul_log_div (hq.1 a) (uniformVector_pos a), uniformVector, one_div, Real.log_inv,
      negMulLog]
    ring
  rw [klDiv, sum_congr rfl fun a _ => term a, sum_sub_distrib, ← sum_mul, hq.2, one_mul,
    shannonEntropy]

/-- **Entropy is at most `ln n`.** This is Gibbs' inequality against the uniform distribution.
It is the `t → 1` case of the Tsallis bound `TextMagnitude.tsallisEntropy_le_uniform`. -/
theorem shannonEntropy_le_log_card {q : A → ℝ} (hq : IsProbabilityVector q) :
    shannonEntropy q ≤ Real.log (Fintype.card A) := by
  have := hq.nonempty
  have gibbs := klDiv_nonneg hq.1 uniformVector_pos
    (hq.2.trans uniformVector_isProbabilityVector.2.symm)
  rw [klDiv_uniform hq] at gibbs
  linarith

/-- **KL divergence has no triangle inequality.** Take three distributions on two outcomes:
`p = (1, 0)`, `q = (1/2, 1/2)`, `r = (1/4, 3/4)`. Then `D(p ‖ r) = ln 4` is larger than
`D(p ‖ q) + D(q ‖ r)`. -/
theorem klDiv_not_triangle :
    ∃ p q r : Fin 2 → ℝ, IsProbabilityVector p ∧ IsProbabilityVector q ∧
      IsProbabilityVector r ∧ klDiv p q + klDiv q r < klDiv p r := by
  refine ⟨![1, 0], ![1/2, 1/2], ![1/4, 3/4],
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩, ?_⟩
  simp only [klDiv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, add_zero, one_mul]
  have h₂ : Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
  have h₄ : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h₂₄ : Real.log ((1 / 2) / (1 / 4)) = Real.log 2 := by norm_num
  have h₂₃ : Real.log ((1 / 2) / (3 / 4)) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [h₂, h₄, h₂₄]
  linarith

/-! ### Jensen-Shannon divergence -/

/-- **The Jensen-Shannon divergence** of two vectors on a finite set `ι`:
`JS(p, q) = ∑_k [φ(p k) / 2 + φ(q k) / 2 - φ((p k + q k) / 2)]`, with `φ(s) = s ln s`.
For probability vectors this is `H(m) - (H(p) + H(q)) / 2`, where `m = (p + q) / 2`
(`jsDivergence_eq_shannonEntropy`). The definition accepts any real vectors, but it means
something only for nonnegative ones, and the theorems assume that. -/
def jsDivergence {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ k, (p k * log (p k) / 2 + q k * log (q k) / 2 - (p k + q k) / 2 * log ((p k + q k) / 2))

variable {ι : Type*} [Fintype ι]

/-- The divergence of a vector from itself is zero. -/
@[simp] theorem jsDivergence_self (p : ι → ℝ) : jsDivergence p p = 0 := by
  unfold jsDivergence
  refine sum_eq_zero fun k _ => ?_
  have halves : (p k + p k) / 2 = p k := by ring
  rw [halves]
  ring

/-- The divergence is symmetric. -/
theorem jsDivergence_comm (p q : ι → ℝ) : jsDivergence p q = jsDivergence q p := by
  unfold jsDivergence
  refine sum_congr rfl fun k _ => ?_
  rw [add_comm (q k) (p k)]
  ring

/-- The midpoint of `x` and `y`, written with the weights `1/2` that Mathlib's convexity
lemmas use. -/
private theorem half_smul_add_half_smul (x y : ℝ) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (x + y) / 2 := by
  simp only [smul_eq_mul]; ring

/-- One summand of the divergence, at a coordinate where the entries are `x` and `y`. It is
the gap in Jensen's inequality for the convex function `s ↦ s ln s`. -/
private theorem midpoint_term_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x * log x / 2 + y * log y / 2 - (x + y) / 2 * log ((x + y) / 2) := by
  -- Jensen's inequality with weights `1/2` and `1/2`, which are nonnegative and sum to `1`.
  have jensen := convexOn_mul_log.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [half_smul_add_half_smul] at jensen
  simp only [smul_eq_mul] at jensen
  linarith

/-- **The divergence is nonnegative** on nonnegative vectors, by Jensen's inequality for the
convex function `s ↦ s ln s`. -/
theorem jsDivergence_nonneg {p q : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    0 ≤ jsDivergence p q :=
  sum_nonneg fun k _ => midpoint_term_nonneg (hp k) (hq k)

/-- **The divergence vanishes only on equal vectors** (for nonnegative vectors). This follows
from the strict convexity of `s ↦ s ln s`. -/
theorem jsDivergence_eq_zero_iff {p q : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    jsDivergence p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    have each := (sum_eq_zero_iff_of_nonneg
      fun k _ => midpoint_term_nonneg (hp k) (hq k)).1 hzero
    funext k
    by_contra hne
    -- Strict Jensen with weights `1/2` and `1/2`, which are positive and sum to `1`.
    have strict := strictConvexOn_mul_log.2 (Set.mem_Ici.2 (hp k)) (Set.mem_Ici.2 (hq k)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [half_smul_add_half_smul] at strict
    simp only [smul_eq_mul] at strict
    have := each k (mem_univ k)
    linarith
  · rintro rfl
    exact jsDivergence_self p

/-- **Jensen-Shannon is an entropy gap**: `JS(p, q) = H(m) - (H(p) + H(q)) / 2`, where
`m = (p + q) / 2` is the midpoint. The mixture is more uncertain than the average of its
parts, and JS measures by how much. -/
theorem jsDivergence_eq_shannonEntropy (p q : ι → ℝ) :
    jsDivergence p q =
      shannonEntropy (fun k => (p k + q k) / 2) - (shannonEntropy p + shannonEntropy q) / 2 := by
  have term : ∀ k, p k * log (p k) / 2 + q k * log (q k) / 2 -
      (p k + q k) / 2 * log ((p k + q k) / 2) =
        negMulLog ((p k + q k) / 2) - (negMulLog (p k) + negMulLog (q k)) / 2 := fun k => by
    simp only [negMulLog]
    ring
  rw [jsDivergence, sum_congr rfl fun k _ => term k, sum_sub_distrib, ← sum_div,
    sum_add_distrib, shannonEntropy, shannonEntropy, shannonEntropy]

/-- **Jensen-Shannon is the average KL divergence to the midpoint**:
`JS(p, q) = (D(p ‖ m) + D(q ‖ m)) / 2`, for nonnegative vectors. Where the midpoint vanishes,
both `p` and `q` vanish, and every term is `0`. -/
theorem jsDivergence_eq_klDiv_midpoint {p q : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hq : ∀ k, 0 ≤ q k) :
    jsDivergence p q =
      (klDiv p (fun k => (p k + q k) / 2) + klDiv q (fun k => (p k + q k) / 2)) / 2 := by
  have term : ∀ k, p k * log (p k) / 2 + q k * log (q k) / 2 -
      (p k + q k) / 2 * log ((p k + q k) / 2) =
        (p k * log (p k / ((p k + q k) / 2)) + q k * log (q k / ((p k + q k) / 2))) / 2 :=
    fun k => by
    rcases (add_nonneg (hp k) (hq k)).eq_or_lt with hsum | hsum
    · have hpk : p k = 0 := by linarith [hp k, hq k]
      have hqk : q k = 0 := by linarith [hp k, hq k]
      simp [hpk, hqk]
    · have hm : 0 < (p k + q k) / 2 := by positivity
      rw [mul_log_div (hp k) hm, mul_log_div (hq k) hm]
      ring
  rw [jsDivergence, sum_congr rfl fun k _ => term k, ← sum_div, sum_add_distrib, klDiv, klDiv]

/-! ### Total variation -/

/-- **Total variation distance** `TV(p, q) = ½ ∑_a |p(a) - q(a)|`. For probability vectors it
is the largest difference `|p(E) - q(E)|` over events `E`. -/
def totalVariationDist (p q : A → ℝ) : ℝ := (1 / 2) * ∑ a, |p a - q a|

/-- Total variation is nonnegative. -/
theorem totalVariationDist_nonneg (p q : A → ℝ) : 0 ≤ totalVariationDist p q :=
  mul_nonneg (by norm_num) (sum_nonneg fun a _ => abs_nonneg _)

/-- A distribution is at total variation `0` from itself. -/
@[simp] theorem totalVariationDist_self (p : A → ℝ) : totalVariationDist p p = 0 := by
  simp [totalVariationDist]

/-- Total variation is symmetric. -/
theorem totalVariationDist_comm (p q : A → ℝ) :
    totalVariationDist p q = totalVariationDist q p := by
  simp only [totalVariationDist, abs_sub_comm]

/-- **Total variation obeys the triangle inequality.** Unlike KL, it can serve as a distance. -/
theorem totalVariationDist_triangle (p q r : A → ℝ) :
    totalVariationDist p r ≤ totalVariationDist p q + totalVariationDist q r := by
  rw [totalVariationDist, totalVariationDist, totalVariationDist, ← mul_add,
    ← sum_add_distrib]
  gcongr with a
  exact abs_sub_le (p a) (q a) (r a)

/-- Total variation vanishes only between equal distributions. -/
theorem totalVariationDist_eq_zero_iff (p q : A → ℝ) : totalVariationDist p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ totalVariationDist_self p⟩
  have sum_zero : ∑ a, |p a - q a| = 0 := by
    rw [totalVariationDist] at h
    linarith
  have each := (sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg (p a - q a)).1 sum_zero
  funext a
  exact sub_eq_zero.1 (abs_eq_zero.1 (each a (mem_univ a)))

/-! ### Sanity checks on non-degenerate distributions -/

/-- `(1/4, 3/4)` and `(1/2, 1/2)` are different probability vectors with positive entries, so
Gibbs' inequality is strict for them, and their Jensen-Shannon divergence is positive. -/
example :
    0 < klDiv ![1/4, 3/4] (uniformVector (Fin 2)) ∧ 0 < jsDivergence ![1/4, 3/4] ![1/2, 1/2] := by
  have hp : IsProbabilityVector (![1/4, 3/4] : Fin 2 → ℝ) :=
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hne : (![1/4, 3/4] : Fin 2 → ℝ) ≠ uniformVector (Fin 2) := fun h => by
    have := congrFun h 0
    norm_num [uniformVector] at this
  have hne' : (![1/4, 3/4] : Fin 2 → ℝ) ≠ ![1/2, 1/2] := fun h => by
    have := congrFun h 0
    norm_num at this
  have mass := hp.2.trans (uniformVector_isProbabilityVector (A := Fin 2)).2.symm
  have hu : ∀ a, 0 < uniformVector (Fin 2) a := uniformVector_pos
  refine ⟨(klDiv_nonneg hp.1 hu mass).lt_of_ne fun h => hne
      ((klDiv_eq_zero_iff hp.1 hu mass).1 h.symm), ?_⟩
  have hq : ∀ k, (0 : ℝ) ≤ (![1/2, 1/2] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  exact (jsDivergence_nonneg hp.1 hq).lt_of_ne fun h => hne'
    ((jsDivergence_eq_zero_iff hp.1 hq).1 h.symm)

end LeanInterp

end
