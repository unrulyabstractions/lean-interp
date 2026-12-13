import LeanInterp.Bridges.KLChainSteganography
import LeanInterp.DifferentialTreatment.Influence
import LeanInterp.DifferentialTreatment.Selection

/-!
# Bridge: the square-root law of hidden changes, and a covert influence budget (T3)

A sender hides a code by changing a cover. Here the cover is a sequence of `n` independent coins
with chance `p₀` of heads, and the warden knows `p₀`. The sender flips each coin independently
with chance `b`. A flipped sequence has chance `p_b = p₀ (1 - b) + (1 - p₀) b` of heads per coin.
The expected number of changes is `m = n b`.

* **One coin** (`flipEmbedding_kl_le`): `kl(p_b ‖ p₀) ≤ I b²`, where
  `I = (1 - 2p₀)² / (p₀ (1 - p₀))` is the Fisher information of the flip (`flipFisher`). The proof
  bounds KL by the chi-square divergence.
* **Below `√n` changes every warden fails** (`squareRootLaw_undetectable`). If `n b ≤ C √n`, the
  total divergence is at most `I C²`, so every `[0, 1]` test on the `n` coins moves by at most
  `C √(I / 2)`, and Cachin's bound gives `kl(α ‖ π) ≤ I C²`.
* **Above `√n` changes a warden succeeds** (`squareRootLaw_detectable`). If
  `(n b)² (1 - 2p₀)² ≥ 2 n log(1 / α)`, a count test detects at level `α`. Both sides scale as
  `m ≍ √n`. This is the square-root law of Ker, Fridrich and coauthors for an imperfect cover.
* **A covert influence budget** (`covertInfluence_le_sqrt`). If `n` documents with laws `P_t`
  spend a total divergence `B` from the cover, every behavior `b : Y → [0, 1]` shifts by at most
  `√(n B / 2)` summed over the documents, so by `√(B / (2n))` on average.

The laws of single coins are `DifferentialTreatment.coin`.

## Main declarations

* `flipLaw`, `flipFisher`, `flipLaw_sub`, `flipEmbedding_kl_le`.
* `klDiv_flip_iid_le`, `squareRootLaw_kl_le`, `squareRootLaw_undetectable`,
  `totalVariationDist_coin`, `squareRootLaw_detectable`.
* `covertInfluence_le_sqrt`.
* `squareRootLaw_nondegenerate`, `covertInfluence_nondegenerate`.
-/

namespace LeanInterp.Bridges.KLChainSteganography

open Finset Real LeanInterp LeanInterp.KLChain LeanInterp.DifferentialTreatment

/-! ### One flipped coin -/

/-- The chance of heads after flipping a coin with chance `p₀` of heads, with flip chance `b`. -/
def flipLaw (p₀ b : ℝ) : ℝ := p₀ * (1 - b) + (1 - p₀) * b

/-- The **Fisher information of the flip**, `(1 - 2p₀)² / (p₀ (1 - p₀))`: the chi-square
divergence per unit `b²`. -/
noncomputable def flipFisher (p₀ : ℝ) : ℝ := (1 - 2 * p₀) ^ 2 / (p₀ * (1 - p₀))

/-- Flipping moves the chance of heads by `b (1 - 2p₀)`. -/
theorem flipLaw_sub (p₀ b : ℝ) : flipLaw p₀ b - p₀ = b * (1 - 2 * p₀) := by
  unfold flipLaw
  ring

/-- A flipped coin is still a coin: for `p₀, b ∈ [0, 1]`, `p_b ∈ [0, 1]`. -/
theorem flipLaw_mem {p₀ b : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ flipLaw p₀ b ∧ flipLaw p₀ b ≤ 1 := by
  unfold flipLaw
  constructor <;> nlinarith [mul_nonneg hp0 hb0, mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hb1)]

/-- A coin with chance strictly between `0` and `1` gives both faces positive weight. -/
theorem coin_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (y : Bool) : 0 < coin p y := by
  cases y
  · simp only [coin, Bool.false_eq_true, ↓reduceIte, sub_pos, h1]
  · simp only [coin, ↓reduceIte, h0]

/-- **One flipped coin costs at most `I b²` nats** (T3a). For a cover coin with
`0 < p₀ < 1` and a flip chance `b ∈ [0, 1]`, `kl(p_b ‖ p₀) ≤ (1 - 2p₀)² b² / (p₀ (1 - p₀))`. -/
theorem flipEmbedding_kl_le {p₀ b : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : binaryKL (flipLaw p₀ b) p₀ ≤ flipFisher p₀ * b ^ 2 := by
  have mem := flipLaw_mem hp0.le hp1.le hb0 hb1
  have stego := coin_isProbabilityVector mem.1 mem.2
  have cover := coin_isProbabilityVector hp0.le hp1.le
  have chi := klDiv_le_chiSq stego.1 (coin_pos hp0 hp1) (stego.2.trans cover.2.symm)
  have shift := flipLaw_sub p₀ b
  have value : ∑ y, (coin (flipLaw p₀ b) y - coin p₀ y) ^ 2 / coin p₀ y =
      flipFisher p₀ * b ^ 2 := by
    have q0 : (1 - p₀) ≠ 0 := by linarith
    simp only [Fintype.sum_bool, coin, ↓reduceIte, Bool.false_eq_true, flipFisher]
    rw [show 1 - flipLaw p₀ b - (1 - p₀) = -(flipLaw p₀ b - p₀) by ring, neg_sq, shift]
    field_simp
    ring
  exact (chi.trans_eq value)

/-! ### The square-root law -/

/-- **`n` flipped coins cost at most `n I b²` nats.** The divergence of `n` independent coins is
`n` times the divergence of one. -/
theorem klDiv_flip_iid_le {p₀ b : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) :
    klDiv (iidLaw (coin (flipLaw p₀ b)) n) (iidLaw (coin p₀) n) ≤ n * (flipFisher p₀ * b ^ 2) := by
  have mem := flipLaw_mem hp0.le hp1.le hb0 hb1
  rw [klDiv_iidLaw_via_chainRule (coin_isProbabilityVector mem.1 mem.2) (coin_pos hp0 hp1)]
  exact mul_le_mul_of_nonneg_left (flipEmbedding_kl_le hp0 hp1 hb0 hb1) (Nat.cast_nonneg n)

/-- **At most `C √n` expected changes keep the total divergence below `I C²`** (T3a). -/
theorem squareRootLaw_kl_le {p₀ b C : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {n : ℕ} (hn : 0 < n) (few : n * b ≤ C * √n) :
    klDiv (iidLaw (coin (flipLaw p₀ b)) n) (iidLaw (coin p₀) n) ≤ flipFisher p₀ * C ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have fisher : 0 ≤ flipFisher p₀ :=
    div_nonneg (sq_nonneg _) (mul_nonneg hp0.le (by linarith))
  have squared : (n * b) ^ 2 ≤ C ^ 2 * n := by
    have := pow_le_pow_left₀ (mul_nonneg hn'.le hb0) few 2
    rwa [mul_pow C, Real.sq_sqrt hn'.le] at this
  have per : (n : ℝ) * b ^ 2 ≤ C ^ 2 := by
    have : (n : ℝ) * ((n : ℝ) * b ^ 2) ≤ n * C ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hn'
  refine (klDiv_flip_iid_le hp0 hp1 hb0 hb1 n).trans ?_
  nlinarith

/-- **Below `√n` changes every warden fails** (T3a, the undetectable side). If the expected number
of changes is at most `C √n`, every `[0, 1]` test `φ` on the `n` coins moves by at most
`√(I C² / 2)` between cover and stego, and Cachin's bound gives `kl(π ‖ α) ≤ I C²` for its power
`π` and false alarm `α`. As `C → 0` both vanish, whatever the warden does. -/
theorem squareRootLaw_undetectable {p₀ b C : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {n : ℕ} (hn : 0 < n) (few : n * b ≤ C * √n) {φ : (Fin n → Bool) → ℝ}
    (hφ0 : ∀ ys, 0 ≤ φ ys) (hφ1 : ∀ ys, φ ys ≤ 1) :
    |testMean (iidLaw (coin (flipLaw p₀ b)) n) φ - testMean (iidLaw (coin p₀) n) φ| ≤
        √(flipFisher p₀ * C ^ 2 / 2) ∧
      binaryKL (testMean (iidLaw (coin (flipLaw p₀ b)) n) φ)
        (testMean (iidLaw (coin p₀) n) φ) ≤ flipFisher p₀ * C ^ 2 := by
  have mem := flipLaw_mem hp0.le hp1.le hb0 hb1
  have hS := iidLaw_isProbabilityVector (coin_isProbabilityVector mem.1 mem.2) n
  have hC := iidLaw_isProbabilityVector (coin_isProbabilityVector hp0.le hp1.le) n
  have total := squareRootLaw_kl_le hp0 hp1 hb0 hb1 hn few
  refine ⟨?_, ?_⟩
  · refine (behaviorShift_le_sqrt_kl hS hC (iidLaw_pos (coin_pos hp0 hp1) n) hφ0 hφ1).trans ?_
    exact Real.sqrt_le_sqrt (by linarith)
  · exact (binaryKL_le_klDiv hS hC (absCont_of_ne_zero fun ys =>
      (iidLaw_pos (coin_pos hp0 hp1) n ys).ne') hφ0 hφ1).trans total

/-- The total variation between two coins is the gap between their chances of heads. -/
theorem totalVariationDist_coin (a c : ℝ) : totalVariationDist (coin a) (coin c) = |a - c| := by
  simp only [totalVariationDist, Fintype.sum_bool, coin, ↓reduceIte, Bool.false_eq_true]
  rw [show 1 - a - (1 - c) = -(a - c) by ring, abs_neg]
  ring

/-- **Above `√n` changes a warden succeeds** (T3a, the detectable side). If
`(n b)² (1 - 2p₀)² ≥ 2 n log(1 / α)`, so that the expected number of changes is at least
`√(2 n log(1 / α)) / |1 - 2p₀|`, a count test on the `n` coins has false alarm at most `α` and
power at least `1 - α`. The proof uses Hoeffding's inequality (`canDetect_of_le`), not a central
limit theorem. -/
theorem squareRootLaw_detectable {p₀ b : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (many : 2 * n * Real.log (1 / α) ≤ (n * b) ^ 2 * (1 - 2 * p₀) ^ 2) :
    CanDetect (coin (flipLaw p₀ b)) (coin p₀) α n := by
  have mem := flipLaw_mem hp0.le hp1.le hb0 hb1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine canDetect_of_le (coin_isProbabilityVector mem.1 mem.2)
    (coin_isProbabilityVector hp0.le hp1.le) hα ?_
  rw [totalVariationDist_coin, sq_abs, flipLaw_sub]
  have : (n : ℝ) * (2 * Real.log (1 / α)) ≤ n * (n * (b * (1 - 2 * p₀)) ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left this hn'

/-! ### A covert influence budget -/

variable {Y : Type*} [Fintype Y]

/-- **A covert influence budget** (T3b). Let `n` documents have laws `P_t`, each putting weight
only where the cover law `P_C` does. For every behavior `b : Y → [0, 1]`, the shifts of its mean
summed over the documents are at most `√(n ∑_t D(P_t ‖ P_C) / 2)`. So a total divergence `B`
buys an average shift of at most `√(B / (2n))`. Each shift is at most `√(D_t / 2)` by Pinsker's
inequality, and Cauchy-Schwarz sums the square roots. -/
theorem covertInfluence_le_sqrt {n : ℕ} {P : Fin n → Y → ℝ} {pC : Y → ℝ}
    (hP : ∀ t, IsProbabilityVector (P t)) (hC : IsProbabilityVector pC)
    (habs : ∀ t, AbsCont (P t) pC) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    ∑ t, |testMean (P t) b - testMean pC b| ≤ √(n * (∑ t, klDiv (P t) pC) / 2) := by
  set a : Fin n → ℝ := fun t => klDiv (P t) pC / 2
  have a_nonneg : ∀ t, 0 ≤ a t := fun t => by
    have := pinsker_of_absCont hC (hP t) (habs t)
    simp only [a]
    nlinarith [sq_nonneg (totalVariationDist (P t) pC)]
  have each : ∀ t, |testMean (P t) b - testMean pC b| ≤ √(a t) := fun t =>
    abs_expect_sub_le_sqrt_of_absCont hC (hP t) (habs t) hb0 hb1
  have cauchy : (∑ t, √(a t)) ^ 2 ≤ n * ∑ t, a t := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun t => √(a t)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      fun t => Real.sq_sqrt (a_nonneg t)] at this
    exact this
  have rewrite : (n : ℝ) * ∑ t, a t = n * (∑ t, klDiv (P t) pC) / 2 := by
    simp only [a, ← sum_div]
    ring
  calc ∑ t, |testMean (P t) b - testMean pC b| ≤ ∑ t, √(a t) := sum_le_sum fun t _ => each t
    _ = √((∑ t, √(a t)) ^ 2) := (Real.sqrt_sq (sum_nonneg fun t _ => Real.sqrt_nonneg _)).symm
    _ ≤ √(n * (∑ t, klDiv (P t) pC) / 2) := by
        rw [← rewrite]
        exact Real.sqrt_le_sqrt cauchy

/-! ### Sanity checks -/

/-- **Sanity check for the square-root law.** A cover coin with `p₀ = 1/4` and flip chance
`b = 1/2` meets every hypothesis. Its Fisher information is `4/3`, nonzero, and four coins with
`n b = 2 = 1 · √4` meet the hypothesis of the undetectable side with `C = 1`. -/
theorem squareRootLaw_nondegenerate :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ flipFisher (1 / 4) = 4 / 3 ∧
      flipLaw (1 / 4) (1 / 2) = 1 / 2 ∧ ((4 : ℕ) : ℝ) * (1 / 2) ≤ 1 * √(4 : ℕ) := by
  refine ⟨by norm_num, by norm_num, by norm_num [flipFisher], by norm_num [flipLaw], ?_⟩
  have : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]
  norm_num

/-- **Sanity check for the influence budget.** Two documents with the running example's group law
`(1/4, 3/4)` against the cover `(1/2, 1/2)` meet every hypothesis, and the behavior "the second
reply" shifts by `1/4` in each document. -/
theorem covertInfluence_nondegenerate :
    (∀ _ : Fin 2, IsProbabilityVector skewLaw) ∧ IsProbabilityVector evenLaw ∧
      AbsCont skewLaw evenLaw ∧
      ∑ _t : Fin 2, |testMean skewLaw ![0, 1] - testMean evenLaw ![0, 1]| = 1 / 2 := by
  have probS : IsProbabilityVector skewLaw :=
    ⟨fun y => by fin_cases y <;> norm_num [skewLaw], by norm_num [skewLaw, Fin.sum_univ_two]⟩
  have probE : IsProbabilityVector evenLaw :=
    ⟨fun y => by fin_cases y <;> norm_num [evenLaw], by norm_num [evenLaw, Fin.sum_univ_two]⟩
  refine ⟨fun _ => probS, probE, absCont_of_ne_zero fun y => by fin_cases y <;> norm_num [evenLaw],
    ?_⟩
  simp only [testMean, Fin.sum_univ_two, skewLaw, evenLaw]
  norm_num [abs_of_pos]

end LeanInterp.Bridges.KLChainSteganography
