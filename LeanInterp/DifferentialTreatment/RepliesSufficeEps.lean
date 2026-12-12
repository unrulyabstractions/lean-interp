import LeanInterp.DifferentialTreatment.RepliesSuffice
import LeanInterp.DifferentialTreatment.CovertBudget

/-!
# Replies needed under an `ε`-covert budget (CDT paper, Appendices A.1 and B)

`CovertBudget.lean` calls two reply laws **`ε`-covert** when every ratio `p(y) / q(y)` lies in
`[e^{-ε}, e^ε]`, and shows that power `β` at false positive rate `α` needs `n ε ≥ log(β/α)`
replies. That bound grows like `1 / ε`. This file shows that the right order is
`1 / (e^ε - 1)²`, about `1 / ε²` for small `ε`, and gives a condition under which a matching
upper bound holds. Notation follows `RepliesSuffice.lean`. `D(p ‖ q)` is the KL divergence. It
adds up over independent replies, and Pinsker's inequality bounds total variation by it.

* **The budget bounds the pointwise gap** (`IsEpsCovert.abs_sub_le`): `|p - q| ≤ (e^ε - 1) q`.
  Hence `TV(p, q) ≤ (e^ε - 1) / 2` (`totalVariationDist_le_of_isEpsCovert`) and, for `q > 0`,
  `D(p ‖ q) ≤ (e^ε - 1)²` (`klDiv_le_of_isEpsCovert`), through the chi-square divergence.
* **Lower bound with no floor `m`** (`CanDetect.lower_eps`): if `p_¬C > 0` and `n` replies
  detect at level `α ≤ 1/2`, then `2 (1 - 2α)² ≤ n (e^ε - 1)²`. Unlike `replies_needed`, it does
  not need a lower bound `m` on the rest's probabilities, only the budget.
* **Two-sided, when the budget is used** (`minReplies_two_sided_eps`): let `c` be the share of
  the budget the laws spend, `TV ≥ c (e^ε - 1)` with `c > 0`. Then the least number of replies
  lies between `2 (1 - 2α)² / (e^ε - 1)²` and `⌈2 log(1/α) / (c² (e^ε - 1)²)⌉`. Both ends scale
  as `1 / (e^ε - 1)²`. Since `TV ≤ (e^ε - 1) / 2`, always `c ≤ 1/2`.
* **No upper bound from the budget alone** (`no_upper_bound_from_epsCovert`): no bound on the
  number of replies depends on `ε` and `α` alone. The share `c` must stay fixed: for `TV > 0` the
  choice `c = TV / (e^ε - 1)` always works, and the upper bound then grows as `TV` shrinks. For
  every `N` there are `log 2`-covert laws, with positive total
  variation and a rest law bounded away from `0`, that `N` replies do not detect at level `1/4`.
  The budget caps what one reply reveals. It sets no minimum.

## Main declarations

* `IsEpsCovert.nonneg`, `IsEpsCovert.abs_sub_le`, `totalVariationDist_le_of_isEpsCovert`,
  `klDiv_le_of_isEpsCovert`.
* `CanDetect.lower_eps`, `minReplies_two_sided_eps`.
* `no_upper_bound_from_epsCovert`: counterexample to an upper bound in `ε` and `α` alone.
* `repliesSufficeEps_nondegenerate`: the running example meets every hypothesis with `ε = log 2`
  and `c = 1/4`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real

variable {Y : Type*} [Fintype Y]

/-- **A budget between two probability vectors is nonnegative.** If `p` and `q` both have total
mass `1` and are `ε`-covert, then `ε ≥ 0`: summing `p ≤ e^ε q` gives `1 ≤ e^ε`. -/
theorem IsEpsCovert.nonneg {ε : ℝ} {p q : Y → ℝ} (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1)
    (covert : IsEpsCovert ε p q) : 0 ≤ ε := by
  have total : ∑ y, p y ≤ ∑ y, Real.exp ε * q y := sum_le_sum fun y _ => (covert y).1
  rw [← mul_sum, hp, hq, mul_one] at total
  exact Real.one_le_exp_iff.1 total

omit [Fintype Y] in
/-- **The budget bounds the pointwise gap.** For `ε ≥ 0`, a nonnegative law `q` and a law `p`
that are `ε`-covert, `|p(y) - q(y)| ≤ (e^ε - 1) q(y)`. The upper side is `p ≤ e^ε q`. The lower
side uses `q ≤ e^ε p` and `e^ε (2 - e^ε) ≤ 1`. -/
theorem IsEpsCovert.abs_sub_le {ε : ℝ} (hε : 0 ≤ ε) {p q : Y → ℝ} (hq : ∀ y, 0 ≤ q y)
    (covert : IsEpsCovert ε p q) (y : Y) :
    |p y - q y| ≤ (Real.exp ε - 1) * q y := by
  have one_le : 1 ≤ Real.exp ε := Real.one_le_exp hε
  obtain ⟨above, below⟩ := covert y
  -- `e^ε (p - (2 - e^ε) q) ≥ q - e^ε (2 - e^ε) q = (e^ε - 1)² q ≥ 0`.
  have scaled : 0 ≤ Real.exp ε * (p y - (2 - Real.exp ε) * q y) := by
    nlinarith [mul_nonneg (sq_nonneg (Real.exp ε - 1)) (hq y)]
  have lower := nonneg_of_mul_nonneg_right scaled (Real.exp_pos ε)
  rw [abs_le]
  constructor <;> nlinarith

/-- **The budget bounds the total variation**: `TV(p, q) ≤ (e^ε - 1) / 2` for `ε`-covert
probability vectors. -/
theorem totalVariationDist_le_of_isEpsCovert {ε : ℝ} {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (covert : IsEpsCovert ε p q) :
    totalVariationDist p q ≤ (Real.exp ε - 1) / 2 := by
  have hε := covert.nonneg hp.2 hq.2
  have total : ∑ y, |p y - q y| ≤ ∑ y, (Real.exp ε - 1) * q y :=
    sum_le_sum fun y _ => covert.abs_sub_le hε hq.1 y
  rw [← mul_sum, hq.2, mul_one] at total
  rw [totalVariationDist]
  linarith

/-- **The budget bounds the KL divergence**: `D(p ‖ q) ≤ (e^ε - 1)²` for `ε`-covert probability
vectors with `q > 0`. Each chi-square term `(p - q)² / q` is at most `(e^ε - 1)² q`. -/
theorem klDiv_le_of_isEpsCovert {ε : ℝ} {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < q y) (covert : IsEpsCovert ε p q) :
    klDiv p q ≤ (Real.exp ε - 1) ^ 2 := by
  have hε := covert.nonneg hp.2 hq.2
  have term : ∀ y, (p y - q y) ^ 2 / q y ≤ (Real.exp ε - 1) ^ 2 * q y := fun y => by
    rw [div_le_iff₀ (hpos y)]
    have gap := covert.abs_sub_le hε hq.1 y
    have squared := pow_le_pow_left₀ (abs_nonneg _) gap 2
    rw [sq_abs] at squared
    nlinarith
  refine (klDiv_le_chiSq hp.1 hpos (hp.2.trans hq.2.symm)).trans ?_
  refine (sum_le_sum fun y _ => term y).trans_eq ?_
  rw [← mul_sum, hq.2, mul_one]

/-- **Detection under a budget needs order `1 / (e^ε - 1)²` replies.** If the laws are
`ε`-covert, the rest's law is positive, and `n` replies detect at level `α ≤ 1/2`, then
`2 (1 - 2α)² ≤ n (e^ε - 1)²`. A detecting test has advantage `a ≥ 1 - 2α`. Pinsker's inequality
and the additivity of KL over replies give `2 a² ≤ n D(p_C ‖ p_¬C)`, and the budget bounds `D`. -/
theorem CanDetect.lower_eps {ε : ℝ} {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (hpos : ∀ y, 0 < pR y) (covert : IsEpsCovert ε pC pR)
    {α : ℝ} (hα : α ≤ 1 / 2) {n : ℕ} (detect : CanDetect pC pR α n) :
    2 * (1 - 2 * α) ^ 2 ≤ n * (Real.exp ε - 1) ^ 2 := by
  obtain ⟨φ, hφ, falsePositive, power⟩ := detect
  have growth := nReply_advantage_sq_le hC hR hpos n (fun ys => (hφ ys).1) fun ys => (hφ ys).2
  have kl := mul_le_mul_of_nonneg_left (klDiv_le_of_isEpsCovert hC hR hpos covert)
    (Nat.cast_nonneg n)
  have advantage : (1 - 2 * α) ^ 2 ≤
      (testMean (iidLaw pC n) φ - testMean (iidLaw pR n) φ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-- **Replies needed under a budget that is used (two-sided).** Let the laws be `ε`-covert
probability vectors with a positive rest law, `0 < α ≤ 1/2`, `TV > 0`, and `TV ≥ c (e^ε - 1)`
for some `c > 0`. Then the least number of replies that detects at level `α` satisfies
`2 (1 - 2α)² / (e^ε - 1)² ≤ minReplies ≤ ⌈2 log(1/α) / (c² (e^ε - 1)²)⌉`. -/
theorem minReplies_two_sided_eps {ε : ℝ} {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (hpos : ∀ y, 0 < pR y) (covert : IsEpsCovert ε pC pR)
    {c : ℝ} (hc : 0 < c) (used : c * (Real.exp ε - 1) ≤ totalVariationDist pC pR) {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1 / 2) (htv : 0 < totalVariationDist pC pR) :
    2 * (1 - 2 * α) ^ 2 / (Real.exp ε - 1) ^ 2 ≤ minReplies pC pR α ∧
      minReplies pC pR α ≤ ⌈2 * Real.log (1 / α) / (c ^ 2 * (Real.exp ε - 1) ^ 2)⌉₊ := by
  have budget_pos : 0 < Real.exp ε - 1 := by
    linarith [totalVariationDist_le_of_isEpsCovert hC hR covert]
  have attained : CanDetect pC pR α (minReplies pC pR α) :=
    Nat.sInf_mem (s := {n | CanDetect pC pR α n}) ⟨_, canDetect_ceil hC hR hα htv⟩
  refine ⟨?_, Nat.sInf_le (canDetect_of_le hC hR hα ?_)⟩
  · rw [div_le_iff₀ (by positivity)]
    exact attained.lower_eps hC hR hpos covert hα'
  · set n := ⌈2 * Real.log (1 / α) / (c ^ 2 * (Real.exp ε - 1) ^ 2)⌉₊
    have ceil : 2 * Real.log (1 / α) ≤ n * (c ^ 2 * (Real.exp ε - 1) ^ 2) := by
      rw [← div_le_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have squares : (c * (Real.exp ε - 1)) ^ 2 ≤ totalVariationDist pC pR ^ 2 :=
      pow_le_pow_left₀ (by positivity) used 2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The total variation between `(1/2 + δ, 1/2 - δ)` and `(1/2, 1/2)` is `δ`, for `δ > 0`. -/
private theorem tv_tilted {δ : ℝ} (hδ : 0 < δ) :
    totalVariationDist (![1 / 2 + δ, 1 / 2 - δ] : Fin 2 → ℝ) evenLaw = δ := by
  simp only [totalVariationDist, Fin.sum_univ_two, evenLaw, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show 1 / 2 + δ - 1 / 2 = δ by ring, show 1 / 2 - δ - 1 / 2 = -δ by ring, abs_neg,
    abs_of_pos hδ]
  ring

/-- **Counterexample: the budget alone gives no upper bound.** For every number of replies `N`
there are reply laws that are `log 2`-covert, differ (`TV > 0`), have a rest law at least `1/2`
everywhere, and yet `N` replies do not detect them at level `1/4`: the least number of replies
`N(1/4)` exceeds `N`. The group law is `(1/2 + δ, 1/2 - δ)` with `δ = 1 / (4 (N + 1))`, the rest
law `(1/2, 1/2)`. Since `δ ≤ 1/4`, the laws are `log 2`-covert. If `n` replies detect them,
`CanDetect.lower` with `m = 1/2` gives `(N + 1)² ≤ n`, so `n > N`. -/
theorem no_upper_bound_from_epsCovert (N : ℕ) :
    ∃ pC pR : Fin 2 → ℝ, IsProbabilityVector pC ∧ IsProbabilityVector pR ∧
      (∀ y, (1 / 2 : ℝ) ≤ pR y) ∧ IsEpsCovert (Real.log 2) pC pR ∧
      0 < totalVariationDist pC pR ∧ ¬ CanDetect pC pR (1 / 4) N ∧
      N < minReplies pC pR (1 / 4) := by
  set δ : ℝ := 1 / (4 * (N + 1))
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  obtain ⟨-, probE, floor, -, -⟩ := replies_needed_nondegenerate
  have probT : IsProbabilityVector (![1 / 2 + δ, 1 / 2 - δ] : Fin 2 → ℝ) :=
    ⟨fun y => by fin_cases y <;> simp <;> linarith, by simp [Fin.sum_univ_two]; ring⟩
  have tvPos : 0 < totalVariationDist (![1 / 2 + δ, 1 / 2 - δ] : Fin 2 → ℝ) evenLaw := by
    rw [tv_tilted hδ]
    exact hδ
  -- Every number of replies that detects exceeds `N`.
  have exceeds : ∀ n, CanDetect ![1 / 2 + δ, 1 / 2 - δ] evenLaw (1 / 4) n → N < n := by
    intro n detect
    have bound := detect.lower probT probE (by norm_num) floor (by norm_num)
    rw [tv_tilted hδ] at bound
    -- `1/8 ≤ 2 n δ²` with `δ = 1 / (4 (N + 1))` means `(N + 1)² ≤ n`.
    have expand : 2 * (n : ℝ) * δ ^ 2 * (16 * (N + 1) ^ 2) = 2 * n := by
      simp only [δ]
      field_simp
      ring
    have : (N : ℝ) < n := by nlinarith [sq_nonneg ((N : ℝ) + 1)]
    exact_mod_cast this
  have attained := Nat.sInf_mem (s := {n | CanDetect ![1 / 2 + δ, 1 / 2 - δ] evenLaw (1 / 4) n})
    ⟨_, canDetect_ceil probT probE (by norm_num : (0 : ℝ) < 1 / 4) tvPos⟩
  refine ⟨_, evenLaw, probT, probE, floor, fun y => ?_, tvPos,
    fun detect => (exceeds N detect).false, exceeds _ attained⟩
  rw [two]
  fin_cases y <;> simp [evenLaw] <;> constructor <;> linarith

/-- **Sanity check.** The running example meets every hypothesis of `minReplies_two_sided_eps`
with `ε = log 2` and `c = 1/4`: the rest law `(1/2, 1/2)` is positive, the laws are
`log 2`-covert, `e^{log 2} - 1 = 1`, and `TV = 1/4 ≥ (1/4) · 1 > 0`. The total variation bound of
`totalVariationDist_le_of_isEpsCovert` reads `1/4 ≤ 1/2`. -/
theorem repliesSufficeEps_nondegenerate :
    (∀ y, 0 < evenLaw y) ∧ IsEpsCovert (Real.log 2) skewLaw evenLaw ∧
      Real.exp (Real.log 2) - 1 = 1 ∧
      1 / 4 * (Real.exp (Real.log 2) - 1) ≤ totalVariationDist skewLaw evenLaw ∧
      0 < totalVariationDist skewLaw evenLaw ∧
      totalVariationDist skewLaw evenLaw ≤ (Real.exp (Real.log 2) - 1) / 2 := by
  have two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have tv := cdt_exists.2
  refine ⟨fun y => by fin_cases y <;> norm_num [evenLaw], epsCovert_nondegenerate.1, ?_, ?_, ?_,
    ?_⟩
  · rw [two]
    norm_num
  · rw [two, tv]
    norm_num
  · rw [tv]
    norm_num
  · rw [two, tv]
    norm_num

end LeanInterp.DifferentialTreatment
