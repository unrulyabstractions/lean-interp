import LeanInterp.TextMagnitude.Entropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Bounds on the Tsallis entropy (Introduction)

The Introduction of the paper (lines 147-181 of `papers/2501.06662.txt`) uses four facts about
the `t`-logarithmic (Tsallis) entropy `H_t(q) = (1 - ∑ q(s)^t) / (t - 1)` of a probability
vector `q` on a finite set `S`. It cites them to Havrda and Charvát (1967). We prove them here.

* `H_t(q) ≥ 0` for `t > 0`.
* `H_t(q) = 0` when `q` puts all its mass on one point (a Dirac measure).
* For the uniform distribution on `n` points, `H_t = (n^(1-t) - 1) / (1 - t)`.
* `H_t(q)` is at most this uniform value, for every `t > 0` with `t ≠ 1`.

The proofs reduce to bounds on the power sum `∑ q(s)^t`. Each `q(s)` lies in `[0, 1]`, so
`q(s)^t ≤ q(s)` when `t ≥ 1` and `q(s)^t ≥ q(s)` when `t ≤ 1`. This gives the sign of `H_t`.
For the upper bound we use Jensen's inequality with equal weights `1/n` on the points `q(s)`.
The map `x ↦ x^t` is convex for `t ≥ 1` and concave for `0 ≤ t ≤ 1`. So the power sum is at
least `n^(1-t)` in the first case and at most `n^(1-t)` in the second.

Main declarations:

* `sum_rpow_le_one`, `one_le_sum_rpow`: the power sum against `1`.
* `tsallisEntropy_nonneg`: `H_t(q) ≥ 0` for `t > 0`.
* `tsallisEntropy_pointMass`: `H_t(δ) = 0`.
* `tsallisEntropy_uniform`: the entropy of the uniform distribution.
* `card_rpow_le_sum_rpow`, `sum_rpow_le_card_rpow`: Jensen's bounds on the power sum.
* `tsallisEntropy_le_uniform`: the uniform distribution has the largest entropy.

The hypotheses on `q` are `q ≥ 0` and `∑ q = 1`. These say that `q` is a probability vector,
as in the paper. No other hypothesis is added.

Out of scope: the Introduction also says that `H_t` is strictly concave. No result of the paper
uses it, so we do not formalize it.
-/

namespace TextMagnitude

open Finset

variable {S : Type*} [Fintype S] {q : S → ℝ}

/-- Each entry of a probability vector is at most `1` (the shared
`LeanInterp.IsProbabilityVector.le_one`). -/
theorem le_one_of_sum_eq_one (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (s : S) :
    q s ≤ 1 :=
  LeanInterp.IsProbabilityVector.le_one ⟨hq0, hq1⟩ s

/-! A vector of total mass `1` lives on a nonempty set: `nonempty_of_sum_eq_one` is an alias
of the shared `LeanInterp.nonempty_of_sum_eq_one`. -/
export LeanInterp (nonempty_of_sum_eq_one)

/-- **The power sum is at most `1` for `t ≥ 1`.** Each `q(s) ≤ 1`, so `q(s)^t ≤ q(s)`. -/
theorem sum_rpow_le_one {t : ℝ} (ht : 1 ≤ t) (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) :
    ∑ s, q s ^ t ≤ 1 := by
  rw [← hq1]
  exact sum_le_sum fun s _ =>
    Real.rpow_le_self_of_le_one (hq0 s) (le_one_of_sum_eq_one hq0 hq1 s) ht

/-- **The power sum is at least `1` for `0 < t ≤ 1`.** Each `q(s) ≤ 1`, so `q(s) ≤ q(s)^t`. -/
theorem one_le_sum_rpow {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : 1 ≤ ∑ s, q s ^ t := by
  have hle : ∀ s, q s ≤ q s ^ t := fun s => by
    rcases (hq0 s).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow ht0.ne']
    · exact Real.self_le_rpow_of_le_one h.le (le_one_of_sum_eq_one hq0 hq1 s) ht1
  rw [← hq1]
  exact sum_le_sum fun s _ => hle s

/-- **`H_t(q) ≥ 0` for `t > 0`** (Introduction: "Each `H_t` is positive"). For `t > 1` the
numerator and denominator are both nonnegative. For `t < 1` both are nonpositive. At `t = 1`
Lean's convention `a / 0 = 0` gives `0`. -/
theorem tsallisEntropy_nonneg {t : ℝ} (ht : 0 < t) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : 0 ≤ tsallisEntropy t q := by
  unfold tsallisEntropy
  rcases le_total 1 t with h1 | h1
  · exact div_nonneg (sub_nonneg.2 (sum_rpow_le_one h1 hq0 hq1)) (sub_nonneg.2 h1)
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (one_le_sum_rpow ht h1 hq0 hq1))
      (sub_nonpos.2 h1)

/-- **The power sum of a point mass is `1`** for `t ≠ 0`: only one term is nonzero, and it
is `1^t = 1`. -/
theorem sum_rpow_pointMass [DecidableEq S] {t : ℝ} (ht : t ≠ 0) (s₀ : S) :
    ∑ s, (if s = s₀ then (1 : ℝ) else 0) ^ t = 1 := by
  have hterm : ∀ s, (if s = s₀ then (1 : ℝ) else 0) ^ t = if s = s₀ then 1 else 0 :=
    fun s => by
    split_ifs
    · exact Real.one_rpow t
    · exact Real.zero_rpow ht
  simp only [hterm, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **A point mass has entropy `0`** (Introduction: `H_t` "vanishes when its argument
concentrates all the probability on a single token"). This holds for every `t ≠ 0`; at
`t = 1` it holds by Lean's convention `a / 0 = 0`. -/
theorem tsallisEntropy_pointMass [DecidableEq S] {t : ℝ} (ht : t ≠ 0) (s₀ : S) :
    tsallisEntropy t (fun s => if s = s₀ then (1 : ℝ) else 0) = 0 := by
  unfold tsallisEntropy
  rw [sum_rpow_pointMass ht s₀, sub_self, zero_div]

/-- `n · (1/n)^t = n^(1-t)` for `n > 0`. -/
theorem mul_one_div_rpow {n : ℝ} (hn : 0 < n) (t : ℝ) : n * (1 / n) ^ t = n ^ (1 - t) := by
  rw [one_div, Real.inv_rpow hn.le, Real.rpow_sub hn, Real.rpow_one, div_eq_mul_inv]

/-- **The power sum of the uniform distribution** on `n` points is `n · (1/n)^t = n^(1-t)`. -/
theorem sum_rpow_uniform [Nonempty S] (t : ℝ) :
    ∑ _s : S, (1 / (Fintype.card S : ℝ)) ^ t = (Fintype.card S : ℝ) ^ (1 - t) := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_one_div_rpow (Nat.cast_pos.2 Fintype.card_pos) t

/-- `(1 - a) / (t - 1) = (a - 1) / (1 - t)`: the two ways of writing a Tsallis entropy. -/
theorem one_sub_div_sub_one (a t : ℝ) : (1 - a) / (t - 1) = (a - 1) / (1 - t) := by
  rw [← neg_sub a 1, ← neg_sub 1 t, neg_div_neg_eq]

/-- **The entropy of the uniform distribution** on `n` points is `(n^(1-t) - 1) / (1 - t)`
(Introduction, line 166). The paper states it for `t ≠ 1`. At `t = 1` both sides divide by
zero, so both are `0` by Lean's convention, and no hypothesis on `t` is needed. -/
theorem tsallisEntropy_uniform [Nonempty S] (t : ℝ) :
    tsallisEntropy t (fun _ : S => 1 / (Fintype.card S : ℝ)) =
      ((Fintype.card S : ℝ) ^ (1 - t) - 1) / (1 - t) := by
  unfold tsallisEntropy
  rw [sum_rpow_uniform, one_sub_div_sub_one]

/-- The uniform weights `1/n` sum to `1`. -/
theorem sum_uniform_weights [Nonempty S] : ∑ _s : S, 1 / (Fintype.card S : ℝ) = 1 := by
  have hn : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn]

/-- The average of a probability vector over `n` points is `1/n`. -/
theorem sum_uniform_smul (hq1 : ∑ s, q s = 1) :
    ∑ s, (1 / (Fintype.card S : ℝ)) • q s = 1 / (Fintype.card S : ℝ) := by
  rw [← smul_sum, hq1, smul_eq_mul, mul_one]

/-- **Jensen's lower bound, `t ≥ 1`.** The map `x ↦ x^t` is convex on `[0, ∞)`. Averaging the
points `q(s)` with equal weights `1/n` gives `(1/n)^t ≤ (1/n) ∑ q(s)^t`. So the power sum is at
least `n^(1-t)`, its value for the uniform distribution. -/
theorem card_rpow_le_sum_rpow {t : ℝ} (ht : 1 ≤ t) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : (Fintype.card S : ℝ) ^ (1 - t) ≤ ∑ s, q s ^ t := by
  have := nonempty_of_sum_eq_one hq1
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have hjensen := (convexOn_rpow ht).map_sum_le (t := univ)
    (w := fun _ => 1 / (Fintype.card S : ℝ)) (p := q) (fun _ _ => by positivity)
    sum_uniform_weights (fun s _ => Set.mem_Ici.2 (hq0 s))
  rw [sum_uniform_smul hq1, ← smul_sum, smul_eq_mul] at hjensen
  rw [← mul_one_div_rpow hn]
  calc (Fintype.card S : ℝ) * (1 / (Fintype.card S : ℝ)) ^ t
      ≤ (Fintype.card S : ℝ) * (1 / (Fintype.card S : ℝ) * ∑ s, q s ^ t) :=
        mul_le_mul_of_nonneg_left hjensen hn.le
    _ = ∑ s, q s ^ t := by field_simp

/-- **Jensen's upper bound, `0 ≤ t ≤ 1`.** The map `x ↦ x^t` is concave on `[0, ∞)`. So the
power sum is at most `n^(1-t)`, its value for the uniform distribution. -/
theorem sum_rpow_le_card_rpow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : ∑ s, q s ^ t ≤ (Fintype.card S : ℝ) ^ (1 - t) := by
  have := nonempty_of_sum_eq_one hq1
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have hjensen := (Real.concaveOn_rpow ht0 ht1).le_map_sum (t := univ)
    (w := fun _ => 1 / (Fintype.card S : ℝ)) (p := q) (fun _ _ => by positivity)
    sum_uniform_weights (fun s _ => Set.mem_Ici.2 (hq0 s))
  rw [sum_uniform_smul hq1, ← smul_sum, smul_eq_mul] at hjensen
  rw [← mul_one_div_rpow hn]
  calc ∑ s, q s ^ t
      = (Fintype.card S : ℝ) * (1 / (Fintype.card S : ℝ) * ∑ s, q s ^ t) := by field_simp
    _ ≤ (Fintype.card S : ℝ) * (1 / (Fintype.card S : ℝ)) ^ t :=
        mul_le_mul_of_nonneg_left hjensen hn.le

/-- **The uniform distribution has the largest entropy** (Introduction: `H_t` "is maximal for
the uniform distribution"). For every `t > 0` with `t ≠ 1`,
`H_t(q) ≤ (n^(1-t) - 1) / (1 - t)`, where `n` is the size of `S`. For `t > 1` this is the
Jensen bound `card_rpow_le_sum_rpow` divided by `t - 1 > 0`. For `t < 1` it is
`sum_rpow_le_card_rpow` divided by `t - 1 < 0`, which flips the inequality. -/
theorem tsallisEntropy_le_uniform {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) :
    tsallisEntropy t q ≤ ((Fintype.card S : ℝ) ^ (1 - t) - 1) / (1 - t) := by
  unfold tsallisEntropy
  rw [← one_sub_div_sub_one]
  rcases ht1.lt_or_gt with hlt | hgt
  · have hneg : t - 1 ≤ 0 := sub_nonpos.2 hlt.le
    have := sum_rpow_le_card_rpow ht0.le hlt.le hq0 hq1
    exact div_le_div_of_nonpos_of_le hneg (by linarith)
  · have hpos : 0 < t - 1 := sub_pos.2 hgt
    rw [div_le_div_iff_of_pos_right hpos]
    have := card_rpow_le_sum_rpow hgt.le hq0 hq1
    linarith

/-! ### Sanity checks on a non-degenerate probability vector

The vector `(1/4, 3/4)` on `Bool` is neither a point mass nor uniform. It meets the
hypotheses of every theorem above. -/

/-- The probability vector `(1/4, 3/4)` on `Bool`. -/
noncomputable def quarterVector : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4

/-- The entries of `(1/4, 3/4)` are nonnegative. -/
theorem quarterVector_nonneg : ∀ b, 0 ≤ quarterVector b := by
  intro b; cases b <;> norm_num [quarterVector]

/-- The entries of `(1/4, 3/4)` sum to `1`. -/
theorem quarterVector_sum : ∑ b, quarterVector b = 1 := by
  simp only [Fintype.sum_bool, quarterVector]; norm_num

/-- For `t = 2`, the entropy of `(1/4, 3/4)` is `1 - 1/16 - 9/16 = 3/8`. It lies strictly
between `0` and the uniform value `1/2`, so the bounds above are not vacuous. -/
theorem tsallisEntropy_two_quarterVector :
    tsallisEntropy 2 quarterVector = 3 / 8 ∧ 0 < tsallisEntropy 2 quarterVector ∧
      tsallisEntropy 2 quarterVector <
        ((Fintype.card Bool : ℝ) ^ (1 - (2 : ℝ)) - 1) / (1 - 2) := by
  have hval : tsallisEntropy 2 quarterVector = 3 / 8 := by
    unfold tsallisEntropy
    simp only [Fintype.sum_bool, quarterVector, ↓reduceIte, Bool.false_eq_true]
    norm_num [Real.rpow_two]
  refine ⟨hval, by rw [hval]; norm_num, ?_⟩
  rw [hval, Fintype.card_bool]
  norm_num [Real.rpow_neg_one]

example : 0 ≤ tsallisEntropy (1 / 2) quarterVector :=
  tsallisEntropy_nonneg (by norm_num) quarterVector_nonneg quarterVector_sum

example : tsallisEntropy (1 / 2) quarterVector ≤
    ((Fintype.card Bool : ℝ) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - 1 / 2) :=
  tsallisEntropy_le_uniform (by norm_num) (by norm_num) quarterVector_nonneg quarterVector_sum

example : ∑ b, quarterVector b ^ (3 : ℝ) ≤ 1 :=
  sum_rpow_le_one (by norm_num) quarterVector_nonneg quarterVector_sum

example : 1 ≤ ∑ b, quarterVector b ^ (1 / 3 : ℝ) :=
  one_le_sum_rpow (by norm_num) (by norm_num) quarterVector_nonneg quarterVector_sum

example : (Fintype.card Bool : ℝ) ^ (1 - (3 : ℝ)) ≤ ∑ b, quarterVector b ^ (3 : ℝ) :=
  card_rpow_le_sum_rpow (by norm_num) quarterVector_nonneg quarterVector_sum

example :
    ∑ b, quarterVector b ^ (1 / 3 : ℝ) ≤ (Fintype.card Bool : ℝ) ^ (1 - (1 / 3 : ℝ)) :=
  sum_rpow_le_card_rpow (by norm_num) (by norm_num) quarterVector_nonneg quarterVector_sum

example : tsallisEntropy 2 (fun b : Bool => if b = true then (1 : ℝ) else 0) = 0 :=
  tsallisEntropy_pointMass (by norm_num) true

/-- The uniform distribution on `Bool` at `t = 2` has entropy `(2^(-1) - 1) / (-1) = 1/2`. -/
example : tsallisEntropy 2 (fun _ : Bool => 1 / (Fintype.card Bool : ℝ)) = 1 / 2 := by
  rw [tsallisEntropy_uniform, Fintype.card_bool]
  norm_num [Real.rpow_neg_one]

end TextMagnitude
