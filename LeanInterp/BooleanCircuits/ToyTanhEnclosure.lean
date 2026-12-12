import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Exponential

/-!
# Certified rational bounds on the hyperbolic tangent

To prove that a network with the activation `tanh` computes a gate, we must know the signs of
its logits. Those logits apply `tanh` to rationals, and the results are in general irrational.
Lean cannot compare them by computation. So we compute, for every rational `q`, two rationals
`(tanhBounds K n p q).1 ≤ tanh q ≤ (tanhBounds K n p q).2`, and prove once that the bounds are
correct for every `q`. Lean then evaluates the bounds by computation.

The bounds come from the exponential. For `x ≥ 0` we write `tanh x = 1 - 2 / (exp (2x) + 1)`,
which increases with `exp (2x)`. For `0 ≤ y ≤ 1`, the partial sum `∑_{i < n} yⁱ / i!` of the
Taylor series bounds `exp y` from below, and adding the remainder `yⁿ (n + 1) / (n! n)` bounds it
from above (`Real.sum_le_exp_of_nonneg`, `Real.exp_bound'`). For a larger `y ≤ 2ᴷ` we bound
`exp (y / 2ᴷ)` this way and raise the bounds to the power `2ᴷ`. Finally we round the bounds
outward to multiples of `2⁻ᵖ`, which keeps the later arithmetic small. For `x < 0` we use
`tanh (-x) = -tanh x`. When `2|x| > 2ᴷ`, we use the bounds `-1` and `1`.

We also prove that `tanh` is strictly increasing (`Real.tanh_strictMono`), which Mathlib does not
state. With monotonicity, bounds at the two ends of an interval bound `tanh` on the whole
interval.

## Main declarations

* `Real.tanh_eq_one_sub`, `Real.tanh_strictMono`, `Real.tanh_monotone`.
* `expTaylor`, `expRemainder`: the Taylor bounds on `exp` over `ℚ`.
* `roundDown`, `roundUp`: outward rounding to multiples of `2⁻ᵖ`.
* `tanhBounds K n p q`: the certified bounds. They evaluate the Taylor bounds with `n` terms at
  `2q / 2ᴷ`, raise them to the power `2ᴷ`, and round to multiples of `2⁻ᵖ`. `tanhBounds_spec`
  proves them correct for every rational `q`.
-/

namespace Real

/-- On the reals, `tanh x = 1 - 2 / (exp (2x) + 1)`. This form shows that `tanh` increases with
`exp (2x)`. -/
theorem tanh_eq_one_sub (x : ℝ) : tanh x = 1 - 2 / (exp (2 * x) + 1) := by
  have hx : 0 < exp x := exp_pos x
  have h2x : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
  have hneg : exp (-x) = (exp x)⁻¹ := exp_neg x
  rw [tanh_eq, h2x, hneg]
  field_simp
  ring

/-- **`tanh` is strictly increasing.** It is `1 - 2 / (exp (2x) + 1)`, and `exp` is strictly
increasing. -/
theorem tanh_strictMono : StrictMono tanh := by
  intro x y hxy
  rw [tanh_eq_one_sub, tanh_eq_one_sub]
  have hexp : exp (2 * x) < exp (2 * y) := exp_lt_exp.2 (by linarith)
  have hx : 0 < exp (2 * x) + 1 := by positivity
  have hdiv : 2 / (exp (2 * y) + 1) < 2 / (exp (2 * x) + 1) :=
    div_lt_div_of_pos_left two_pos hx (by linarith)
  linarith

/-- `tanh` is monotone (nondecreasing). -/
theorem tanh_monotone : Monotone tanh := tanh_strictMono.monotone

end Real

namespace BooleanCircuits

open Finset

/-- The partial sum `∑_{i < n} yⁱ / i!` of the Taylor series of `exp`, over `ℚ`. We define it by
recursion on `n` so that Lean can evaluate it quickly. -/
def expTaylor : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, y => expTaylor n y + y ^ n / (n.factorial : ℚ)

/-- The remainder bound `yⁿ (n + 1) / (n! n)` of the Taylor series of `exp` on `[0, 1]`. It needs
`n > 0`: for `n = 0` Lean's division by zero makes it `0`. -/
def expRemainder (n : ℕ) (y : ℚ) : ℚ := y ^ n * (n + 1) / (n.factorial * n)

/-- The cast of the Taylor partial sum is the real Taylor partial sum. -/
theorem expTaylor_cast (n : ℕ) (y : ℚ) :
    (expTaylor n y : ℝ) = ∑ i ∈ range n, (y : ℝ) ^ i / i.factorial := by
  induction n with
  | zero => simp [expTaylor]
  | succ n ih => rw [expTaylor, sum_range_succ, ← ih]; push_cast; ring

/-- The Taylor partial sum of a nonnegative rational is nonnegative. -/
theorem expTaylor_nonneg (n : ℕ) {y : ℚ} (hy : 0 ≤ y) : 0 ≤ expTaylor n y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [expTaylor]; positivity

/-- **Taylor bounds on `exp`.** For a rational `0 ≤ y ≤ 1` and `n > 0`,
`expTaylor n y ≤ exp y ≤ expTaylor n y + expRemainder n y`. -/
theorem exp_mem_taylor {n : ℕ} (hn : 0 < n) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (expTaylor n y : ℝ) ≤ Real.exp y ∧
      Real.exp y ≤ (expTaylor n y : ℝ) + (expRemainder n y : ℝ) := by
  have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
  have hy1' : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  refine ⟨?_, ?_⟩
  · rw [expTaylor_cast]
    exact Real.sum_le_exp_of_nonneg hy0' n
  · have h := Real.exp_bound' hy0' hy1' hn
    rw [expTaylor_cast, expRemainder]
    push_cast
    simpa only [mul_div_assoc] using h

/-- **Bounds on `exp` over `[0, 2ᴷ]`.** Write `y' = y / 2ᴷ`, which lies in `[0, 1]`. Then
`exp y = exp(y') ^ 2ᴷ`, and the Taylor bounds at `y'`, raised to the power `2ᴷ`, bound `exp y`. -/
theorem exp_mem_scaled (K : ℕ) {n : ℕ} (hn : 0 < n) {y : ℚ} (hy0 : 0 ≤ y) (hyK : y ≤ 2 ^ K) :
    ((expTaylor n (y / 2 ^ K) ^ 2 ^ K : ℚ) : ℝ) ≤ Real.exp y ∧
      Real.exp y ≤
        (((expTaylor n (y / 2 ^ K) + expRemainder n (y / 2 ^ K)) ^ 2 ^ K : ℚ) : ℝ) := by
  have hpos : (0 : ℚ) < 2 ^ K := by positivity
  have hy'0 : 0 ≤ y / 2 ^ K := div_nonneg hy0 hpos.le
  have hy'1 : y / 2 ^ K ≤ 1 := (div_le_one hpos).2 hyK
  obtain ⟨hlo, hhi⟩ := exp_mem_taylor hn hy'0 hy'1
  -- `exp y = exp (y / 2ᴷ) ^ 2ᴷ`.
  have hexp : Real.exp y = Real.exp ((y / 2 ^ K : ℚ) : ℝ) ^ 2 ^ K := by
    rw [← Real.exp_natCast_mul]
    push_cast
    congr 1
    field_simp
  have hT : (0 : ℝ) ≤ (expTaylor n (y / 2 ^ K) : ℝ) := by
    exact_mod_cast expTaylor_nonneg n hy'0
  rw [hexp, Rat.cast_pow, Rat.cast_pow, Rat.cast_add]
  exact ⟨pow_le_pow_left₀ hT hlo _, pow_le_pow_left₀ (Real.exp_pos _).le hhi _⟩

/-- Rounding down to a multiple of `2⁻ᵖ`: `⌊q 2ᵖ⌋ / 2ᵖ`. -/
def roundDown (p : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ p⌋ : ℚ) / 2 ^ p

/-- Rounding up to a multiple of `2⁻ᵖ`: `⌈q 2ᵖ⌉ / 2ᵖ`. -/
def roundUp (p : ℕ) (q : ℚ) : ℚ := (⌈q * 2 ^ p⌉ : ℚ) / 2 ^ p

/-- Rounding down gives a smaller number. -/
theorem roundDown_le (p : ℕ) (q : ℚ) : roundDown p q ≤ q := by
  have hpos : (0 : ℚ) < 2 ^ p := by positivity
  rw [roundDown, div_le_iff₀ hpos]
  exact Int.floor_le _

/-- Rounding up gives a larger number. -/
theorem le_roundUp (p : ℕ) (q : ℚ) : q ≤ roundUp p q := by
  have hpos : (0 : ℚ) < 2 ^ p := by positivity
  rw [roundUp, le_div_iff₀ hpos]
  exact Int.le_ceil _

/-- The map `E ↦ 1 - 2 / (E + 1)` is monotone on `E ≥ 0`. Through it, bounds on `exp (2x)` give
bounds on `tanh x`. -/
theorem one_sub_two_div_le {E E' : ℝ} (hE : 0 ≤ E) (h : E ≤ E') :
    1 - 2 / (E + 1) ≤ 1 - 2 / (E' + 1) := by
  have hdiv : 2 / (E' + 1) ≤ 2 / (E + 1) := div_le_div_of_nonneg_left (by norm_num)
    (by linarith) (by linarith)
  linarith

/-- The **bounds on `tanh q` for `q ≥ 0`**, with `K` halvings, `n` Taylor terms and precision `p`.
When `2q ≤ 2ᴷ`, they come from the bounds on `exp (2q)` and are rounded outward. Otherwise they
are `-1` and `1`. -/
def tanhBoundsNonneg (K n p : ℕ) (q : ℚ) : ℚ × ℚ :=
  if 2 * q ≤ 2 ^ K then
    (roundDown p (1 - 2 / (expTaylor n (2 * q / 2 ^ K) ^ 2 ^ K + 1)),
      roundUp p
        (1 - 2 / ((expTaylor n (2 * q / 2 ^ K) + expRemainder n (2 * q / 2 ^ K)) ^ 2 ^ K + 1)))
  else (-1, 1)

/-- The bounds for `q ≥ 0` are correct. -/
theorem tanhBoundsNonneg_spec (K : ℕ) {n : ℕ} (hn : 0 < n) (p : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    ((tanhBoundsNonneg K n p q).1 : ℝ) ≤ Real.tanh q ∧
      Real.tanh q ≤ (tanhBoundsNonneg K n p q).2 := by
  unfold tanhBoundsNonneg
  split_ifs with hK
  · obtain ⟨hlo, hhi⟩ := exp_mem_scaled K hn (by linarith : (0 : ℚ) ≤ 2 * q) hK
    set L := expTaylor n (2 * q / 2 ^ K) ^ 2 ^ K
    set U := (expTaylor n (2 * q / 2 ^ K) + expRemainder n (2 * q / 2 ^ K)) ^ 2 ^ K
    have hL : (0 : ℝ) ≤ (L : ℝ) := by
      have : (0 : ℚ) ≤ L := pow_nonneg (expTaylor_nonneg n (by positivity)) _
      exact_mod_cast this
    have htanh : Real.tanh q = 1 - 2 / (Real.exp ((2 * q : ℚ) : ℝ) + 1) := by
      rw [Real.tanh_eq_one_sub]
      push_cast
      rfl
    have hdown : ((roundDown p (1 - 2 / (L + 1)) : ℚ) : ℝ) ≤ ((1 - 2 / (L + 1) : ℚ) : ℝ) := by
      exact_mod_cast roundDown_le p _
    have hup : ((1 - 2 / (U + 1) : ℚ) : ℝ) ≤ ((roundUp p (1 - 2 / (U + 1)) : ℚ) : ℝ) := by
      exact_mod_cast le_roundUp p _
    push_cast at hdown hup
    rw [htanh]
    exact ⟨hdown.trans (one_sub_two_div_le hL hlo),
      (one_sub_two_div_le (Real.exp_pos _).le hhi).trans hup⟩
  · push_cast
    exact ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩

/-- The **certified bounds on `tanh q`** for every rational `q`. For `q < 0` we use
`tanh q = -tanh (-q)`. -/
def tanhBounds (K n p : ℕ) (q : ℚ) : ℚ × ℚ :=
  if 0 ≤ q then tanhBoundsNonneg K n p q
  else (-(tanhBoundsNonneg K n p (-q)).2, -(tanhBoundsNonneg K n p (-q)).1)

/-- **The bounds are correct**: `(tanhBounds K n p q).1 ≤ tanh q ≤ (tanhBounds K n p q).2` for
every rational `q`, whenever we use at least one Taylor term. -/
theorem tanhBounds_spec (K : ℕ) {n : ℕ} (hn : 0 < n) (p : ℕ) (q : ℚ) :
    ((tanhBounds K n p q).1 : ℝ) ≤ Real.tanh q ∧ Real.tanh q ≤ (tanhBounds K n p q).2 := by
  unfold tanhBounds
  split_ifs with hq
  · exact tanhBoundsNonneg_spec K hn p hq
  · obtain ⟨hlo, hhi⟩ := tanhBoundsNonneg_spec K hn p (by linarith : 0 ≤ -q)
    have hneg : Real.tanh ((-q : ℚ) : ℝ) = -Real.tanh q := by push_cast; exact Real.tanh_neg _
    rw [hneg] at hlo hhi
    push_cast
    constructor <;> linarith

/-- **Sanity check at `1/2`.** With `5` halvings, `6` Taylor terms and precision
`16`, both bounds at `1/2` lie between `0.4621` and `0.4622`, and `tanh (1/2) = 0.46211…`. -/
theorem tanhBounds_half :
    4621 / 10000 < (tanhBounds 5 6 16 (1 / 2)).1 ∧
      (tanhBounds 5 6 16 (1 / 2)).2 < 4622 / 10000 := by
  decide +kernel

end BooleanCircuits
