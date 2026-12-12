import LeanInterp.Bridges.HomogenizationAnchoredExists

/-!
# Bridge: with one axis the anchored mean square deviance never falls (Rios-Sialer, Appendix A)

Anchored xeno-reproduction (`HomogenizationAnchoredExists.lean`) scores responses on `n`
behavior axes, the coordinates of `B : Y → [0,1]ⁿ`. Write `E_β[∂_β²]` for the mean square
deviance of the anchored model at strength `β`: the mean of the squared distance of a response
from the model's default. With two axes it can fall (`crossFour_meanSq_strictAnti` in
`HomogenizationAnchoredCross.lean`). This file proves that with one axis it cannot. This settles
`OneAxisAnchoredMeanSqMonotone`.

Let `x = B − E_{P₀}[B]` be the centered score. With one axis the stray reward is `|x|`, and the
anchored model is `Q ∝ P₀ exp(β |x| + ν x)` with `E_Q[x] = 0`. Split the responses by the sign of
`x`. On `x ≥ 0` the exponent is `s |x|` with `s = β + ν`. On `x < 0` it is `t |x|` with
`t = β − ν`. So each side is a one-parameter exponential family in `|x|`.

* The constraint says the two sides carry the same unnormalized mass of `|x|`,
  `m = ∑_{x ≥ 0} P₀ |x| e^{s|x|} = ∑_{x < 0} P₀ |x| e^{t|x|}`. The first sum rises strictly
  with `s` and the second with `t`. Since `s + t = 2β`, both `s` and `t` rise with `β`
  (`centered_meanSq_le`).
* On each side, the second moment of `|x|` divided by `m` rises with the parameter, and the
  zeroth moment divided by `m` falls (`tiltMoment_succ_mul_le`, Chebyshev's sum inequality).
* `E[x²]` is the ratio of the summed second moments to the summed zeroth moments. Divide both by
  `m`: the numerator rises and the denominator falls, so the ratio rises.

Main declarations:

* `chebyshev_sum_le`: the weighted Chebyshev sum inequality.
* `centered_meanSq_le`: the comparison of two anchored tilts of a centered score.
* `anchoredXeno_meanSq_monotoneOn`: with one axis, `E_β[∂_β²]` is nondecreasing in `β > 0`.
* `oneAxisAnchoredMeanSqMonotone`: the statement `OneAxisAnchoredMeanSqMonotone` holds.
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization

section Chebyshev

variable {Y : Type*} [Fintype Y]

/-- **Chebyshev's identity.** Twice the gap `(∑ w)(∑ w f g) − (∑ w f)(∑ w g)` is the double sum
of `w(y) w(z) (f(y) − f(z)) (g(y) − g(z))`. -/
theorem two_mul_chebyshev_gap (w f g : Y → ℝ) :
    2 * ((∑ y, w y) * (∑ y, w y * f y * g y) - (∑ y, w y * f y) * (∑ y, w y * g y)) =
      ∑ y, ∑ z, w y * w z * ((f y - f z) * (g y - g z)) := by
  have h : ∀ y z, w y * w z * ((f y - f z) * (g y - g z)) =
      w y * f y * g y * w z + w y * (w z * f z * g z) - w y * f y * (w z * g z) -
        w y * g y * (w z * f z) := fun _ _ => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

/-- **Chebyshev's sum inequality, weighted.** If the weights are nonnegative and `f` and `g` rise
and fall together, then `(∑ w f)(∑ w g) ≤ (∑ w)(∑ w f g)`. -/
theorem chebyshev_sum_le {w f g : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hfg : ∀ y z, 0 ≤ (f y - f z) * (g y - g z)) :
    (∑ y, w y * f y) * (∑ y, w y * g y) ≤ (∑ y, w y) * (∑ y, w y * f y * g y) := by
  have hgap := two_mul_chebyshev_gap w f g
  have hnn : 0 ≤ ∑ y, ∑ z, w y * w z * ((f y - f z) * (g y - g z)) :=
    sum_nonneg fun y _ => sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hw y) (hw z)) (hfg y z)
  linarith

/-- For `δ ≥ 0`, the differences `a − b` and `exp(δ a) − exp(δ b)` have the same sign. -/
theorem sub_mul_exp_sub_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (a b : ℝ) :
    0 ≤ (a - b) * (exp (δ * a) - exp (δ * b)) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
      (sub_nonpos.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left h hδ)))
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left h hδ)))

end Chebyshev

section Moments

variable {Y : Type*} [Fintype Y]

/-- **The `k`th tilted moment** `∑ p(y) v(y)ᵏ exp(s v(y))`: the unnormalized `k`th moment of `v`
under the weights `p` tilted by `exp(s v)`. -/
noncomputable def tiltMoment (p v : Y → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ y, p y * v y ^ k * exp (s * v y)

/-- **Consecutive tilted moments.** For nonnegative weights and a nonnegative `v`, the ratio of
the `(k+1)`th to the `k`th tilted moment rises with the tilt `s`. Proof: Chebyshev's sum
inequality for `v` and `exp((s' − s) v)` under the weights of the tilt at `s`. -/
theorem tiltMoment_succ_mul_le {p v : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hv : ∀ y, 0 ≤ v y) (k : ℕ)
    {s s' : ℝ} (hs : s ≤ s') :
    tiltMoment p v (k + 1) s * tiltMoment p v k s' ≤
      tiltMoment p v (k + 1) s' * tiltMoment p v k s := by
  set c : Y → ℝ := fun y => p y * v y ^ k * exp (s * v y)
  have hc : ∀ y, 0 ≤ c y := fun y =>
    mul_nonneg (mul_nonneg (hp y) (pow_nonneg (hv y) k)) (exp_pos _).le
  have hexp : ∀ y, exp (s' * v y) = exp (s * v y) * exp ((s' - s) * v y) := fun y => by
    rw [← exp_add]
    ring_nf
  have h1 : tiltMoment p v (k + 1) s = ∑ y, c y * v y :=
    sum_congr rfl fun y _ => by simp only [c, pow_succ]; ring
  have h2 : tiltMoment p v k s' = ∑ y, c y * exp ((s' - s) * v y) :=
    sum_congr rfl fun y _ => by simp only [c, hexp]; ring
  have h3 : tiltMoment p v (k + 1) s' = ∑ y, c y * v y * exp ((s' - s) * v y) :=
    sum_congr rfl fun y _ => by simp only [c, hexp, pow_succ]; ring
  have hcheb := chebyshev_sum_le hc fun y z => sub_mul_exp_sub_nonneg (sub_nonneg.2 hs) (v y) (v z)
  have h4 : tiltMoment p v k s = ∑ y, c y := rfl
  rw [h1, h2, h3, h4]
  linarith [mul_comm (∑ y, c y) (∑ y, c y * v y * exp ((s' - s) * v y))]

/-- Tilted moments of nonnegative weights and a nonnegative `v` are nonnegative. -/
theorem tiltMoment_nonneg {p v : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hv : ∀ y, 0 ≤ v y) (k : ℕ)
    (s : ℝ) : 0 ≤ tiltMoment p v k s :=
  sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hp y) (pow_nonneg (hv y) k)) (exp_pos _).le

/-- The first tilted moment is positive once some response has positive weight and positive
`v`. -/
theorem tiltMoment_one_pos {p v : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hv : ∀ y, 0 ≤ v y) {y₀ : Y}
    (hp₀ : 0 < p y₀) (hv₀ : 0 < v y₀) (s : ℝ) : 0 < tiltMoment p v 1 s :=
  sum_pos' (fun y _ => mul_nonneg (mul_nonneg (hp y) (pow_nonneg (hv y) 1)) (exp_pos _).le)
    ⟨y₀, mem_univ _, mul_pos (mul_pos hp₀ (pow_pos hv₀ 1)) (exp_pos _)⟩

/-- **The first tilted moment rises strictly** with the tilt, once some response has positive
weight and positive `v`. -/
theorem tiltMoment_one_lt {p v : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hv : ∀ y, 0 ≤ v y) {y₀ : Y}
    (hp₀ : 0 < p y₀) (hv₀ : 0 < v y₀) {s s' : ℝ} (hs : s < s') :
    tiltMoment p v 1 s < tiltMoment p v 1 s' := by
  refine sum_lt_sum (fun y _ => ?_) ⟨y₀, mem_univ _, ?_⟩
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right hs.le (hv y)))
      (mul_nonneg (hp y) (pow_nonneg (hv y) 1))
  · exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (mul_lt_mul_of_pos_right hs hv₀))
      (mul_pos hp₀ (pow_pos hv₀ 1))

end Moments

section Split

variable {Y : Type*} [Fintype Y]

/-- The weights restricted to the responses with `x ≥ 0`. -/
noncomputable def upperWeight (p x : Y → ℝ) (y : Y) : ℝ := if 0 ≤ x y then p y else 0

/-- The weights restricted to the responses with `x < 0`. -/
noncomputable def lowerWeight (p x : Y → ℝ) (y : Y) : ℝ := if 0 ≤ x y then 0 else p y

omit [Fintype Y] in
/-- **Splitting a term by the sign of `x`.** The exponent `β |x| + ν x` is `(β + ν) |x|` where
`x ≥ 0` and `(β − ν) |x|` where `x < 0`. -/
theorem mul_abs_pow_exp_split (p x : Y → ℝ) (β ν : ℝ) (k : ℕ) (y : Y) :
    p y * |x y| ^ k * exp (β * |x y| + ν * x y) =
      upperWeight p x y * |x y| ^ k * exp ((β + ν) * |x y|) +
        lowerWeight p x y * |x y| ^ k * exp ((β - ν) * |x y|) := by
  by_cases h : 0 ≤ x y
  · simp only [upperWeight, lowerWeight, h, ↓reduceIte, abs_of_nonneg h, zero_mul, add_zero]
    ring_nf
  · have hn : x y < 0 := not_le.1 h
    simp only [upperWeight, lowerWeight, h, ↓reduceIte, abs_of_neg hn, zero_mul, zero_add]
    ring_nf

omit [Fintype Y] in
/-- **Splitting the constraint term by the sign of `x`.** The term `p x exp(β |x| + ν x)` is
`p |x| exp((β + ν) |x|)` where `x ≥ 0` and `−p |x| exp((β − ν) |x|)` where `x < 0`. -/
theorem mul_exp_split (p x : Y → ℝ) (β ν : ℝ) (y : Y) :
    p y * x y * exp (β * |x y| + ν * x y) =
      upperWeight p x y * |x y| ^ 1 * exp ((β + ν) * |x y|) -
        lowerWeight p x y * |x y| ^ 1 * exp ((β - ν) * |x y|) := by
  by_cases h : 0 ≤ x y
  · simp only [upperWeight, lowerWeight, h, ↓reduceIte, abs_of_nonneg h, zero_mul, sub_zero]
    ring_nf
  · have hn : x y < 0 := not_le.1 h
    simp only [upperWeight, lowerWeight, h, ↓reduceIte, abs_of_neg hn, zero_mul, zero_sub]
    ring_nf

/-- A sum `∑ p |x|ᵏ exp(β |x| + ν x)` is the sum of the tilted moments of the two sides. -/
theorem sum_abs_pow_exp_eq (p x : Y → ℝ) (β ν : ℝ) (k : ℕ) :
    ∑ y, p y * |x y| ^ k * exp (β * |x y| + ν * x y) =
      tiltMoment (upperWeight p x) (fun y => |x y|) k (β + ν) +
        tiltMoment (lowerWeight p x) (fun y => |x y|) k (β - ν) := by
  simp only [mul_abs_pow_exp_split p x β ν k, sum_add_distrib, tiltMoment]

/-- The constraint sum `∑ p x exp(β |x| + ν x)` is the difference of the first tilted moments of
the two sides. -/
theorem sum_mul_exp_eq (p x : Y → ℝ) (β ν : ℝ) :
    ∑ y, p y * x y * exp (β * |x y| + ν * x y) =
      tiltMoment (upperWeight p x) (fun y => |x y|) 1 (β + ν) -
        tiltMoment (lowerWeight p x) (fun y => |x y|) 1 (β - ν) := by
  simp only [mul_exp_split p x β ν, sum_sub_distrib, tiltMoment]

end Split

section Compare

variable {Y : Type*} [Fintype Y]

/-- If a weighted constraint sum with positive weights vanishes and `x` is not identically `0`,
then `x` takes a positive value. -/
theorem exists_pos_of_sum_eq_zero {p x : Y → ℝ} (hp : ∀ y, 0 < p y) {e : Y → ℝ}
    (h : ∑ y, p y * x y * exp (e y) = 0) {y₀ : Y} (hy₀ : x y₀ ≠ 0) : ∃ y, 0 < x y := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hle : ∀ y ∈ univ, p y * x y * exp (e y) ≤ 0 := fun y _ =>
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hp y).le (hno y)) (exp_pos _).le
  have hzero := (sum_eq_zero_iff_of_nonpos hle).1 h y₀ (mem_univ _)
  simp only [mul_eq_zero, (hp y₀).ne', (exp_pos _).ne', false_or, or_false] at hzero
  exact hy₀ hzero

/-- **Two strictly increasing functions that agree at two points.** If `f a₁ = g b₁`,
`f a₂ = g b₂` and `a₁ + b₁ ≤ a₂ + b₂`, then `a₁ ≤ a₂`: otherwise `b₁ < b₂`, and
`f a₂ < f a₁ = g b₁ < g b₂ = f a₂`. -/
theorem le_of_strictMono_eq {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a₁ a₂ b₁ b₂ : ℝ} (h₁ : f a₁ = g b₁) (h₂ : f a₂ = g b₂) (hsum : a₁ + b₁ ≤ a₂ + b₂) :
    a₁ ≤ a₂ := by
  by_contra hlt
  have ha : a₂ < a₁ := not_le.1 hlt
  have hfa := hf ha
  have hgb := hg (show b₁ < b₂ by linarith)
  linarith

/-- **Two anchored tilts of a centered score.** Let `p > 0` be weights and `x` a score. For
`β₁ ≤ β₂`, let `ν₁` and `ν₂` give `x` mean `0` under the normalized tilts
`p exp(βᵢ |x| + νᵢ x)`. Then the mean of `x²` under the second tilt is at least the mean under
the first. Proof: both `β + ν` and `β − ν` rise, because each side's mass of `|x|` rises
strictly in its own parameter and the two masses agree. Then Chebyshev's sum inequality
applies on each side. -/
theorem centered_meanSq_le {p x : Y → ℝ} (hp : ∀ y, 0 < p y) {β₁ β₂ ν₁ ν₂ : ℝ}
    (hβ : β₁ ≤ β₂) (h₁ : ∑ y, p y * x y * exp (β₁ * |x y| + ν₁ * x y) = 0)
    (h₂ : ∑ y, p y * x y * exp (β₂ * |x y| + ν₂ * x y) = 0) :
    (∑ y, p y * |x y| ^ 2 * exp (β₁ * |x y| + ν₁ * x y)) /
        ∑ y, p y * exp (β₁ * |x y| + ν₁ * x y) ≤
      (∑ y, p y * |x y| ^ 2 * exp (β₂ * |x y| + ν₂ * x y)) /
        ∑ y, p y * exp (β₂ * |x y| + ν₂ * x y) := by
  by_cases hx : ∀ y, x y = 0
  · simp only [hx, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, sum_const_zero, zero_div, le_refl]
  obtain ⟨y₀, hy₀⟩ := not_forall.1 hx
  obtain ⟨yu, hyu⟩ := exists_pos_of_sum_eq_zero hp h₁ hy₀
  obtain ⟨yl, hyl⟩ : ∃ y, 0 < -x y := by
    have h₁' : ∑ y, p y * (-x y) * exp (β₁ * |x y| + ν₁ * x y) = 0 := by
      simp only [mul_neg, neg_mul, sum_neg_distrib, h₁, neg_zero]
    exact exists_pos_of_sum_eq_zero hp h₁' (neg_ne_zero.2 hy₀)
  -- The two sides as one-parameter families in `v = |x|`.
  set v : Y → ℝ := fun y => |x y|
  set U := upperWeight p x
  set L := lowerWeight p x
  have hv : ∀ y, 0 ≤ v y := fun y => abs_nonneg _
  have hU : ∀ y, 0 ≤ U y := fun y => by
    simp only [U, upperWeight]; split_ifs <;> simp [(hp y).le]
  have hL : ∀ y, 0 ≤ L y := fun y => by
    simp only [L, lowerWeight]; split_ifs <;> simp [(hp y).le]
  have hUu : 0 < U yu := by simp only [U, upperWeight, hyu.le, ↓reduceIte]; exact hp yu
  have hLl : 0 < L yl := by
    simp only [L, lowerWeight, not_le.2 (neg_pos.1 hyl), ↓reduceIte]; exact hp yl
  have hvu : 0 < v yu := abs_pos.2 hyu.ne'
  have hvl : 0 < v yl := abs_pos.2 (neg_pos.1 hyl).ne
  -- The constraint: both sides carry the same mass of `|x|`.
  have hc₁ : tiltMoment U v 1 (β₁ + ν₁) = tiltMoment L v 1 (β₁ - ν₁) := by
    have := sum_mul_exp_eq p x β₁ ν₁; rw [h₁] at this; linarith
  have hc₂ : tiltMoment U v 1 (β₂ + ν₂) = tiltMoment L v 1 (β₂ - ν₂) := by
    have := sum_mul_exp_eq p x β₂ ν₂; rw [h₂] at this; linarith
  -- Both parameters rise with `β`.
  have hUm : StrictMono (tiltMoment U v 1) := fun _ _ h => tiltMoment_one_lt hU hv hUu hvu h
  have hLm : StrictMono (tiltMoment L v 1) := fun _ _ h => tiltMoment_one_lt hL hv hLl hvl h
  have hs : β₁ + ν₁ ≤ β₂ + ν₂ := le_of_strictMono_eq hUm hLm hc₁ hc₂ (by linarith)
  have ht : β₁ - ν₁ ≤ β₂ - ν₂ := le_of_strictMono_eq hLm hUm hc₁.symm hc₂.symm (by linarith)
  -- Rewrite numerators and denominators as sums of tilted moments.
  have hN : ∀ β ν : ℝ, ∑ y, p y * |x y| ^ 2 * exp (β * |x y| + ν * x y) =
      tiltMoment U v 2 (β + ν) + tiltMoment L v 2 (β - ν) := fun β ν =>
    sum_abs_pow_exp_eq p x β ν 2
  have hZ : ∀ β ν : ℝ, ∑ y, p y * exp (β * |x y| + ν * x y) =
      tiltMoment U v 0 (β + ν) + tiltMoment L v 0 (β - ν) := fun β ν => by
    rw [← sum_abs_pow_exp_eq p x β ν 0]
    simp only [pow_zero, mul_one]
  have hZpos : ∀ β ν : ℝ, 0 < ∑ y, p y * exp (β * |x y| + ν * x y) := fun _ _ =>
    sum_pos (fun y _ => mul_pos (hp y) (exp_pos _)) ⟨y₀, mem_univ _⟩
  rw [div_le_div_iff₀ (hZpos β₁ ν₁) (hZpos β₂ ν₂), hN, hN, hZ, hZ]
  -- Chebyshev on each side.
  have hU2 := tiltMoment_succ_mul_le hU hv 1 hs
  have hL2 := tiltMoment_succ_mul_le hL hv 1 ht
  have hU0 := tiltMoment_succ_mul_le hU hv 0 hs
  have hL0 := tiltMoment_succ_mul_le hL hv 0 ht
  simp only [zero_add, Nat.reduceAdd] at hU2 hL2 hU0 hL0
  have hm₁ := tiltMoment_one_pos hU hv hUu hvu (β₁ + ν₁)
  have hm₂ := tiltMoment_one_pos hU hv hUu hvu (β₂ + ν₂)
  set m₁ := tiltMoment U v 1 (β₁ + ν₁)
  set m₂ := tiltMoment U v 1 (β₂ + ν₂)
  set N₁ := tiltMoment U v 2 (β₁ + ν₁) + tiltMoment L v 2 (β₁ - ν₁)
  set N₂ := tiltMoment U v 2 (β₂ + ν₂) + tiltMoment L v 2 (β₂ - ν₂)
  set Z₁ := tiltMoment U v 0 (β₁ + ν₁) + tiltMoment L v 0 (β₁ - ν₁)
  set Z₂ := tiltMoment U v 0 (β₂ + ν₂) + tiltMoment L v 0 (β₂ - ν₂)
  -- Divided by the mass, the numerator rises and the denominator falls. Each line adds the two
  -- sides' Chebyshev inequalities, after replacing the lower side's mass by the upper side's.
  have hNm : N₁ * m₂ ≤ N₂ * m₁ := by rw [← hc₁, ← hc₂] at hL2; nlinarith
  have hZm : m₁ * Z₂ ≤ m₂ * Z₁ := by rw [← hc₁, ← hc₂] at hL0; nlinarith
  have hN₁ : 0 ≤ N₁ := add_nonneg (tiltMoment_nonneg hU hv 2 _) (tiltMoment_nonneg hL hv 2 _)
  have hN₂ : 0 ≤ N₂ := add_nonneg (tiltMoment_nonneg hU hv 2 _) (tiltMoment_nonneg hL hv 2 _)
  have hZ₂ : 0 ≤ Z₂ := add_nonneg (tiltMoment_nonneg hU hv 0 _) (tiltMoment_nonneg hL hv 0 _)
  have hprod : N₁ * Z₂ * (m₁ * m₂) ≤ N₂ * Z₁ * (m₁ * m₂) := by
    have := mul_le_mul hNm hZm (mul_nonneg hm₁.le hZ₂) (mul_nonneg hN₂ hm₁.le)
    linarith
  exact le_of_mul_le_mul_right hprod (mul_pos hm₁ hm₂)

end Compare

section Xeno

variable {Y : Type*} [Fintype Y]

/-- **The centered score** `x(y) = B(y) − E_{P₀}[B]` on a single axis. With one axis the stray
reward is `|x(y)|` (`localDeviance_eq_abs_centeredScore`). -/
noncomputable def centeredScore (P : PMF Y) (B : BehaviorCharacterization Y 1) (y : Y) : ℝ :=
  B.score y 0 - defaultBehavior P B 0

omit [Fintype Y] in
/-- With one axis the stray reward is the absolute centered score. -/
theorem localDeviance_eq_abs_centeredScore (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (y : Y) : localDeviance P B y = |centeredScore P B y| := by
  rw [localDeviance, deviance_one_axis, centeredScore]

/-- Shifting every exponent by one constant leaves a normalized tilt unchanged. -/
theorem mul_exp_div_sum_shift (p e f : Y → ℝ) (c : ℝ) (he : ∀ y, e y = f y + c) (y : Y) :
    p y * exp (e y) / ∑ z, p z * exp (e z) = p y * exp (f y) / ∑ z, p z * exp (f z) := by
  simp only [he, exp_add, ← mul_assoc, ← sum_mul]
  exact mul_div_mul_right _ _ (exp_pos c).ne'

/-- **The one-axis anchored tilt in centered form**:
`P₀(y) exp(β |x(y)| + ν x(y)) / Z` with `x` the centered score. The constant `ν E_{P₀}[B]`
cancels in the normalization. -/
theorem oneAxis_anchoredTilt_eq (P : PMF Y) (B : BehaviorCharacterization Y 1) {β : ℝ}
    (hβ : β ≠ 0) (ν : Fin 1 → ℝ) (y : Y) :
    anchoredTilt (fun y => (P y).toReal) (localDeviance P B) B.score β ν y =
      (P y).toReal * exp (β * |centeredScore P B y| + ν 0 * centeredScore P B y) /
        ∑ z, (P z).toReal * exp (β * |centeredScore P B z| + ν 0 * centeredScore P B z) := by
  rw [anchoredTilt_eq _ _ _ hβ]
  refine mul_exp_div_sum_shift (fun z => (P z).toReal)
    (fun z => β * localDeviance P B z + ∑ i, ν i * B.score z i)
    (fun z => β * |centeredScore P B z| + ν 0 * centeredScore P B z)
    (ν 0 * defaultBehavior P B 0) (fun z => ?_) y
  simp only [Fin.sum_univ_one, localDeviance_eq_abs_centeredScore, centeredScore]
  ring

omit [Fintype Y] in
/-- A normalized weighted sum: `∑ (p e / Z) g = (∑ p g e) / Z`. -/
theorem sum_div_mul_eq [Fintype Y] (p e g : Y → ℝ) (Z : ℝ) :
    ∑ y, p y * e y / Z * g y = (∑ y, p y * g y * e y) / Z := by
  rw [sum_div]
  exact sum_congr rfl fun y _ => by ring

/-- **Anchored xeno-reproduction with one axis, in centered form.** For a full-support base and
`β > 0`, some `ν` gives the centered score `x` mean `0` under the normalized tilt
`P₀ exp(β |x| + ν x)`. The mean square deviance of `anchoredXeno` is the mean of `x²` under that
tilt. -/
theorem anchoredXeno_meanSq_eq (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y 1) {β : ℝ} (hβ : 0 < β) :
    ∃ ν : ℝ, ∑ y, (P y).toReal * centeredScore P B y *
        exp (β * |centeredScore P B y| + ν * centeredScore P B y) = 0 ∧
      meanSqDeviance (anchoredXeno P B β) B =
        (∑ y, (P y).toReal * |centeredScore P B y| ^ 2 *
            exp (β * |centeredScore P B y| + ν * centeredScore P B y)) /
          ∑ y, (P y).toReal * exp (β * |centeredScore P B y| + ν * centeredScore P B y) := by
  have hQ := anchoredXeno_isAnchoredXeno P hP B hβ
  obtain ⟨ν, -, hQeq⟩ := hQ.exists_eq_anchoredTilt hP hβ
  set x := centeredScore P B
  set e : Y → ℝ := fun y => exp (β * |x y| + ν 0 * x y)
  set Z := ∑ y, (P y).toReal * e y
  have hZ : 0 < Z := by
    have := isProbabilityVector_pmf P
    have := this.nonempty
    exact sum_pos (fun y _ => mul_pos (toReal_pos_of_ne_zero hP y) (exp_pos _)) univ_nonempty
  have htilt : ∀ y, (anchoredXeno P B β y).toReal = (P y).toReal * e y / Z := fun y =>
    (congrFun hQeq y).trans (oneAxis_anchoredTilt_eq P B hβ.ne' ν y)
  refine ⟨ν 0, ?_, ?_⟩
  · -- The anchor `E_Q[B] = E_{P₀}[B]` says that `x` has mean `0` under `Q`.
    have hmean : ∑ y, (anchoredXeno P B β y).toReal * x y = 0 := by
      have hanch := hQ.2.1 0
      have hsum := (isProbabilityVector_pmf (anchoredXeno P B β)).2
      simp only [x, centeredScore, mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
      exact sub_eq_zero.2 hanch
    simp only [htilt, sum_div_mul_eq] at hmean
    exact (div_eq_zero_iff.1 hmean).resolve_right hZ.ne'
  · rw [anchored_meanSqDeviance_eq hQ.2.1]
    simp only [htilt, localDeviance_eq_abs_centeredScore, sum_div_mul_eq]
    rfl

/-- **With one axis, the anchored mean square deviance never falls.** For a full-support base
and a single behavior axis, the mean square deviance `E_β[∂_β²]` of anchored xeno-reproduction
is nondecreasing in `β > 0`. With two axes this fails (`crossFour_meanSq_strictAnti`). Proof:
`anchoredXeno_meanSq_eq` and `centered_meanSq_le`. -/
theorem anchoredXeno_meanSq_monotoneOn (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y 1) :
    MonotoneOn (fun β => meanSqDeviance (anchoredXeno P B β) B) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  obtain ⟨ν₁, h₁, e₁⟩ := anchoredXeno_meanSq_eq P hP B hβ₁
  obtain ⟨ν₂, h₂, e₂⟩ := anchoredXeno_meanSq_eq P hP B hβ₂
  simp only [e₁, e₂]
  exact centered_meanSq_le (toReal_pos_of_ne_zero hP) hle h₁ h₂

/-- **`OneAxisAnchoredMeanSqMonotone` holds.** Every family of anchored xeno-reproduction models
with one axis is `anchoredXeno` (`IsAnchoredXeno.eq_anchoredXeno`), so its mean square deviance
is nondecreasing in `β > 0`. -/
theorem oneAxisAnchoredMeanSqMonotone : OneAxisAnchoredMeanSqMonotone := by
  intro Y _ P B Q hP hQ β₁ hβ₁ β₂ hβ₂ hle
  simp only [(hQ β₁ hβ₁).eq_anchoredXeno hP hβ₁, (hQ β₂ hβ₂).eq_anchoredXeno hP hβ₂]
  exact anchoredXeno_meanSq_monotoneOn P hP B hβ₁ hβ₂ hle

end Xeno

end LeanInterp.Bridges
