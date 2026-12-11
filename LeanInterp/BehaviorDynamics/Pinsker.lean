import LeanInterp.Common.Information

/-!
# Pinsker's inequality for finite distributions

**Pinsker's inequality** bounds total variation by KL divergence:
`2 TV(q, p)² ≤ D(q ‖ p)`. A small KL divergence therefore forces the two distributions to
give close means to every score with values in `[0, 1]`.

We prove it on a finite set of outcomes, for probability vectors with `p > 0`. The proof has
two steps.

* A one-variable inequality: `3 (x - 1)² ≤ (2x + 4) klFun(x)` for `x ≥ 0`, where
  `klFun x = x ln x + 1 - x` is Mathlib's integrand of KL divergence. We prove it by calculus.
* Sedrakyan's form of Cauchy-Schwarz, with weights `(2q + 4p) / 3` that sum to `2`, turns the
  pointwise inequality into `(∑ |q - p|)² ≤ 2 D(q ‖ p)`.

Main declarations:

* `three_mul_sub_one_sq_le_mul_klFun`: the one-variable inequality.
* `pinsker_finite`: Pinsker's inequality.
* `abs_expect_sub_le_tv`: a score with values in `[0, 1]` has means under `q` and `p` that
  differ by at most `TV(q, p)`.
* `abs_expect_sub_le_sqrt`: the same gap is at most `√(D(q ‖ p) / 2)`.
-/

noncomputable section

namespace LeanInterp

open Real Finset InformationTheory

/-! ### A one-variable inequality -/

/-- The auxiliary function `s(x) = (x + 1) ln x - 2 (x - 1)` has derivative
`ln x + (x + 1) / x - 2` at every `x ≠ 0`. -/
private theorem hasDerivAt_logSlope {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y + 1) * Real.log y - 2 * (y - 1))
      (Real.log x + (x + 1) / x - 2) x := by
  have h := (((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hx)).sub
    (((hasDerivAt_id x).sub_const 1).const_mul 2)
  refine h.congr_deriv ?_
  simp only [id, div_eq_mul_inv]
  ring

/-- The function `s(x) = (x + 1) ln x - 2 (x - 1)` grows on `x > 0`. Its derivative is
`ln x + 1 / x - 1`, which is nonnegative because `ln x ≥ 1 - 1 / x`. -/
private theorem logSlope_monotoneOn :
    MonotoneOn (fun y : ℝ => (y + 1) * Real.log y - 2 * (y - 1)) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_logSlope (ne_of_gt hx)).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_logSlope (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hxpos : (0 : ℝ) < x := hx
    rw [(hasDerivAt_logSlope hxpos.ne').deriv]
    have log_lower := Real.one_sub_inv_le_log_of_pos hxpos
    have split : (x + 1) / x = 1 + x⁻¹ := by field_simp
    linarith

/-- The function `s(x) = (x + 1) ln x - 2 (x - 1)` vanishes at `x = 1`, so it is nonpositive
on `(0, 1]` and nonnegative on `[1, ∞)`. This is the sign it has on `(0, 1]`. -/
private theorem logSlope_nonpos {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (x + 1) * Real.log x - 2 * (x - 1) ≤ 0 := by
  have h := logSlope_monotoneOn (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 one_pos) hx1
  simpa using h

/-- The sign of `s(x) = (x + 1) ln x - 2 (x - 1)` on `[1, ∞)`: nonnegative. -/
private theorem logSlope_nonneg {x : ℝ} (hx1 : 1 ≤ x) :
    0 ≤ (x + 1) * Real.log x - 2 * (x - 1) := by
  have h := logSlope_monotoneOn (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by linarith)) hx1
  simpa using h

/-- The gap `g(x) = (2x + 4) klFun(x) - 3 (x - 1)²` has derivative `4 s(x)` at every `x ≠ 0`,
where `s(x) = (x + 1) ln x - 2 (x - 1)`. -/
private theorem hasDerivAt_pinskerGap {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (2 * y + 4) * klFun y - 3 * (y - 1) ^ 2)
      (4 * ((x + 1) * Real.log x - 2 * (x - 1))) x := by
  have h := ((((hasDerivAt_id x).const_mul 2).add_const 4).mul (hasDerivAt_klFun hx)).sub
    ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3)
  refine h.congr_deriv ?_
  simp only [id, klFun_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The gap `g(x) = (2x + 4) klFun(x) - 3 (x - 1)²` is continuous. -/
private theorem continuous_pinskerGap :
    Continuous (fun y : ℝ => (2 * y + 4) * klFun y - 3 * (y - 1) ^ 2) := by
  have := continuous_klFun
  fun_prop

/-- **The one-variable inequality behind Pinsker**: `3 (x - 1)² ≤ (2x + 4) klFun(x)` for
`x ≥ 0`, where `klFun x = x ln x + 1 - x`. The gap between the two sides vanishes at `x = 1`.
It falls on `[0, 1]` and rises on `[1, ∞)`, because its derivative has the sign of `x - 1`. -/
theorem three_mul_sub_one_sq_le_mul_klFun {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * klFun x := by
  set g : ℝ → ℝ := fun y => (2 * y + 4) * klFun y - 3 * (y - 1) ^ 2 with hg
  have g_one : g 1 = 0 := by simp [hg, klFun_one]
  suffices 0 ≤ g x by simpa [hg] using this
  rcases le_total x 1 with hx1 | hx1
  · have falls : AntitoneOn g (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) continuous_pinskerGap.continuousOn
        ?_ ?_
      · rw [interior_Icc]
        exact fun y hy =>
          (hasDerivAt_pinskerGap (ne_of_gt hy.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        rw [(hasDerivAt_pinskerGap (ne_of_gt hy.1)).deriv]
        have := logSlope_nonpos hy.1 hy.2.le
        linarith
    have h := falls ⟨hx, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1
    rwa [g_one] at h
  · have rises : MonotoneOn g (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_pinskerGap.continuousOn
        ?_ ?_
      · rw [interior_Ici]
        exact fun y hy => (hasDerivAt_pinskerGap
          (ne_of_gt (lt_trans one_pos hy))).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro y hy
        rw [(hasDerivAt_pinskerGap (ne_of_gt (lt_trans one_pos hy))).deriv]
        have := logSlope_nonneg (le_of_lt hy)
        linarith
    have h := rises (Set.mem_Ici.2 le_rfl) hx1 hx1
    rwa [g_one] at h

/-! ### Pinsker's inequality -/

/-- One term of the Cauchy-Schwarz step. With weight `w = (2q + 4p) / 3` and `p > 0`,
`(q - p)² / w ≤ p klFun(q / p)`. This is the one-variable inequality at `x = q / p`,
multiplied by `p² / 3`. -/
private theorem sq_div_weight_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    |q - p| ^ 2 / ((2 * q + 4 * p) / 3) ≤ p * klFun (q / p) := by
  have hw : 0 < (2 * q + 4 * p) / 3 := by linarith
  rw [div_le_iff₀ hw, sq_abs]
  have key := three_mul_sub_one_sq_le_mul_klFun (div_nonneg hq hp.le)
  have diff : q - p = p * (q / p - 1) := by field_simp
  have weight : 2 * q + 4 * p = p * (2 * (q / p) + 4) := by field_simp
  rw [diff, weight]
  generalize q / p = x at key ⊢
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg p)]

/-- **Pinsker's inequality** for finite distributions: `2 TV(q, p)² ≤ D(q ‖ p)`, for
probability vectors `p` and `q` with `p > 0`.

Write `S = ∑ |q - p| = 2 TV(q, p)`. The weights `w = (2q + 4p) / 3` are positive and add up
to `2`. Sedrakyan's form of Cauchy-Schwarz gives `S² / 2 ≤ ∑ (q - p)² / w`. Each term is at
most `p klFun(q / p)`, and these terms add up to `D(q ‖ p)`. -/
theorem pinsker_finite {A : Type*} [Fintype A] {p q : A → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ a, 0 < p a) :
    2 * (totalVariationDist q p) ^ 2 ≤ klDiv q p := by
  have weight_pos : ∀ a ∈ univ, 0 < (2 * q a + 4 * p a) / 3 := fun a _ => by
    linarith [hq.1 a, hpos a]
  have weight_sum : ∑ a, (2 * q a + 4 * p a) / 3 = 2 := by
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, hq.2, hp.2]
    norm_num
  have titu := sq_sum_div_le_sum_sq_div univ (fun a => |q a - p a|) weight_pos
  rw [weight_sum] at titu
  have terms : ∑ a, |q a - p a| ^ 2 / ((2 * q a + 4 * p a) / 3) ≤
      ∑ a, p a * klFun (q a / p a) :=
    sum_le_sum fun a _ => sq_div_weight_le (hpos a) (hq.1 a)
  rw [klDiv_eq_sum_klFun hpos (hq.2.trans hp.2.symm)]
  rw [totalVariationDist]
  linarith

/-! ### Bounded scores -/

/-- **Total variation bounds the gap in means.** For probability vectors `p` and `q` and a
score `b` with values in `[0, 1]`, `|E_q b - E_p b| ≤ TV(q, p)`. Both distributions have total
mass `1`, so the gap equals `∑ (q - p)(b - 1/2)`, and `|b - 1/2| ≤ 1/2`. -/
theorem abs_expect_sub_le_tv {A : Type*} [Fintype A] {p q : A → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) {b : A → ℝ}
    (hb0 : ∀ a, 0 ≤ b a) (hb1 : ∀ a, b a ≤ 1) :
    |∑ a, q a * b a - ∑ a, p a * b a| ≤ totalVariationDist q p := by
  have centered : ∑ a, q a * b a - ∑ a, p a * b a =
      ∑ a, (q a - p a) * (b a - 1 / 2) := by
    have expand : ∑ a, (q a - p a) * (b a - 1 / 2) =
        ∑ a, q a * b a - ∑ a, p a * b a - (∑ a, q a - ∑ a, p a) / 2 := by
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    rw [expand, hq.2, hp.2]
    ring
  have half : ∀ a, |b a - 1 / 2| ≤ 1 / 2 := fun a =>
    abs_le.2 ⟨by linarith [hb0 a], by linarith [hb1 a]⟩
  rw [centered, totalVariationDist, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (half a) (abs_nonneg _)

/-- **KL divergence bounds the gap in means.** For probability vectors `p` and `q` with `p > 0`
and a score `b` with values in `[0, 1]`, `|E_q b - E_p b| ≤ √(D(q ‖ p) / 2)`. This chains
`abs_expect_sub_le_tv` with Pinsker's inequality. -/
theorem abs_expect_sub_le_sqrt {A : Type*} [Fintype A] {p q : A → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (hpos : ∀ a, 0 < p a)
    {b : A → ℝ} (hb0 : ∀ a, 0 ≤ b a) (hb1 : ∀ a, b a ≤ 1) :
    |∑ a, q a * b a - ∑ a, p a * b a| ≤ √(klDiv q p / 2) := by
  refine (abs_expect_sub_le_tv hp hq hb0 hb1).trans ?_
  have pinsker := pinsker_finite hp hq hpos
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-! ### Sanity check on a non-degenerate case -/

/-- The hypotheses of `pinsker_finite` and `abs_expect_sub_le_sqrt` hold in a non-degenerate
case. Take `q = (1/4, 3/4)`, the uniform `p = (1/2, 1/2)` and the score `b = (0, 1)`. Then `p`
and `q` are probability vectors, `p > 0`, `b` lies in `[0, 1]`, and the means differ, so the
bounds say something. -/
theorem pinsker_hypotheses_nondegenerate :
    IsProbabilityVector (![1/4, 3/4] : Fin 2 → ℝ) ∧
      IsProbabilityVector (uniformVector (Fin 2)) ∧ (∀ a, 0 < uniformVector (Fin 2) a) ∧
      (∀ a, 0 ≤ (![0, 1] : Fin 2 → ℝ) a) ∧ (∀ a, (![0, 1] : Fin 2 → ℝ) a ≤ 1) ∧
      0 < |∑ a, (![1/4, 3/4] : Fin 2 → ℝ) a * (![0, 1] : Fin 2 → ℝ) a -
        ∑ a, uniformVector (Fin 2) a * (![0, 1] : Fin 2 → ℝ) a| := by
  refine ⟨⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    uniformVector_isProbabilityVector, uniformVector_pos,
    fun a => by fin_cases a <;> norm_num, fun a => by fin_cases a <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two, uniformVector]
  norm_num

end LeanInterp

end
