import Mathlib

/-!
# Legibility: a fixed budget, a window, and isotropy by rotation

This file collects three facts about who can read a margin.

**A fixed budget** (target T5). A width-`m` linear bottleneck `h = W x` reads `n` uncorrelated
features with variances `s i`. The best linear probe from `h` recovers feature `i` with
`R²_i = s i W_iᵀ M⁻¹ W_i`, where `W_i` is column `i` and `M = W diag(s) Wᵀ`. These shares always
sum to exactly `m`. Linear decodability is a budget: a margin that gains it takes it from
someone else.

**A legibility threshold, peak, and decay** (target T5a). A learner reads a margin of size `x`
with chance `x / (x + ρ_L)`. A corrector catches it with chance `κ x / (x + ρ_C)`. The margin
survives with `S(x) = x/(x + ρ_L) · (1 - κ x/(x + ρ_C))`. As `x → ∞`, survival tends to `1 - κ`
(`tendsto_survival_atTop`). Some finite margin beats `1 - κ` exactly when `κ ρ_C > (1 - κ) ρ_L`
(`legibilityWindow_iff`), in which case `{x > 0 | S(x) > 1 - κ}` is the unbounded ray `(x₀, ∞)`
(`survival_gt_iff_ray`), while `S(x)` strictly increases on `(0, x*]`
(`survival_strictMono_before_peak`), attains a unique global maximum at
`x* = x₀ + √((x₀ + ρ_L)(x₀ + ρ_C)) > x₀` (`survivalPeak_gt_threshold`, `survival_le_peak`,
`survival_lt_peak`), and strictly decreases back toward `1 - κ` on `[x*, ∞)`
(`survival_strictAnti_past_peak`). Visibility past `x*` costs survival.

**Isotropy by rotation** (target T5b). Rotate a record `x ∈ ℝ²` by each of `q ≥ 3` equally spaced
angles. The average outer product is `(|x|²/2) I`. So the device hides direction from observers of
second moments only. They learn the size of the record and nothing about its direction. The size
still leaks membership. Higher moments still leak direction: at `q = 4` the average fourth power of
the first coordinate is `1/2` for `x = e₀` and `1/4` for `x = (e₀ + e₁)/√2` (a direct computation,
not formalized here).

## Main declarations

* `decodability`, `sum_decodability`: the budget (T5).
* `survival`, `survival_sub_eq`, `legibilityWindow_iff`, `survival_gt_iff_ray`,
  `tendsto_survival_atTop`, `survivalPeak`, `survivalPeak_gt_threshold`, `survival_le_peak`,
  `survival_lt_peak`, `survival_strictMono_before_peak`, `survival_strictAnti_past_peak` (T5a).
* `rot`, `rotationAverage_isotropic`: isotropy by rotation (T5b). The old name
  `rotationAverage_eq` is a deprecated alias.
-/

namespace LeanInterp.QueerSpectral

open Matrix Finset Real

/-! ### A fixed budget of linear decodability -/

/-- **The linear decodability** of feature `i` through the bottleneck `W` when the features are
uncorrelated with variances `s`: `R²_i = s i W_iᵀ M⁻¹ W_i` with `M = W diag(s) Wᵀ`. -/
noncomputable def decodability {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  s i * ((fun j => W j i) ⬝ᵥ (W * diagonal s * Wᵀ)⁻¹ *ᵥ fun j => W j i)

/-- **The budget is exactly the width** (target T5). If `M = W diag(s) Wᵀ` is invertible, the
decodabilities of all features sum to `m`. The proof is a trace: the sum is
`tr (M⁻¹ W diag(s) Wᵀ) = tr I_m`. The variances need not be positive. -/
theorem sum_decodability {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ)
    (hM : IsUnit (W * diagonal s * Wᵀ).det) : ∑ i, decodability W s i = m := by
  set M := W * diagonal s * Wᵀ
  have hdiag : ∀ i, decodability W s i = (Wᵀ * M⁻¹ * W * diagonal s) i i := fun i => by
    rw [mul_diagonal, decodability, mul_comm]
    congr 1
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hdiag]
  change trace (Wᵀ * M⁻¹ * W * diagonal s) = m
  have h₁ : Wᵀ * M⁻¹ * W * diagonal s = Wᵀ * (M⁻¹ * W * diagonal s) := by
    simp only [Matrix.mul_assoc]
  have h₂ : M⁻¹ * W * diagonal s * Wᵀ = M⁻¹ * M := by
    simp only [M, Matrix.mul_assoc]
  rw [h₁, trace_mul_comm, h₂, nonsing_inv_mul _ hM, trace_one, Fintype.card_fin]

/-- One neuron reading two features with weights `(1, 1)`. -/
def pairNeuron : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

/-- Sanity for T5: one neuron reading two unit-variance features with weights `(1, 1)`. The
matrix `M = 2` is invertible, and each feature gets decodability `1/2`. -/
theorem decodability_example :
    IsUnit (pairNeuron * diagonal (fun _ : Fin 2 => (1 : ℝ)) * pairNeuronᵀ).det ∧
      decodability pairNeuron (fun _ : Fin 2 => (1 : ℝ)) 0 = 1 / 2 := by
  have hM : pairNeuron * diagonal (fun _ : Fin 2 => (1 : ℝ)) * pairNeuronᵀ =
      (!![2] : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [pairNeuron, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hinv : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp
  refine ⟨by rw [hM]; simp, ?_⟩
  rw [decodability, hM, hinv]
  simp [pairNeuron, dotProduct, mulVec]

/-! ### The legibility window -/

/-- **The survival of a margin of size `x`**: the learner reads it with chance `x / (x + ρ_L)`,
and the corrector, which acts with strength `κ`, catches it with chance `κ x / (x + ρ_C)`. -/
noncomputable def survival (κ ρL ρC x : ℝ) : ℝ := x / (x + ρL) * (1 - κ * x / (x + ρC))

/-- **The gap to the large-margin limit**:
`S(x) - (1 - κ) = (x (κ ρ_C - (1 - κ) ρ_L) - (1 - κ) ρ_L ρ_C) / ((x + ρ_L)(x + ρ_C))`. -/
theorem survival_sub_eq {κ ρL ρC x : ℝ} (hL : 0 < x + ρL) (hC : 0 < x + ρC) :
    survival κ ρL ρC x - (1 - κ) =
      (x * (κ * ρC - (1 - κ) * ρL) - (1 - κ) * ρL * ρC) / ((x + ρL) * (x + ρC)) := by
  rw [survival]
  field_simp
  ring

/-- **The legibility window** (target T5a). For `κ < 1` and `ρ_L, ρ_C > 0`, some margin
`x > 0` survives strictly better than the large-margin limit `1 - κ` exactly when
`κ ρ_C > (1 - κ) ρ_L`. -/
theorem legibilityWindow_iff {κ ρL ρC : ℝ} (hκ : κ < 1) (hL : 0 < ρL) (hC : 0 < ρC) :
    (∃ x > 0, 1 - κ < survival κ ρL ρC x) ↔ (1 - κ) * ρL < κ * ρC := by
  have hk : 0 < (1 - κ) * ρL * ρC := by
    have := sub_pos.mpr hκ
    positivity
  constructor
  · rintro ⟨x, hx, hS⟩
    have hpos := sub_pos.mpr hS
    rw [survival_sub_eq (by linarith) (by linarith)] at hpos
    have hnum := (div_pos_iff_of_pos_right (by positivity)).mp hpos
    by_contra hle
    have : x * (κ * ρC - (1 - κ) * ρL) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith [not_lt.mp hle])
    linarith
  · intro h
    set g := κ * ρC - (1 - κ) * ρL
    have hg : 0 < g := by simp only [g]; linarith
    refine ⟨((1 - κ) * ρL * ρC + 1) / g, div_pos (by linarith) hg, ?_⟩
    set x := ((1 - κ) * ρL * ρC + 1) / g
    have hx : 0 < x := div_pos (by linarith) hg
    have hxg : x * g = (1 - κ) * ρL * ρC + 1 := div_mul_cancel₀ _ hg.ne'
    have hgap := survival_sub_eq (κ := κ) (by linarith : 0 < x + ρL) (by linarith : 0 < x + ρC)
    have : 0 < survival κ ρL ρC x - (1 - κ) := by
      rw [hgap]
      refine div_pos ?_ (by positivity)
      linarith
    linarith

/-- **The super-threshold region is an unbounded ray.** When `ρ_L, ρ_C > 0` and
`(1 - κ) ρ_L < κ ρ_C`, a margin `x > 0` beats the large-margin limit `1 - κ` exactly when
`x > (1 - κ) ρ_L ρ_C / (κ ρ_C - (1 - κ) ρ_L)`. -/
theorem survival_gt_iff_ray {κ ρL ρC x : ℝ} (hL : 0 < ρL) (hC : 0 < ρC)
    (hwin : (1 - κ) * ρL < κ * ρC) (hx : 0 < x) :
    1 - κ < survival κ ρL ρC x ↔
      (1 - κ) * ρL * ρC / (κ * ρC - (1 - κ) * ρL) < x := by
  have hg : 0 < κ * ρC - (1 - κ) * ρL := sub_pos.mpr hwin
  have hden : 0 < (x + ρL) * (x + ρC) := by positivity
  rw [← sub_pos, survival_sub_eq (by linarith) (by linarith), div_pos_iff_of_pos_right hden,
    sub_pos, div_lt_iff₀ hg]

/-- **Large-margin limit of survival**: as `x → ∞`, `survival κ ρL ρC x → 1 - κ`. -/
theorem tendsto_survival_atTop (κ ρL ρC : ℝ) :
    Filter.Tendsto (survival κ ρL ρC) Filter.atTop (nhds (1 - κ)) := by
  have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hL : Filter.Tendsto (fun x : ℝ => 1 / (1 + ρL * x⁻¹)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 + ρL * x⁻¹) Filter.atTop (nhds 1) := by
      simpa using (hinv.const_mul ρL).const_add 1
    have h2 : Filter.Tendsto (fun x : ℝ => (1 : ℝ) / (1 + ρL * x⁻¹)) Filter.atTop (nhds (1 / 1)) :=
      tendsto_const_nhds.div h1 one_ne_zero
    simpa using h2
  have hC : Filter.Tendsto (fun x : ℝ => 1 - κ / (1 + ρC * x⁻¹)) Filter.atTop (nhds (1 - κ)) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 + ρC * x⁻¹) Filter.atTop (nhds 1) := by
      simpa using (hinv.const_mul ρC).const_add 1
    have h2 : Filter.Tendsto (fun x : ℝ => κ / (1 + ρC * x⁻¹)) Filter.atTop (nhds (κ / 1)) :=
      tendsto_const_nhds.div h1 one_ne_zero
    have h3 : Filter.Tendsto (fun x : ℝ => 1 - κ / (1 + ρC * x⁻¹)) Filter.atTop
        (nhds (1 - κ / 1)) := tendsto_const_nhds.sub h2
    simpa using h3
  have hprod : Filter.Tendsto
      (fun x : ℝ => 1 / (1 + ρL * x⁻¹) * (1 - κ / (1 + ρC * x⁻¹))) Filter.atTop (nhds (1 - κ)) := by
    simpa using hL.mul hC
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 (max (-ρL) (-ρC)))] with x hx
  have hx0 : x ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hx).ne'
  have hxL : x + ρL ≠ 0 := by
    have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx; linarith
  have hxC : x + ρC ≠ 0 := by
    have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx; linarith
  have h1L : 1 + ρL * x⁻¹ ≠ 0 := by
    have : 1 + ρL * x⁻¹ = (x + ρL) / x := by field_simp
    rw [this]; exact div_ne_zero hxL hx0
  have h1C : 1 + ρC * x⁻¹ ≠ 0 := by
    have : 1 + ρC * x⁻¹ = (x + ρC) / x := by field_simp
    rw [this]; exact div_ne_zero hxC hx0
  unfold survival
  field_simp

/-- The finite optimal margin size `x* = x₀ + √((x₀ + ρ_L)(x₀ + ρ_C))`, where
`x₀ = (1 - κ) ρ_L ρ_C / (κ ρ_C - (1 - κ) ρ_L)` is the threshold ray endpoint. -/
noncomputable def survivalPeak (κ ρL ρC : ℝ) : ℝ :=
  let x0 := (1 - κ) * ρL * ρC / (κ * ρC - (1 - κ) * ρL)
  x0 + Real.sqrt ((x0 + ρL) * (x0 + ρC))

/-- **Exact difference identity above the threshold ray**: writing `x₀ = (1 - κ)ρ_Lρ_C / g`,
`A = x₀ + ρ_L`, `B = x₀ + ρ_C`, for every `x > 0` we have
`S(x) - (1 - κ) = g (x - x₀) / ((x + ρ_L)(x + ρ_C))`. -/
private theorem survival_sub_eq_x0 {κ ρL ρC x : ℝ} (hL : 0 < x + ρL) (hC : 0 < x + ρC)
    (hg : κ * ρC - (1 - κ) * ρL ≠ 0) :
    let x0 := (1 - κ) * ρL * ρC / (κ * ρC - (1 - κ) * ρL)
    survival κ ρL ρC x - (1 - κ) =
      (κ * ρC - (1 - κ) * ρL) * (x - x0) / ((x + ρL) * (x + ρC)) := by
  dsimp only
  rw [survival_sub_eq hL hC]
  congr 1
  field_simp

/-- **Global finite peak of survival.** In the window `(1 - κ) ρ_L < κ ρ_C` (`κ < 1`,
`ρ_L, ρ_C > 0`), `survivalPeak κ ρL ρC` maximizes `survival κ ρL ρC` over all `x > 0`. For strict
uniqueness (allowing `κ ≤ 1`) and strict monotonicity up to the peak, see `survival_lt_peak` and
`survival_strictMono_before_peak`. -/
theorem survival_le_peak {κ ρL ρC : ℝ} (hκ : κ < 1) (hL : 0 < ρL) (hC : 0 < ρC)
    (hwin : (1 - κ) * ρL < κ * ρC) {x : ℝ} (hx : 0 < x) :
    survival κ ρL ρC x ≤ survival κ ρL ρC (survivalPeak κ ρL ρC) := by
  set g := κ * ρC - (1 - κ) * ρL
  have hg : 0 < g := sub_pos.mpr hwin
  set x0 := (1 - κ) * ρL * ρC / g
  have hx0 : 0 < x0 := div_pos (mul_pos (mul_pos (sub_pos.mpr hκ) hL) hC) hg
  set A := x0 + ρL
  set B := x0 + ρC
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  set tStar := Real.sqrt (A * B)
  have htStar : 0 < tStar := Real.sqrt_pos.mpr (mul_pos hA hB)
  have hpeak_eq : survivalPeak κ ρL ρC = x0 + tStar := rfl
  have hpeak_pos : 0 < x0 + tStar := by linarith
  have hpeak_gt : 1 - κ < survival κ ρL ρC (x0 + tStar) :=
    (survival_gt_iff_ray hL hC hwin hpeak_pos).mpr (by linarith)
  by_cases hgt : x0 < x
  · set t := x - x0
    have ht : 0 < t := sub_pos.mpr hgt
    have hx_eq : x = x0 + t := by ring
    rw [hpeak_eq, ← sub_le_sub_iff_right (1 - κ),
      survival_sub_eq_x0 (by linarith) (by linarith) hg.ne',
      survival_sub_eq_x0 (by linarith) (by linarith) hg.ne']
    have hdenom1 : (x + ρL) * (x + ρC) = (t + A) * (t + B) := by
      simp only [t, A, B]; ring
    have hdenom2 : (x0 + tStar + ρL) * (x0 + tStar + ρC) = (tStar + A) * (tStar + B) := by
      simp only [A, B]; ring
    rw [hdenom1, hdenom2]
    have hsub1 : x - x0 = t := rfl
    have hsub2 : x0 + tStar - x0 = tStar := by ring
    rw [hsub1, hsub2]
    have hpos1 : 0 < (t + A) * (t + B) := by positivity
    have hpos2 : 0 < (tStar + A) * (tStar + B) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hsq : tStar ^ 2 = A * B := Real.sq_sqrt (mul_pos hA hB).le
    have hdiff : g * tStar * ((t + A) * (t + B)) - g * t * ((tStar + A) * (tStar + B)) =
        g * tStar * (t - tStar) ^ 2 := by
      calc
        g * tStar * ((t + A) * (t + B)) - g * t * ((tStar + A) * (tStar + B)) =
            g * (t - tStar) * (t * tStar - A * B) := by ring
        _ = g * (t - tStar) * (t * tStar - tStar ^ 2) := by rw [← hsq]
        _ = g * tStar * (t - tStar) ^ 2 := by ring
    have hnonneg : 0 ≤ g * tStar * (t - tStar) ^ 2 := by positivity
    linarith
  · have hle : survival κ ρL ρC x ≤ 1 - κ := by
      by_contra hlt
      exact hgt ((survival_gt_iff_ray hL hC hwin hx).mp (not_le.mp hlt))
    rw [hpeak_eq]
    linarith [hpeak_gt]

/-- **Strict decay past the peak**: for `x* ≤ x₁ < x₂`, survival strictly decreases:
`survival κ ρL ρC x₂ < survival κ ρL ρC x₁`. Combined with `tendsto_survival_atTop`, visibility
past `x*` strictly costs survival and decays back toward `1 - κ` from above. -/
theorem survival_strictAnti_past_peak {κ ρL ρC : ℝ} (hκ : κ < 1) (hL : 0 < ρL) (hC : 0 < ρC)
    (hwin : (1 - κ) * ρL < κ * ρC) {x₁ x₂ : ℝ} (h1 : survivalPeak κ ρL ρC ≤ x₁)
    (h12 : x₁ < x₂) : survival κ ρL ρC x₂ < survival κ ρL ρC x₁ := by
  set g := κ * ρC - (1 - κ) * ρL
  have hg : 0 < g := sub_pos.mpr hwin
  set x0 := (1 - κ) * ρL * ρC / g
  have hx0 : 0 < x0 := div_pos (mul_pos (mul_pos (sub_pos.mpr hκ) hL) hC) hg
  set A := x0 + ρL
  set B := x0 + ρC
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  set tStar := Real.sqrt (A * B)
  have htStar : 0 < tStar := Real.sqrt_pos.mpr (mul_pos hA hB)
  set t1 := x₁ - x0
  set t2 := x₂ - x0
  have ht1 : tStar ≤ t1 := by change x0 + tStar ≤ x₁ at h1; linarith
  have ht12 : t1 < t2 := by linarith
  have ht1pos : 0 < t1 := lt_of_lt_of_le htStar ht1
  have ht2pos : 0 < t2 := lt_trans ht1pos ht12
  rw [← sub_lt_sub_iff_right (1 - κ),
    survival_sub_eq_x0 (by linarith) (by linarith) hg.ne',
    survival_sub_eq_x0 (by linarith) (by linarith) hg.ne']
  have hd1 : (x₁ + ρL) * (x₁ + ρC) = (t1 + A) * (t1 + B) := by simp only [t1, A, B]; ring
  have hd2 : (x₂ + ρL) * (x₂ + ρC) = (t2 + A) * (t2 + B) := by simp only [t2, A, B]; ring
  rw [hd1, hd2]
  have hpos1 : 0 < (t1 + A) * (t1 + B) := by positivity
  have hpos2 : 0 < (t2 + A) * (t2 + B) := by positivity
  rw [div_lt_div_iff₀ hpos2 hpos1]
  have hsq : tStar ^ 2 = A * B := Real.sq_sqrt (mul_pos hA hB).le
  have hAB_lt : A * B < t1 * t2 := by nlinarith
  have hdiff : g * t1 * ((t2 + A) * (t2 + B)) - g * t2 * ((t1 + A) * (t1 + B)) =
      g * (t2 - t1) * (t1 * t2 - A * B) := by ring
  have hpos : 0 < g * (t2 - t1) * (t1 * t2 - A * B) := by positivity
  linarith

/-- **The peak strictly exceeds the threshold `x₀` (and `0`)**, valid for all `κ ≤ 1` in the window
`(1 - κ) ρ_L < κ ρ_C`. -/
theorem survivalPeak_gt_threshold {κ ρL ρC : ℝ} (hκ : κ ≤ 1) (hL : 0 < ρL) (hC : 0 < ρC)
    (hwin : (1 - κ) * ρL < κ * ρC) :
    (1 - κ) * ρL * ρC / (κ * ρC - (1 - κ) * ρL) < survivalPeak κ ρL ρC ∧
      0 < survivalPeak κ ρL ρC := by
  set g := κ * ρC - (1 - κ) * ρL
  have hg : 0 < g := sub_pos.mpr hwin
  set x0 := (1 - κ) * ρL * ρC / g
  have hx0 : 0 ≤ x0 := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hκ) hL.le) hC.le) hg.le
  have hA : 0 < x0 + ρL := by linarith
  have hB : 0 < x0 + ρC := by linarith
  have hsqrt : 0 < Real.sqrt ((x0 + ρL) * (x0 + ρC)) := Real.sqrt_pos.mpr (mul_pos hA hB)
  change x0 < x0 + Real.sqrt ((x0 + ρL) * (x0 + ρC)) ∧ 0 < x0 + Real.sqrt ((x0 + ρL) * (x0 + ρC))
  exact ⟨by linarith, by linarith⟩

/-- **Strict uniqueness of the finite peak** (valid for `κ ≤ 1`): every `x > 0` with
`x ≠ survivalPeak κ ρL ρC` achieves strictly lower survival than `survivalPeak κ ρL ρC`. -/
theorem survival_lt_peak {κ ρL ρC : ℝ} (hκ : κ ≤ 1) (hL : 0 < ρL) (hC : 0 < ρC)
    (hwin : (1 - κ) * ρL < κ * ρC) {x : ℝ} (hx : 0 < x) (hne : x ≠ survivalPeak κ ρL ρC) :
    survival κ ρL ρC x < survival κ ρL ρC (survivalPeak κ ρL ρC) := by
  set g := κ * ρC - (1 - κ) * ρL
  have hg : 0 < g := sub_pos.mpr hwin
  set x0 := (1 - κ) * ρL * ρC / g
  have hx0 : 0 ≤ x0 := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hκ) hL.le) hC.le) hg.le
  set A := x0 + ρL
  set B := x0 + ρC
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  set tStar := Real.sqrt (A * B)
  have htStar : 0 < tStar := Real.sqrt_pos.mpr (mul_pos hA hB)
  have hpeak_eq : survivalPeak κ ρL ρC = x0 + tStar := rfl
  have hpeak_pos : 0 < x0 + tStar := by linarith
  have hpeak_gt : 1 - κ < survival κ ρL ρC (x0 + tStar) :=
    (survival_gt_iff_ray hL hC hwin hpeak_pos).mpr (by linarith)
  by_cases hgt : x0 < x
  · set t := x - x0
    have ht : 0 < t := sub_pos.mpr hgt
    have ht_ne : t ≠ tStar := fun h => hne (by rw [hpeak_eq]; linarith)
    rw [hpeak_eq, ← sub_lt_sub_iff_right (1 - κ),
      survival_sub_eq_x0 (by linarith) (by linarith) hg.ne',
      survival_sub_eq_x0 (by linarith) (by linarith) hg.ne']
    have hdenom1 : (x + ρL) * (x + ρC) = (t + A) * (t + B) := by simp only [t, A, B]; ring
    have hdenom2 : (x0 + tStar + ρL) * (x0 + tStar + ρC) = (tStar + A) * (tStar + B) := by
      simp only [A, B]; ring
    rw [hdenom1, hdenom2]
    have hsub1 : x - x0 = t := rfl
    have hsub2 : x0 + tStar - x0 = tStar := by ring
    rw [hsub1, hsub2]
    have hpos1 : 0 < (t + A) * (t + B) := by positivity
    have hpos2 : 0 < (tStar + A) * (tStar + B) := by positivity
    rw [div_lt_div_iff₀ hpos1 hpos2]
    have hsq : tStar ^ 2 = A * B := Real.sq_sqrt (mul_pos hA hB).le
    have hdiff : g * tStar * ((t + A) * (t + B)) - g * t * ((tStar + A) * (tStar + B)) =
        g * tStar * (t - tStar) ^ 2 := by
      calc g * tStar * ((t + A) * (t + B)) - g * t * ((tStar + A) * (tStar + B))
          = g * (t - tStar) * (t * tStar - A * B) := by ring
        _ = g * (t - tStar) * (t * tStar - tStar ^ 2) := by rw [← hsq]
        _ = g * tStar * (t - tStar) ^ 2 := by ring
    have hsq_pos : 0 < (t - tStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne)
    have hpos : 0 < g * tStar * (t - tStar) ^ 2 := by positivity
    linarith
  · have hle : survival κ ρL ρC x ≤ 1 - κ := by
      by_contra hlt
      exact hgt ((survival_gt_iff_ray hL hC hwin hx).mp (not_le.mp hlt))
    rw [hpeak_eq]
    linarith [hpeak_gt]

/-- **Strict increase up to the peak** (valid for `κ ≤ 1`): `survival κ ρL ρC` is strictly
increasing on `(0, survivalPeak κ ρL ρC]`. -/
theorem survival_strictMono_before_peak {κ ρL ρC : ℝ} (hκ : κ ≤ 1) (hL : 0 < ρL) (hC : 0 < ρC)
    (hwin : (1 - κ) * ρL < κ * ρC) :
    StrictMonoOn (survival κ ρL ρC) (Set.Ioc 0 (survivalPeak κ ρL ρC)) := by
  intro x₁ hx₁ x₂ hx₂ h12
  set g := κ * ρC - (1 - κ) * ρL
  have hg : 0 < g := sub_pos.mpr hwin
  set x0 := (1 - κ) * ρL * ρC / g
  have hx0 : 0 ≤ x0 := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hκ) hL.le) hC.le) hg.le
  set A := x0 + ρL
  set B := x0 + ρC
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  set tStar := Real.sqrt (A * B)
  have htStar : 0 < tStar := Real.sqrt_pos.mpr (mul_pos hA hB)
  set t1 := x₁ - x0
  set t2 := x₂ - x0
  have ht12 : t1 < t2 := by linarith
  have ht2_le : t2 ≤ tStar := by
    have : x₂ ≤ x0 + tStar := hx₂.2
    linarith
  rw [← sub_lt_sub_iff_right (1 - κ),
    survival_sub_eq_x0 (by linarith [hx₁.1]) (by linarith [hx₁.1]) hg.ne',
    survival_sub_eq_x0 (by linarith [hx₂.1]) (by linarith [hx₂.1]) hg.ne']
  have hd1 : (x₁ + ρL) * (x₁ + ρC) = (t1 + A) * (t1 + B) := by simp only [t1, A, B]; ring
  have hd2 : (x₂ + ρL) * (x₂ + ρC) = (t2 + A) * (t2 + B) := by simp only [t2, A, B]; ring
  have hpos1 : 0 < (x₁ + ρL) * (x₁ + ρC) := mul_pos (by linarith [hx₁.1]) (by linarith [hx₁.1])
  have hpos2 : 0 < (x₂ + ρL) * (x₂ + ρC) := mul_pos (by linarith [hx₂.1]) (by linarith [hx₂.1])
  rw [hd1] at hpos1 ⊢
  rw [hd2] at hpos2 ⊢
  rw [div_lt_div_iff₀ hpos1 hpos2]
  have hsq : tStar ^ 2 = A * B := Real.sq_sqrt (mul_pos hA hB).le
  have ht1t2_lt : t1 * t2 < A * B := by
    rcases le_or_gt t2 0 with ht2le | ht2pos
    · have ht1_gt : -x0 < t1 := by linarith [hx₁.1]
      have hnt2 : 0 ≤ -t2 := by linarith
      have hnt1 : -t1 < x0 := by linarith
      have hprod : t1 * t2 ≤ x0 ^ 2 := by
        have : (-t1) * (-t2) ≤ x0 * x0 := by nlinarith
        linarith
      have hx0AB : x0 ^ 2 < A * B := by
        have : A * B = x0 ^ 2 + x0 * (ρL + ρC) + ρL * ρC := by simp only [A, B]; ring
        nlinarith
      linarith
    · rcases le_or_gt t1 0 with ht1le | ht1pos
      · have : t1 * t2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht1le ht2pos.le
        have : 0 < A * B := mul_pos hA hB
        linarith
      · nlinarith
  have hdiff : g * t2 * ((t1 + A) * (t1 + B)) - g * t1 * ((t2 + A) * (t2 + B)) =
      g * (t2 - t1) * (A * B - t1 * t2) := by ring
  have hpos : 0 < g * (t2 - t1) * (A * B - t1 * t2) := by positivity
  linarith

/-- Sanity for T5a: `κ = 1/2`, `ρ_L = 1`, `ρ_C = 4` lie in the window, `x₀ = 4/3`, and the margin
`x = 2` survives with chance `5/9 > 1/2`, while `x = 10 > x*` decays below `x = 4`. -/
theorem legibilityWindow_example :
    (1 - 1 / 2 : ℝ) * 1 < 1 / 2 * 4 ∧ survival (1 / 2) 1 4 2 = 5 / 9 ∧
      survival (1 / 2) 1 4 10 < survival (1 / 2) 1 4 4 ∧
      1 / 2 < survival (1 / 2) 1 4 10 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> (simp only [survival]; norm_num)

/-! ### Isotropy by rotation -/

/-- **The rotation of the plane** by the angle `θ`. -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

/-- For `q ≥ 3`, the double angles of `q` equally spaced directions cancel:
`∑_{j<q} cos (4πj/q) = 0` and `∑_{j<q} sin (4πj/q) = 0`. -/
theorem sum_cos_sin_double {q : ℕ} (hq : 3 ≤ q) :
    ∑ j ∈ range q, cos (2 * (2 * π * j / q)) = 0 ∧
      ∑ j ∈ range q, sin (2 * (2 * π * j / q)) = 0 := by
  have hq0 : q ≠ 0 := by omega
  set ζ := Complex.exp (2 * π * Complex.I / q)
  have hprim : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq0
  have hne : ζ ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd two_pos ((hprim.pow_eq_one_iff_dvd 2).mp h)
    omega
  have hsum : ∑ j ∈ range q, (ζ ^ 2) ^ j = 0 := by
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self,
      zero_div]
  have hterm : ∀ j : ℕ, (ζ ^ 2) ^ j =
      (cos (2 * (2 * π * j / q)) : ℂ) + (sin (2 * (2 * π * j / q)) : ℂ) * Complex.I :=
    fun j => by
      have h : ((2 * j : ℕ) : ℂ) * (2 * π * Complex.I / q) =
          ((2 * (2 * π * j / q) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [← pow_mul, ← Complex.exp_natCast_mul, h, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
  simp only [hterm] at hsum
  constructor
  · have h := congrArg Complex.re hsum
    simpa only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one, zero_mul,
      add_zero, Complex.zero_re] using h
  · have h := congrArg Complex.im hsum
    simpa only [Complex.im_sum, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, zero_mul, zero_add,
      add_zero, Complex.zero_im] using h

/-- **Isotropy by rotation** (target T5b). For `q ≥ 3` and any `x ∈ ℝ²`, averaging the outer
product of `x` over the `q` rotations by `2πj/q` gives `(|x|²/2) I`. The second moments keep the
size of the record and lose its direction. This hides direction from second-moment observers only:
the size survives, and higher moments of the rotated records still depend on the direction. -/
theorem rotationAverage_isotropic {q : ℕ} (hq : 3 ≤ q) (x : Fin 2 → ℝ) :
    (1 / (q : ℝ)) • ∑ j ∈ range q,
        vecMulVec (rot (2 * π * j / q) *ᵥ x) (rot (2 * π * j / q) *ᵥ x) =
      ((x 0 ^ 2 + x 1 ^ 2) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨hcos, hsin⟩ := sum_cos_sin_double hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  -- Each entry is a constant plus multiples of `cos 2θ` and `sin 2θ`.
  have hcs : ∀ θ : ℝ, cos θ ^ 2 = (1 + cos (2 * θ)) / 2 ∧ sin θ ^ 2 = (1 - cos (2 * θ)) / 2 ∧
      sin θ * cos θ = sin (2 * θ) / 2 := fun θ => by
    refine ⟨by rw [cos_sq θ]; ring, by rw [sin_sq, cos_sq θ]; ring, by rw [sin_two_mul]; ring⟩
  have hentry : ∀ θ : ℝ, vecMulVec (rot θ *ᵥ x) (rot θ *ᵥ x) =
      ((x 0 ^ 2 + x 1 ^ 2) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        cos (2 * θ) • !![(x 0 ^ 2 - x 1 ^ 2) / 2, x 0 * x 1; x 0 * x 1, (x 1 ^ 2 - x 0 ^ 2) / 2] +
        sin (2 * θ) • !![-(x 0 * x 1), (x 0 ^ 2 - x 1 ^ 2) / 2;
          (x 0 ^ 2 - x 1 ^ 2) / 2, x 0 * x 1] := fun θ => by
    obtain ⟨hc2, hs2, hsc⟩ := hcs θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rot, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, ite_true, ite_false, Fin.isValue,
        zero_ne_one, one_ne_zero, mul_one, mul_zero]
    · linear_combination (x 0 ^ 2) * hc2 + (x 1 ^ 2) * hs2 - 2 * (x 0 * x 1) * hsc
    · linear_combination (x 0 ^ 2 - x 1 ^ 2) * hsc + (x 0 * x 1) * hc2 - (x 0 * x 1) * hs2
    · linear_combination (x 0 ^ 2 - x 1 ^ 2) * hsc + (x 0 * x 1) * hc2 - (x 0 * x 1) * hs2
    · linear_combination (x 0 ^ 2) * hs2 + (x 1 ^ 2) * hc2 + 2 * (x 0 * x 1) * hsc
  rw [Finset.sum_congr rfl fun j _ => hentry _, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, hcos, hsin]
  simp only [zero_smul, add_zero, sum_const, card_range, nsmul_eq_mul, smul_smul]
  congr 1
  field_simp

/-- The name under which `rotationAverage_isotropic` first landed. -/
@[deprecated rotationAverage_isotropic (since := "2026-12-13")]
alias rotationAverage_eq := rotationAverage_isotropic

/-- Sanity for T5b: three rotations of the unit record `e₀` average to `(1/2) I`. -/
theorem rotationAverage_example :
    (1 / ((3 : ℕ) : ℝ)) • ∑ j ∈ range 3,
        vecMulVec (rot (2 * π * j / (3 : ℕ)) *ᵥ ![1, 0]) (rot (2 * π * j / (3 : ℕ)) *ᵥ ![1, 0]) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [rotationAverage_isotropic le_rfl]
  norm_num

end LeanInterp.QueerSpectral
