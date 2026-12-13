import Mathlib

/-!
# Legibility: a fixed budget, a window, and isotropy by rotation

This file collects three facts about who can read a margin.

**A fixed budget** (target T5). A width-`m` linear bottleneck `h = W x` reads `n` uncorrelated
features with variances `s i`. The best linear probe from `h` recovers feature `i` with
`R²_i = s i W_iᵀ M⁻¹ W_i`, where `W_i` is column `i` and `M = W diag(s) Wᵀ`. These shares always
sum to exactly `m`. Linear decodability is a budget: a margin that gains it takes it from
someone else.

**A legibility window** (target T5a). A learner reads a margin of size `x` with chance
`x / (x + ρ_L)`. A corrector catches it with chance `κ x / (x + ρ_C)`. The margin survives with
`S(x) = x/(x + ρ_L) · (1 - κ x/(x + ρ_C))`. Large margins survive with chance close to `1 - κ`.
Some finite margin does strictly better exactly when `κ ρ_C > (1 - κ) ρ_L`: when the learner can
read what the corrector cannot yet see. Visibility past that window costs survival.

**Isotropy by rotation** (target T5b). Rotate a record `x ∈ ℝ²` by each of `q ≥ 3` equally spaced
angles. The average outer product is `(|x|²/2) I`. So the device hides direction from observers of
second moments only. They learn the size of the record and nothing about its direction. The size
still leaks membership. Higher moments still leak direction: at `q = 4` the average fourth power of
the first coordinate is `1/2` for `x = e₀` and `1/4` for `x = (e₀ + e₁)/√2` (a direct computation,
not formalized here).

## Main declarations

* `decodability`, `sum_decodability`: the budget (T5).
* `survival`, `survival_sub_eq`, `legibilityWindow_iff`: the window (T5a).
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

/-- **The legibility window** (target T5a). For `0 ≤ κ < 1` and `ρ_L, ρ_C > 0`, some margin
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

/-- Sanity for T5a: `κ = 1/2`, `ρ_L = 1`, `ρ_C = 4` lie in the window, and the margin `x = 2`
survives with chance `5/9 > 1/2`. -/
theorem legibilityWindow_example :
    (1 - 1 / 2 : ℝ) * 1 < 1 / 2 * 4 ∧ survival (1 / 2) 1 4 2 = 5 / 9 := by
  refine ⟨by norm_num, ?_⟩
  rw [survival]
  norm_num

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
