import LeanInterp.SpectralHomogenization.RefitSpectrum
import LeanInterp.QueerSpectral.Surround.Supply

/-!
# The supply-drift spectrum has one fixed point (merged model M2)

The order-`d` diversity `D_d(p)` is the chance that `d` draws from `p` are pairwise distinct
(`SpectralHomogenization.orderDiversity`). Refitting alone multiplies it by the refit eigenvalue
`λ_d = ∏_{j<d} (1 - j/M)` (`SpectralHomogenization.retrain_orderDiversity`). With fresh labels at
rate `u`, Design A's identity reads

  `E[D_d(p') | p] = λ_d ∑_{r ≤ d} C(d, r) (1 - u)^r u^{d-r} D_r(p)`.

Draw `d` times from the new archive. The draws hit `d` distinct carriers with chance `λ_d`. Each
carrier is fresh with chance `u`. The `r` carriers that are not fresh carry labels drawn from `p`,
pairwise distinct with chance `D_r(p)`. Since `D_0 = 1`, the map on `(D_1, …, D_K)` is affine. Its
linear part is lower triangular with diagonal `μ_d = λ_d (1 - u)^d`.

We prove the linear algebra (LT4). An affine map whose linear part is lower triangular, with no
diagonal entry equal to `1`, has exactly one fixed point (`triangular_affine_existsUnique`). For
`u ∈ (0, 1]` every `μ_d` with `d ≥ 1` lies below `1`, so the spectrum map has one fixed point
(`supplySpectrum_existsUnique`). The order-two row is the supply map of `Supply.lean` read through
draws with replacement (`supplySpectrum_order_two`).

The expectation identity itself is not formalized: it needs a chain with an unbounded label space.
At `u = 0` it is the library's `retrain_orderDiversity`.

## Main declarations

* `triangular_affine_existsUnique` (LT4).
* `supplySpectrumMatrix`, `supplySpectrumOffset`, `supplySpectrumMatrix_isLowerTriangular`,
  `supplySpectrumMatrix_diag`, `supplySpectrumMatrix_diag_lt_one`, `supplySpectrum_existsUnique`.
* `supplySpectrum_order_two`: the order-two row is conjugate to `supplyStep`.
* `spectrum_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

open Finset Matrix LeanInterp LeanInterp.SpectralHomogenization

/-! ### Lower-triangular affine maps -/

section Triangular

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `1 - L` is lower triangular when `L` is. -/
theorem isLowerTriangular_one_sub {L : Matrix ι ι ℝ} (hL : L.IsLowerTriangular) :
    (1 - L).IsLowerTriangular := fun i j hij => by
  have hne : i ≠ j := fun h => (lt_irrefl _) (h ▸ hij)
  rw [Matrix.sub_apply, one_apply_ne hne, hL hij, sub_zero]

omit [DecidableEq ι] in
/-- **A lower-triangular affine map has one fixed point** (LT4). Let `L` be lower triangular with
no diagonal entry equal to `1`. Then `x ↦ L x + b` has exactly one fixed point. The determinant of
`1 - L` is the product of the `1 - Lᵢᵢ`, so `1 - L` is invertible. -/
theorem triangular_affine_existsUnique {L : Matrix ι ι ℝ} (hL : L.IsLowerTriangular)
    (hdiag : ∀ i, L i i ≠ 1) (b : ι → ℝ) : ∃! x, L *ᵥ x + b = x := by
  classical
  set A : Matrix ι ι ℝ := 1 - L with hA
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, det_of_isLowerTriangular A (isLowerTriangular_one_sub hL),
      prod_ne_zero_iff]
    intro i _
    rw [hA, Matrix.sub_apply, one_apply_eq]
    exact sub_ne_zero.2 (hdiag i).symm
  have hfix : ∀ x, L *ᵥ x + b = x ↔ A *ᵥ x = b := fun x => by
    rw [hA, sub_mulVec, one_mulVec]
    exact ⟨fun h => sub_eq_of_eq_add' h.symm, fun h => (eq_add_of_sub_eq' h).symm⟩
  refine ⟨A⁻¹ *ᵥ b, (hfix _).2 ?_, fun y hy => ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  · rw [← (hfix y).1 hy, mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]

end Triangular

/-! ### The supply-drift spectrum -/

/-- **The linear part of the supply-drift map** on `(D_1, …, D_K)`. Row `i` is the order
`d = i + 1` and column `j` the order `r = j + 1`. The entry is `λ_d C(d, r) (1 - u)^r u^{d-r}`
for `r ≤ d`, and `0` above the diagonal. -/
noncomputable def supplySpectrumMatrix (M : ℕ) (u : ℝ) (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  fun i j => if j ≤ i then
    refitEigenvalue M (i + 1) * ((i + 1 : ℕ).choose (j + 1) : ℝ) * (1 - u) ^ (j + 1 : ℕ) *
      u ^ ((i : ℕ) - j)
  else 0

/-- **The constant part of the supply-drift map**: the term `r = 0`, which is `λ_d u^d D_0` with
`D_0 = 1`. -/
noncomputable def supplySpectrumOffset (M : ℕ) (u : ℝ) (K : ℕ) : Fin K → ℝ :=
  fun i => refitEigenvalue M (i + 1) * u ^ (i + 1 : ℕ)

/-- The linear part is lower triangular. -/
theorem supplySpectrumMatrix_isLowerTriangular (M : ℕ) (u : ℝ) (K : ℕ) :
    (supplySpectrumMatrix M u K).IsLowerTriangular := fun i j hij => by
  have hlt : i < j := hij
  simp only [supplySpectrumMatrix, not_le.2 hlt, ite_false]

/-- **The diagonal is `μ_d = λ_d (1 - u)^d`** with `d = i + 1`. -/
theorem supplySpectrumMatrix_diag (M : ℕ) (u : ℝ) {K : ℕ} (i : Fin K) :
    supplySpectrumMatrix M u K i i = refitEigenvalue M (i + 1) * (1 - u) ^ (i + 1 : ℕ) := by
  simp only [supplySpectrumMatrix, le_refl, ite_true, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero]

/-- **Every diagonal entry lies below `1`** for a positive sample size and a supply rate in
`(0, 1]`. Refitting gives `λ_d ≤ 1`. Supply gives `(1 - u)^d < 1` for `d ≥ 1`. -/
theorem supplySpectrumMatrix_diag_lt_one {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) {K : ℕ} (i : Fin K) : supplySpectrumMatrix M u K i i < 1 := by
  obtain ⟨hl0, hl1⟩ := refitEigenvalue_mem_Icc hM (i + 1)
  have hk0 : 0 ≤ (1 - u) ^ (i + 1 : ℕ) := pow_nonneg (by linarith) _
  have hk1 : (1 - u) ^ (i + 1 : ℕ) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  rw [supplySpectrumMatrix_diag]
  calc refitEigenvalue M (i + 1) * (1 - u) ^ (i + 1 : ℕ) ≤ 1 * (1 - u) ^ (i + 1 : ℕ) :=
        mul_le_mul_of_nonneg_right hl1 hk0
    _ < 1 := by rw [one_mul]; exact hk1

/-- **The supply-drift spectrum has exactly one fixed point** (M2, LT4). For `M ≥ 1` and
`u ∈ (0, 1]`, the affine map `D ↦ T D + b` on the orders `1, …, K` has a unique fixed point. -/
theorem supplySpectrum_existsUnique {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (K : ℕ) :
    ∃! x, supplySpectrumMatrix M u K *ᵥ x + supplySpectrumOffset M u K = x :=
  triangular_affine_existsUnique (supplySpectrumMatrix_isLowerTriangular M u K)
    (fun i => (supplySpectrumMatrix_diag_lt_one hM hu0 hu1 i).ne) _

/-! ### The order-two row is the supply map -/

/-- **The order-two row, read as homozygosity.** Take the orders `1` and `2`, with `D_1 = 1`.
Write the order-two diversity as `D_2 = 1 - F_draw`, where `F_draw` is the chance that two draws
with replacement agree. Write `F_draw = 1/M + (1 - 1/M) F`, where `F` is the chance that two
distinct carriers agree. Then the new `F_draw` is `1/M + (1 - 1/M) supplyStep M u F`. So M2 at
order two is M1, read through draws with replacement. -/
theorem supplySpectrum_order_two {M : ℕ} (hM : 0 < M) (u F : ℝ) :
    1 - (supplySpectrumMatrix M u 2 *ᵥ ![1, 1 - (1 / M + (1 - 1 / M) * F)] +
        supplySpectrumOffset M u 2) 1 =
      1 / M + (1 - 1 / M) * supplyStep M u F := by
  have hl1 : refitEigenvalue M 1 = 1 := by
    rw [refitEigenvalue_eq_prod hM]
    simp
  have hl2 := refitEigenvalue_two hM
  simp only [supplySpectrumMatrix, supplySpectrumOffset, mulVec, dotProduct, Fin.sum_univ_two,
    Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one, Fin.val_zero,
    Fin.zero_le, Fin.le_refl, ite_true]
  norm_num [hl2, supplyStep]
  ring

/-! ### Sanity check -/

/-- **Sanity check** (non-degenerate case). With `M = 3` samples, supply rate `u = 1/2` and the
orders `1, 2, 3`, the hypotheses hold and the diagonal is `1/2`, `1/6` and `1/36`: all strictly
between `0` and `1`, and distinct. -/
theorem spectrum_hypotheses :
    0 < (3 : ℕ) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      supplySpectrumMatrix 3 (1 / 2) 3 0 0 = 1 / 2 ∧
      supplySpectrumMatrix 3 (1 / 2) 3 1 1 = 1 / 6 ∧
      supplySpectrumMatrix 3 (1 / 2) 3 2 2 = 1 / 36 := by
  have h3 : (0 : ℕ) < 3 := by norm_num
  refine ⟨h3, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    rw [supplySpectrumMatrix_diag, refitEigenvalue_eq_prod h3] <;>
    simp [Finset.prod_range_succ] <;> norm_num

end LeanInterp.QueerSpectral.Surround
