import Mathlib

/-!
# Two groups: the product of the eigenvalues is mass times distinctiveness

Two groups share a feature space `ℝ^d`. Group `1` has mass `w₁ ≥ 0` and direction `u`. Group `2`
has mass `w₂ ≥ 0` and direction `v`. Both directions are unit vectors and `c = ⟨u, v⟩` is their
overlap. The pooled second-moment matrix is `M = w₁ u uᵀ + w₂ v vᵀ`.

We show that `M` has the nonzero spectrum of the `2 × 2` Gram matrix

  `G = [[w₁, c √(w₁ w₂)], [c √(w₁ w₂), w₂]]`   (target T3).

So the two nonzero eigenvalues of `M` have sum `w₁ + w₂` and product `w₁ w₂ (1 - c²)`. The product
is mass times **distinctiveness** `1 - c²`, the squared size of the part of one direction that is
orthogonal to the other. Neither eigenvalue alone is mass times distinctiveness. At `w₁ = w₂ = 1`
and `c = 0.6` the eigenvalues are `1.6` and `0.4`, while `w₂ (1 - c²) = 0.64`. As `w₂ / w₁ → 0`
the smaller eigenvalue approaches `w₂ (1 - c²)`. That limit is not formalized here.

Groups with mutually orthogonal ranges do not interact at all: the spectrum of the mixture is the
union of the groups' own spectra (target T3a, two groups). We also record the eigenpairs and the
inverse of the overlap matrix `[[1, c], [c, 1]]` (T3b): reading both groups' coefficients at once
costs the variance factor `1 / (1 - c²)`. Finally a filter that scores a direction `u` by
`uᵀ Σ⁻¹ u` sees a group of mass `w a` along `u` only through `s / (1 + w a s)` (T3c, the
Sherman-Morrison identity).

## Main declarations

* `twoGroupMatrix`, `twoGroupGram`, `twoGroupFactor`: `M`, `G`, and the factor `A` with
  `M = A Aᵀ` and `G = Aᵀ A`.
* `twoGroup_charpoly`: `X² χ_M = X^d χ_G` (T3).
* `twoGroupGram_det`, `twoGroupGram_trace`, `twoGroupGram_charpoly`: product, sum, and the
  quadratic.
* `orthogonalMixture_charpoly`: orthogonal ranges give a product of characteristic polynomials
  (T3a, two groups). Open: `OrthogonalMixtureCharpoly`, any number of groups.
* `overlap_mulVec_plus`, `overlap_mulVec_minus`, `overlap_inv`, `dualReadout_variance`: T3b.
* `filterScore_rankOne`: the Sherman-Morrison score (T3c).
-/

namespace LeanInterp.QueerSpectral

open Matrix Polynomial

variable {d : ℕ}

/-! ### The two-group spectrum -/

/-- **The pooled second moment of two groups**: `M = w₁ u uᵀ + w₂ v vᵀ`. -/
def twoGroupMatrix (w₁ w₂ : ℝ) (u v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  w₁ • vecMulVec u u + w₂ • vecMulVec v v

/-- **The two-group Gram matrix** `G = [[w₁, c √(w₁ w₂)], [c √(w₁ w₂), w₂]]`, where `c` is the
overlap of the two directions. -/
noncomputable def twoGroupGram (w₁ w₂ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w₁, c * √(w₁ * w₂); c * √(w₁ * w₂), w₂]

/-- **The factor** `A` whose two columns are `√w₁ u` and `√w₂ v`. -/
noncomputable def twoGroupFactor (w₁ w₂ : ℝ) (u v : Fin d → ℝ) : Matrix (Fin d) (Fin 2) ℝ :=
  of fun i j => ![√w₁ * u i, √w₂ * v i] j

/-- `A Aᵀ = M`: the factor reproduces the pooled second moment. -/
theorem twoGroupFactor_mul_transpose {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (u v : Fin d → ℝ) :
    twoGroupFactor w₁ w₂ u v * (twoGroupFactor w₁ w₂ u v)ᵀ = twoGroupMatrix w₁ w₂ u v := by
  ext i k
  simp only [twoGroupFactor, twoGroupMatrix, Matrix.mul_apply, transpose_apply, of_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have h₁ := Real.mul_self_sqrt hw₁
  have h₂ := Real.mul_self_sqrt hw₂
  linear_combination (u i * u k) * h₁ + (v i * v k) * h₂

/-- `Aᵀ A = G`: for unit directions the factor's Gram matrix is the two-group Gram matrix. -/
theorem twoGroupFactor_transpose_mul {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {u v : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (twoGroupFactor w₁ w₂ u v)ᵀ * twoGroupFactor w₁ w₂ u v = twoGroupGram w₁ w₂ (u ⬝ᵥ v) := by
  have h₁ := Real.mul_self_sqrt hw₁
  have h₂ := Real.mul_self_sqrt hw₂
  have hs : √(w₁ * w₂) = √w₁ * √w₂ := Real.sqrt_mul hw₁ w₂
  have huu : ∑ i, u i * u i = 1 := hu
  have hvv : ∑ i, v i * v i = 1 := hv
  have huv : ∑ i, u i * v i = u ⬝ᵥ v := rfl
  have hvu : ∑ i, v i * u i = u ⬝ᵥ v := by rw [← huv]; simp only [mul_comm]
  have hsum : ∀ a b : ℝ, ∀ f g : Fin d → ℝ,
      ∑ i, a * f i * (b * g i) = (a * b) * ∑ i, f i * g i := fun a b f g => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  ext j l
  fin_cases j <;> fin_cases l <;>
  simp only [twoGroupFactor, twoGroupGram, Matrix.mul_apply, transpose_apply, of_apply, hs,
    Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hsum, h₁, h₂, huu, hvv, huv, hvu, mul_one, mul_comm (u ⬝ᵥ v),
    mul_comm √w₂ √w₁]

/-- **The two-group spectrum** (target T3). For unit directions `u`, `v` and masses
`w₁, w₂ ≥ 0`, the pooled matrix `M` and the Gram matrix `G` satisfy `X² χ_M = X^d χ_G`. So `M`
has the eigenvalues of `G` and `d - 2` more zeros. -/
theorem twoGroup_charpoly {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) {u v : Fin d → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    X ^ 2 * (twoGroupMatrix w₁ w₂ u v).charpoly =
      X ^ d * (twoGroupGram w₁ w₂ (u ⬝ᵥ v)).charpoly := by
  have h := charpoly_mul_comm' (twoGroupFactor w₁ w₂ u v) (twoGroupFactor w₁ w₂ u v)ᵀ
  rwa [twoGroupFactor_mul_transpose hw₁ hw₂, twoGroupFactor_transpose_mul hw₁ hw₂ hu hv,
    Fintype.card_fin, Fintype.card_fin] at h

/-- **Product of the eigenvalues**: `det G = w₁ w₂ (1 - c²)`, mass times distinctiveness. -/
theorem twoGroupGram_det {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (c : ℝ) :
    (twoGroupGram w₁ w₂ c).det = w₁ * w₂ * (1 - c ^ 2) := by
  rw [twoGroupGram, det_fin_two_of]
  have := Real.mul_self_sqrt (mul_nonneg hw₁ hw₂)
  linear_combination (-c ^ 2) * this

/-- **Sum of the eigenvalues**: `tr G = w₁ + w₂`. The overlap does not change the total mass. -/
theorem twoGroupGram_trace (w₁ w₂ c : ℝ) : (twoGroupGram w₁ w₂ c).trace = w₁ + w₂ := by
  simp [twoGroupGram, trace_fin_two]

/-- **The two nonzero eigenvalues** solve `λ² - (w₁ + w₂) λ + w₁ w₂ (1 - c²) = 0`. -/
theorem twoGroupGram_charpoly {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (c : ℝ) :
    (twoGroupGram w₁ w₂ c).charpoly =
      X ^ 2 - C (w₁ + w₂) * X + C (w₁ * w₂ * (1 - c ^ 2)) := by
  rw [charpoly_fin_two, twoGroupGram_trace, twoGroupGram_det hw₁ hw₂]

/-- Sanity for T3: in `ℝ²`, the axes `u = e₀` and `v = (e₀ + e₁)/√2` are unit vectors with
overlap `1/√2`, and the masses `w₁ = 3`, `w₂ = 1` are nonnegative, so `twoGroup_charpoly`
applies. Its Gram determinant is `3 · 1 · (1 - 1/2) = 3/2`. -/
theorem twoGroup_hypotheses :
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![1 / √2, 1 / √2]
    u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 1 / √2 ∧
      (twoGroupGram 3 1 (u ⬝ᵥ v)).det = 3 / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2' : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hv : ![1 / √2, 1 / √2] ⬝ᵥ ![1 / √2, (1 : ℝ) / √2] = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← sq, h2']
    norm_num
  have huv : ![(1 : ℝ), 0] ⬝ᵥ ![1 / √2, 1 / √2] = 1 / √2 := by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨by simp [dotProduct, Fin.sum_univ_two], hv, huv, ?_⟩
  rw [huv, twoGroupGram_det (by norm_num) (by norm_num), h2']
  norm_num

/-! ### Orthogonal groups do not interact -/

/-- **Orthogonal ranges give a product of spectra** (target T3a, two groups). Write the two groups'
second moments as `S₁ = A₁ A₁ᵀ` and `S₂ = A₂ A₂ᵀ`, with `r₁` and `r₂` columns. If the ranges are
orthogonal, `A₁ᵀ A₂ = 0`, then `X^{r₁ + r₂} χ_M = X^d χ(w₁ A₁ᵀ A₁) χ(w₂ A₂ᵀ A₂)` for
`M = w₁ S₁ + w₂ S₂`. Each group keeps its own nonzero eigenvalues, scaled by its mass. -/
theorem orthogonalMixture_charpoly {r₁ r₂ : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (A₁ : Matrix (Fin d) (Fin r₁) ℝ) (A₂ : Matrix (Fin d) (Fin r₂) ℝ) (horth : A₁ᵀ * A₂ = 0) :
    X ^ (r₁ + r₂) * (w₁ • (A₁ * A₁ᵀ) + w₂ • (A₂ * A₂ᵀ)).charpoly =
      X ^ d * ((w₁ • (A₁ᵀ * A₁)).charpoly * (w₂ • (A₂ᵀ * A₂)).charpoly) := by
  set B₁ := √w₁ • A₁
  set B₂ := √w₂ • A₂
  have h₁ : √w₁ * √w₁ = w₁ := Real.mul_self_sqrt hw₁
  have h₂ : √w₂ * √w₂ = w₂ := Real.mul_self_sqrt hw₂
  have hAAt : fromCols B₁ B₂ * (fromCols B₁ B₂)ᵀ = w₁ • (A₁ * A₁ᵀ) + w₂ • (A₂ * A₂ᵀ) := by
    rw [transpose_fromCols, fromCols_mul_fromRows]
    simp only [B₁, B₂, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h₁, h₂]
  have hAtA : (fromCols B₁ B₂)ᵀ * fromCols B₁ B₂ =
      fromBlocks (w₁ • (A₁ᵀ * A₁)) 0 ((√w₂ * √w₁) • (A₂ᵀ * A₁)) (w₂ • (A₂ᵀ * A₂)) := by
    rw [transpose_fromCols, fromRows_mul_fromCols]
    simp only [B₁, B₂, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h₁, h₂,
      horth, smul_zero, mul_comm √w₁ √w₂]
  have h := charpoly_mul_comm' (fromCols B₁ B₂) (fromCols B₁ B₂)ᵀ
  rwa [hAAt, hAtA, charpoly_fromBlocks_zero₁₂, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at h

/-- **Open: orthogonal mixtures of any number of groups** (target T3a in full). For `G` groups
with factors `A g` of `r g` columns, nonnegative masses, and mutually orthogonal ranges
(`(A g)ᵀ A h = 0` for `g ≠ h`), the pooled matrix `∑ w g A g (A g)ᵀ` satisfies
`X^{∑ r g} χ_M = X^d ∏ χ(w g (A g)ᵀ A g)`. The case `G = 2` is
`orthogonalMixture_charpoly`. The general case needs a block-diagonal characteristic polynomial
over a sigma type and is not formalized. -/
def OrthogonalMixtureCharpoly : Prop :=
  ∀ (d G : ℕ) (r : Fin G → ℕ) (w : Fin G → ℝ) (A : ∀ g, Matrix (Fin d) (Fin (r g)) ℝ),
    (∀ g, 0 ≤ w g) → (∀ g h, g ≠ h → (A g)ᵀ * A h = 0) →
      X ^ (∑ g, r g) * (∑ g, w g • (A g * (A g)ᵀ)).charpoly =
        X ^ d * ∏ g, (w g • ((A g)ᵀ * A g)).charpoly

/-! ### The overlap matrix and the dual readout -/

/-- **The overlap matrix** `[[1, c], [c, 1]]` of two unit directions with overlap `c`. -/
def overlapMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, c; c, 1]

/-- **The shared mode** (target T3b): `(1, 1)` is an eigenvector with eigenvalue `1 + c`. -/
theorem overlap_mulVec_plus (c : ℝ) : overlapMatrix c *ᵥ ![1, 1] = (1 + c) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [overlapMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **The difference mode** (target T3b): `(1, -1)` is an eigenvector with eigenvalue `1 - c`.
A large overlap leaves little room for the difference. -/
theorem overlap_mulVec_minus (c : ℝ) : overlapMatrix c *ᵥ ![1, -1] = (1 - c) • ![1, -1] := by
  ext i
  fin_cases i <;> simp [overlapMatrix, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **The inverse overlap matrix** (target T3b): for `c² ≠ 1` it is
`(1 / (1 - c²)) [[1, -c], [-c, 1]]`. -/
theorem overlap_inv {c : ℝ} (hc : c ^ 2 ≠ 1) :
    (overlapMatrix c)⁻¹ = (1 / (1 - c ^ 2)) • !![1, -c; -c, 1] := by
  have hc' : 1 - c ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [overlapMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- **The cost of the dual readout** (target T3b). Least squares on two directions with overlap
`c` and noise variance `σ²` estimates each coefficient with variance `σ² (G⁻¹)₀₀`. That is
`σ² / (1 - c²)`, which grows without bound as the directions align. -/
theorem dualReadout_variance {c : ℝ} (hc : c ^ 2 ≠ 1) (σ : ℝ) :
    σ ^ 2 * (overlapMatrix c)⁻¹ 0 0 = σ ^ 2 / (1 - c ^ 2) := by
  rw [overlap_inv hc]
  simp [div_eq_mul_inv]

/-- Sanity for T3b: the overlap `c = 1/2` meets `c² ≠ 1`, and the readout variance is `4σ²/3`. -/
theorem dualReadout_example (σ : ℝ) :
    σ ^ 2 * (overlapMatrix (1 / 2))⁻¹ 0 0 = 4 / 3 * σ ^ 2 := by
  rw [dualReadout_variance (by norm_num)]
  ring

/-! ### The filter score -/

/-- **A filter sees a group through a saturating score** (target T3c, Sherman-Morrison). Let
`Σ` be invertible and `s = uᵀ Σ⁻¹ u`. Adding a group of mass `k = w a` along `u` changes the score
to `uᵀ (Σ + k u uᵀ)⁻¹ u = s / (1 + k s)`, provided `1 + k s ≠ 0`. A filter that keeps text whose
score is high sees more mass along `u` as diminishing returns. -/
theorem filterScore_rankOne {d : ℕ} {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : IsUnit Sig.det)
    (u : Fin d → ℝ) (k : ℝ) (hk : 1 + k * (u ⬝ᵥ Sig⁻¹ *ᵥ u) ≠ 0) :
    u ⬝ᵥ (Sig + k • vecMulVec u u)⁻¹ *ᵥ u =
      (u ⬝ᵥ Sig⁻¹ *ᵥ u) / (1 + k * (u ⬝ᵥ Sig⁻¹ *ᵥ u)) := by
  set s := u ⬝ᵥ Sig⁻¹ *ᵥ u
  set M := Sig + k • vecMulVec u u
  set y := Sig⁻¹ *ᵥ u
  have hvec : vecMulVec u u *ᵥ y = s • u := by
    ext i
    simp only [vecMulVec_mulVec, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, s, y]
  have hMy : M *ᵥ y = (1 + k * s) • u := by
    rw [add_mulVec, mulVec_mulVec, mul_nonsing_inv _ hSig, one_mulVec, smul_mulVec, hvec,
      smul_smul, add_smul, one_smul]
  have hM : M = Sig + replicateCol Unit (k • u) * replicateRow Unit u := by
    rw [← vecMulVec_eq, smul_vecMulVec]
  have hentry : (1 + replicateRow Unit u * Sig⁻¹ * replicateCol Unit (k • u) :
      Matrix Unit Unit ℝ) () () = 1 + k * s := by
    rw [Matrix.add_apply, one_apply_eq, ← replicateRow_vecMul, replicateRow_mul_replicateCol_apply,
      dotProduct_smul, ← dotProduct_mulVec, smul_eq_mul]
  have hdet : IsUnit M.det := by
    rw [hM, det_add_replicateCol_mul_replicateRow (ι := Unit) hSig,
      det_unique (1 + replicateRow Unit u * Sig⁻¹ * replicateCol Unit (k • u))]
    exact hSig.mul (isUnit_iff_ne_zero.mpr (hentry ▸ hk))
  have hinv : M⁻¹ *ᵥ u = (1 + k * s)⁻¹ • y := by
    have h := congrArg (fun z => (1 + k * s)⁻¹ • M⁻¹ *ᵥ z) hMy
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul, smul_smul,
      inv_mul_cancel₀ hk, one_smul] at h
    exact h.symm
  rw [hinv, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]

end LeanInterp.QueerSpectral
