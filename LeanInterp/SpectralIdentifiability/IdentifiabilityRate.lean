import LeanInterp.SpectralIdentifiability.Identifiability

/-!
# The sample-size thresholds and the `M^{-1/2}` rate

Paper: Dhor and Chen, arXiv 2608.10172, Theorem 6.1 (equations (35), (36), (42), (51), (52)) and
Theorem 6.8 (equations (54), (56)).

**The threshold check.** Write `t = N + log(1/δ)` and `ε_M = c₃ L² √(t / M)` for the
concentration radius of Lemma 6.3. Theorem 6.1 needs two things of `M`: the radius must be at
most `η/2`, so that `Ĝ` stays invertible (condition (42) of Lemma 6.4), and the estimator error
`κ₀ (2/η)(1 + ‖A‖) ε_M` must be at most `Δ/2`, so that the matching lemma applies ((52)). The
paper states one threshold `M₀` (35) and checks only the second requirement. We show the
threshold `M₀ = 16 c₃² κ₀² L⁴ (1 + ‖A‖)² t / (η² Δ²)` gives both, because `κ₀ ≥ 1` and
`Δ ≤ 2 ‖A‖` (two distinct eigenvalues of size at most `‖A‖` are at most `2 ‖A‖` apart). The
last fact needs `N ≥ 2`: with a single eigenvalue the separation `Δ` is unconstrained.

For Theorem 6.8 the gap-free threshold `M₀^eig = 16 c₃² κ₀² L⁴ (1 + ‖A‖)² t / η²` (54) gives the
first requirement, which is all the Elsner–Bhatia lemma needs.

## Main declarations

* `separation_le_two_norm`: `Δ ≤ 2 ‖A‖` for `N ≥ 2`.
* `concentrationRadius`, `sampleThreshold`, `gapFreeThreshold`: `ε_M`, `M₀` (35), `M₀^eig` (54).
* `threshold_conditions`, `gapFreeThreshold_condition`: the threshold check.
* `spectral_identifiability`: Theorem 6.1 (i), conditional on Lemmas 6.3 and 6.5.
* `spectral_identifiability_gapFree`: Theorem 6.8, conditional on Lemmas 6.3 and 6.7.
* `close_hypotheses_nondegenerate`: a concrete case meeting the deterministic hypotheses.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {N : ℕ}

/-- **Distinct eigenvalues are at most `2 ‖A‖` apart** (used to check the threshold (35)). For
`N ≥ 2`, the separation `Δ` of Assumption 3 is at most `2 ‖A‖`. -/
theorem separation_le_two_norm (hN : 2 ≤ N) {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ}
    {Δ : ℝ} (hV : IsUnit V.det) (hA : A = V * diagonal a * V⁻¹) (hsep : IsSeparated a Δ) :
    Δ ≤ 2 * ‖A‖ := by
  have ha : IsEigenvalueTuple A a := hA ▸ isEigenvalueTuple_conj_diagonal hV a
  have hle : ∀ k, ‖a k‖ ≤ ‖A‖ := fun k => by
    obtain ⟨v, hv, hμ⟩ := exists_eigenvector_of_isRoot (ha.isRoot k)
    exact norm_le_of_eigenvalue hv hμ
  have hij : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
  calc Δ ≤ ‖a ⟨0, by omega⟩ - a ⟨1, by omega⟩‖ := hsep _ _ hij
    _ ≤ ‖a ⟨0, by omega⟩‖ + ‖a ⟨1, by omega⟩‖ := norm_sub_le _ _
    _ ≤ 2 * ‖A‖ := by linarith [hle ⟨0, by omega⟩, hle ⟨1, by omega⟩]

/-- **The concentration radius** `ε_M = c₃ L² √(t / M)` of (40), with `t = N + log(1/δ)`. -/
noncomputable def concentrationRadius (c₃ L t M : ℝ) : ℝ := c₃ * L ^ 2 * √(t / M)

/-- **The sample-size threshold of Theorem 6.1** (equation (35), with `c₀ = 16 c₃²`). -/
noncomputable def sampleThreshold (c₃ κ₀ L normA η Δ t : ℝ) : ℝ :=
  16 * c₃ ^ 2 * κ₀ ^ 2 * L ^ 4 * (1 + normA) ^ 2 * t / (η ^ 2 * Δ ^ 2)

/-- **The gap-free threshold of Theorem 6.8** (equation (54), with `c₀ = 16 c₃²`). -/
noncomputable def gapFreeThreshold (c₃ κ₀ L normA η t : ℝ) : ℝ :=
  16 * c₃ ^ 2 * κ₀ ^ 2 * L ^ 4 * (1 + normA) ^ 2 * t / η ^ 2

/-- A sample size of at least `K² t` makes `√(t / M)` at most `1 / K`. -/
theorem sqrt_div_le_inv {t M K : ℝ} (hK : 0 < K) (hM : 0 < M) (h : K ^ 2 * t ≤ M) :
    √(t / M) ≤ 1 / K := by
  rw [show 1 / K = √(1 / K ^ 2) by rw [Real.sqrt_div' 1 (sq_nonneg K), Real.sqrt_sq hK.le,
    Real.sqrt_one]]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ hM (by positivity)]
  linarith

/-- The radius is at most `c₃ L² / K` once `M ≥ K² t`. -/
theorem concentrationRadius_le {c₃ L t M K : ℝ} (hc₃ : 0 < c₃) (hK : 0 < K) (hM : 0 < M)
    (h : K ^ 2 * t ≤ M) : concentrationRadius c₃ L t M ≤ c₃ * L ^ 2 / K := by
  calc c₃ * L ^ 2 * √(t / M) ≤ c₃ * L ^ 2 * (1 / K) :=
        mul_le_mul_of_nonneg_left (sqrt_div_le_inv hK hM h) (by positivity)
    _ = c₃ * L ^ 2 / K := by ring

/-- **The threshold (35) gives both requirements of Theorem 6.1.** If `M ≥ M₀`, then
`ε_M ≤ η / 2` (condition (42)) and `κ₀ (2/η)(1 + ‖A‖) ε_M ≤ Δ / 2` (condition (52)). The first
uses `κ₀ ≥ 1` and `Δ ≤ 2 ‖A‖`. -/
theorem threshold_conditions {c₃ κ₀ L normA η Δ t M : ℝ} (hc₃ : 0 < c₃) (hL : 0 < L)
    (hη : 0 < η) (hΔ : 0 < Δ) (hκ : 1 ≤ κ₀) (hA0 : 0 ≤ normA) (hΔA : Δ ≤ 2 * normA)
    (hM : 0 < M) (hM₀ : sampleThreshold c₃ κ₀ L normA η Δ t ≤ M) :
    concentrationRadius c₃ L t M ≤ η / 2 ∧
      κ₀ * (2 / η * (1 + normA) * concentrationRadius c₃ L t M) ≤ Δ / 2 := by
  set K := 4 * κ₀ * c₃ * L ^ 2 * (1 + normA) / (η * Δ) with hKdef
  have hK : 0 < K := by positivity
  have hKt : K ^ 2 * t ≤ M := by
    refine le_trans (le_of_eq ?_) hM₀
    rw [hKdef, sampleThreshold]
    field_simp
    ring
  have hr := concentrationRadius_le (L := L) hc₃ hK hM hKt
  have hrK : c₃ * L ^ 2 / K = η * Δ / (4 * κ₀ * (1 + normA)) := by
    rw [hKdef]
    field_simp
  rw [hrK] at hr
  have hden : 0 < 4 * κ₀ * (1 + normA) := by positivity
  constructor
  · refine hr.trans ?_
    rw [div_le_div_iff₀ hden two_pos]
    have h1 : Δ ≤ 2 * (κ₀ * (1 + normA)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]
  · calc κ₀ * (2 / η * (1 + normA) * concentrationRadius c₃ L t M)
        ≤ κ₀ * (2 / η * (1 + normA) * (η * Δ / (4 * κ₀ * (1 + normA)))) := by gcongr
      _ = Δ / 2 := by field_simp; ring

/-- **The gap-free threshold (54) gives `ε_M ≤ η / 2`**, the requirement of Theorem 6.8. -/
theorem gapFreeThreshold_condition {c₃ κ₀ L normA η t M : ℝ} (hc₃ : 0 < c₃) (hL : 0 < L)
    (hη : 0 < η) (hκ : 1 ≤ κ₀) (hA0 : 0 ≤ normA) (hM : 0 < M)
    (hM₀ : gapFreeThreshold c₃ κ₀ L normA η t ≤ M) : concentrationRadius c₃ L t M ≤ η / 2 := by
  set K := 4 * κ₀ * c₃ * L ^ 2 * (1 + normA) / η with hKdef
  have hK : 0 < K := by positivity
  have hKt : K ^ 2 * t ≤ M := by
    refine le_trans (le_of_eq ?_) hM₀
    rw [hKdef, gapFreeThreshold]
    field_simp
    ring
  refine (concentrationRadius_le hc₃ hK hM hKt).trans ?_
  rw [hKdef, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
  have h1 : 1 ≤ κ₀ * (1 + normA) := by nlinarith
  have hX : 0 < η * (c₃ * L ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hX.le]

/-- **Theorem 6.1 (i), spectral identifiability at rate `M^{-1/2}`, conditional on Lemma 6.3
and Lemma 6.5.** Let `N ≥ 2`, `A = V D V⁻¹` with `κ₂(V) ≤ κ₀` and eigenvalues separated by
`Δ`, the state Gramian bounded below by `η`, and `C = A G`. Assume the concentration event of
Lemma 6.3 at radius `ε_M = c₃ L² √((N + log(1/δ)) / M)` (`GramianEvent`), and the matching lemma.
For every `M ≥ M₀` (35), the spectral distance between `Ĉ Ĝ⁻¹` and `A` exceeds
`κ₀ (2/η)(1 + ‖A‖) ε_M` with probability at most `δ`. This is (36) with `c₁ = 2 c₃`. -/
theorem spectral_identifiability (hN : 2 ≤ N) (hMatch : MatchingUnderGap)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {Δ κ₀ η : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hΔ : 0 < Δ)
    (hsep : IsSeparated a Δ) (hη : 0 < η) {C G : Matrix (Fin N) (Fin N) ℂ}
    (hG : IsCoercive G η) (hC : C = A * G) {c₃ L δ : ℝ} {M : ℕ} (hc₃ : 0 < c₃) (hL : 0 < L)
    (hM : 0 < M)
    (hM₀ : sampleThreshold c₃ κ₀ L ‖A‖ η Δ (N + Real.log (1 / δ)) ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hevent : GramianEvent P G C Ghat Chat
      (concentrationRadius c₃ L (N + Real.log (1 / δ)) M) δ) :
    P {ω | κ₀ * (2 / η * (1 + ‖A‖) * concentrationRadius c₃ L (N + Real.log (1 / δ)) M) <
      spectralDistance (Chat ω * (Ghat ω)⁻¹) A} ≤ ENNReal.ofReal δ := by
  have : NeZero N := ⟨by omega⟩
  have hκ1 : 1 ≤ κ₀ := (one_le_conditionNumber hV).trans hκ
  obtain ⟨hεη, hεΔ⟩ := threshold_conditions hc₃ hL hη hΔ hκ1 (norm_nonneg A)
    (separation_le_two_norm hN hV hA hsep) (by exact_mod_cast hM) hM₀
  exact spectralDistance_bound_prob hMatch hV hA hκ hΔ hsep hη hG hC hεη hεΔ P Ghat Chat hevent

/-- **Theorem 6.8, eigenvalue identifiability without a spectral gap, conditional on Lemma 6.3
and Lemma 6.7.** For every `M ≥ M₀^eig` (54), the optimal matching distance exceeds
`(2N - 1) κ₀ (2/η)(1 + ‖A‖) ε_M` with probability at most `δ`. This is (56) with `c₁ = 2 c₃`. -/
theorem spectral_identifiability_gapFree [NeZero N] (hEB : GapFreeMatching)
    {A V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ} {κ₀ η : ℝ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) (hκ : conditionNumber V ≤ κ₀) (hη : 0 < η)
    {C G : Matrix (Fin N) (Fin N) ℂ} (hG : IsCoercive G η) (hC : C = A * G) {c₃ L δ : ℝ}
    {M : ℕ} (hc₃ : 0 < c₃) (hL : 0 < L) (hM : 0 < M)
    (hM₀ : gapFreeThreshold c₃ κ₀ L ‖A‖ η (N + Real.log (1 / δ)) ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Ghat Chat : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hevent : GramianEvent P G C Ghat Chat
      (concentrationRadius c₃ L (N + Real.log (1 / δ)) M) δ) :
    P {ω | (2 * N - 1) * κ₀ *
        (2 / η * (1 + ‖A‖) * concentrationRadius c₃ L (N + Real.log (1 / δ)) M) <
      spectralDistance (Chat ω * (Ghat ω)⁻¹) A} ≤ ENNReal.ofReal δ := by
  have hκ1 : 1 ≤ κ₀ := (one_le_conditionNumber hV).trans hκ
  have hεη := gapFreeThreshold_condition hc₃ hL hη hκ1 (norm_nonneg A) (by exact_mod_cast hM)
    hM₀
  exact spectralDistance_bound_prob_gapFree hEB hV hA hκ hη hG hC hεη P Ghat Chat hevent

/-! ## Sanity check -/

/-- The identity matrix is bounded below by `1`. -/
theorem isCoercive_one : IsCoercive (1 : Matrix (Fin N) (Fin N) ℂ) 1 := by
  intro v
  simp only [inner_self_eq_norm_sq_to_K, map_one, one_apply_eq_self, one_mul]
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The two-point diagonal `diag(0, 1)` has norm at most `1`. -/
theorem norm_diagonal_zero_one_le : ‖(diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> simp

/-- **Sanity check for `spectralDistance_le_of_close`.** All hypotheses other than the open
matching lemma hold in a concrete case with a non-zero error: `A = diag(0, 1)` (`V = I`,
`κ₀ = 1`, `Δ = 1`), `G = Ĝ = I` (`η = 1`), `C = A` and `Ĉ = diag(1/8, 1)`, with `ε = 1/8`. -/
theorem close_hypotheses_nondegenerate :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
    let Chat : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1 / 8, 1]
    IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det ∧ A = 1 * diagonal ![0, 1] * 1⁻¹ ∧
      conditionNumber (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1 ∧ IsSeparated ![(0 : ℂ), 1] 1 ∧
      IsCoercive (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 ∧ A = A * 1 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 8 ∧ ‖Chat - A‖ ≤ 1 / 8 ∧ 0 < ‖Chat - A‖ ∧
      (1 : ℝ) / 8 ≤ 1 / 2 ∧ 1 * (2 / 1 * (1 + ‖A‖) * (1 / 8)) ≤ (1 : ℝ) / 2 := by
  intro A Chat
  have hdiff : Chat - A = diagonal ![1 / 8, 0] := by
    rw [diagonal_sub]
    congr 1
    ext i
    fin_cases i <;> simp
  have hnorm : ‖Chat - A‖ = 1 / 8 := by
    rw [hdiff, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_) ?_
    · fin_cases i <;> simp
    · have h0 := norm_le_pi_norm (![1 / 8, 0] : Fin 2 → ℂ) 0
      simpa using h0
  have hA1 : ‖A‖ ≤ 1 := norm_diagonal_zero_one_le
  refine ⟨by simp, by simp [A], ?_, ?_, isCoercive_one, by simp, by simp, hnorm.le,
    by rw [hnorm]; norm_num, by norm_num, by nlinarith⟩
  · rw [conditionNumber, inv_one, CStarRing.norm_one, one_mul]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

end LeanInterp.SpectralIdentifiability
