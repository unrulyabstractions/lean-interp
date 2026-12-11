import LeanInterp.SpectralIdentifiability.DissociationConverse

/-!
# Two worked instances of the dissociation theorem

Paper: Dhor and Chen, arXiv 2608.10172, Section 8.

**A normal realisation whose bases still differ.** Take `A = diag(1/2, 0)`. It is normal,
stable, diagonalisable and has a simple spectrum. Drive it with correlated noise
`Q = [[3, 1], [1, 3]]` (that is, `B = I` and a positive definite control covariance
`G_u = Q`). The stationary covariance is `Σ = [[4, 1], [1, 3]]`. The only eigenvectors of `A` are
multiples of `e₀` and `e₁`, and neither is an eigenvector of `Σ`. So no orthonormal eigenbasis of
`Σ` is made of Koopman modes (`normal_but_not_coincide`). The converse of Theorem 8.1 therefore
needs an assumption on the noise.

**A non-normal realisation.** Take `A = [[1/2, 1], [0, 0]]` with white noise. Every printed
hypothesis of Theorem 8.1 holds, with `Σ = diag(8/3, 1)`, and `A` is not normal. Theorem 8.1
then says the two bases differ (`nonNormalExample_not_coincide`). Here we can see it directly:
`e₁` is a principal direction and not a Koopman mode.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix
open scoped ComplexOrder

/-! ## A normal realisation with correlated noise -/

/-- The eigenvalues `1/2` and `0` of the normal example. -/
noncomputable def normalEig : Fin 2 → ℂ := ![1 / 2, 0]

/-- The normal example `A = diag(1/2, 0)`. -/
noncomputable def normalA : Matrix (Fin 2) (Fin 2) ℂ := diagonal normalEig

/-- The correlated noise `Q = [[3, 1], [1, 3]]`. -/
def correlatedQ : Matrix (Fin 2) (Fin 2) ℂ := !![3, 1; 1, 3]

/-- The stationary covariance `Σ = [[4, 1], [1, 3]]` of the normal example. -/
def correlatedS : Matrix (Fin 2) (Fin 2) ℂ := !![4, 1; 1, 3]

/-- A diagonal matrix plus the rank-one matrix of all ones is positive definite when its diagonal
is positive. Both matrices of the normal example have this form. -/
theorem posDef_diagonal_add_ones {d : Fin 2 → ℂ} (hd : ∀ i, 0 < d i) :
    (diagonal d + vecMulVec ![1, 1] (star ![1, 1])).PosDef :=
  (PosDef.diagonal hd).add_posSemidef (posSemidef_vecMulVec_self_star _)

/-- The noise `Q` is positive definite. -/
theorem correlatedQ_posDef : correlatedQ.PosDef := by
  have h := posDef_diagonal_add_ones (d := ![2, 2]) (fun i => by fin_cases i <;> simp)
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [correlatedQ, vecMulVec] <;> norm_num

/-- The covariance `Σ` is positive definite. -/
theorem correlatedS_posDef : correlatedS.PosDef := by
  have h := posDef_diagonal_add_ones (d := ![3, 2]) (fun i => by fin_cases i <;> simp)
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [correlatedS, vecMulVec] <;> norm_num

/-- `Σ` solves the Lyapunov equation `Σ = A Σ A* + Q` of the normal example. -/
theorem correlatedS_lyapunov :
    correlatedS = normalA * correlatedS * star normalA + correlatedQ := by
  have hstar : star normalA = normalA := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalA, normalEig]
  rw [hstar, normalA, normalEig, correlatedS, correlatedQ, diagonal_fin_two, mul_fin_two,
    mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- A column of a unitary matrix is not zero. -/
theorem column_ne_zero_of_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) (k : Fin N) : column U k ≠ 0 := by
  intro h0
  have hUU : (star U * U) k k = 1 := by rw [Unitary.star_mul_self_of_mem hU, one_apply_eq]
  have hcol : ∀ i, U i k = 0 := fun i => congrFun h0 i
  simp [Matrix.mul_apply, hcol] at hUU

/-- No vector is an eigenvector of both `A = diag(1/2, 0)` and `Σ = [[4, 1], [1, 3]]` except `0`.
An eigenvector of `A` has one zero entry; `Σ` then forces the other entry to vanish too. -/
theorem no_common_eigenvector (u : Fin 2 → ℂ) {μ ev : ℂ} (hS : correlatedS *ᵥ u = μ • u)
    (hA : normalA *ᵥ u = ev • u) : u = 0 := by
  have hS0 := congrFun hS 0
  have hS1 := congrFun hS 1
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  simp only [mulVec, dotProduct, correlatedS, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    cons_val_zero, Fin.sum_univ_two, cons_val_one, one_mul, Pi.smul_apply, smul_eq_mul, normalA,
    normalEig, one_div, diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, diagonal_apply_ne,
    zero_mul, add_zero, mul_eq_mul_right_iff, one_ne_zero, zero_eq_mul] at hS0 hS1 hA0 hA1
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 = 0 := by rw [hu0] at hS0; simpa using hS0
    ext i; fin_cases i <;> simp [hu0, hu1]
  · have hev : ev = 2⁻¹ := (hA0.resolve_right hu0).symm
    have hu1 : u 1 = 0 := by
      rcases hA1 with h | h
      · rw [hev] at h; norm_num at h
      · exact h
    rw [hu1] at hS1
    exact absurd (by simpa using hS1) hu0

/-- **The converse of Theorem 8.1 fails for correlated noise.** The realisation `diag(1/2, 0)` is
normal, has its spectrum inside the unit disc, is diagonalisable (with `V = I`) and has a simple
spectrum. The noise and the stationary covariance are positive definite, and the covariance
solves the Lyapunov equation (63). Still no orthonormal eigenbasis of `Σ` consists of Koopman
modes. -/
theorem normal_but_not_coincide :
    IsStarNormal normalA ∧ normalA = 1 * diagonal normalEig * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ ∧
      (∀ k, ‖normalEig k‖ < 1) ∧ Function.Injective normalEig ∧ correlatedQ.PosDef ∧
      correlatedS.PosDef ∧ correlatedS = normalA * correlatedS * star normalA + correlatedQ ∧
      ¬ PrincipalAndModalCoincide normalA correlatedS := by
  refine ⟨?_, by simp [normalA], fun k => ?_, fun i j h => ?_, correlatedQ_posDef,
    correlatedS_posDef, correlatedS_lyapunov, ?_⟩
  · refine ⟨?_⟩
    rw [normalA, star_eq_conjTranspose, diagonal_conjTranspose]
    exact commute_diagonal _ _
  · fin_cases k <;> norm_num [normalEig]
  · fin_cases i <;> fin_cases j <;> simp_all [normalEig]
  · rintro ⟨U, hU, hcols⟩
    obtain ⟨⟨μ, hμ⟩, ⟨ev, hev⟩⟩ := hcols 0
    exact column_ne_zero_of_unitary hU 0 (no_common_eigenvector _ hμ hev)

/-! ## A non-normal realisation with white noise -/

/-- The non-normal example `A = [[1/2, 1], [0, 0]]`. -/
noncomputable def shearA : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1; 0, 0]

/-- An eigenvector matrix of `shearA`: columns `(1, 0)` and `(1, -1/2)`. -/
noncomputable def shearV : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, -1 / 2]

/-- The stationary covariance `Σ = diag(8/3, 1)` of `shearA` under white noise. -/
noncomputable def shearS : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![8 / 3, 1]

/-- The eigenvector matrix `shearV` is invertible. -/
theorem shearV_det : IsUnit shearV.det := by
  rw [isUnit_iff_ne_zero, det_fin_two]
  simp [shearV]

/-- The columns of `shearV` are eigenvectors of `shearA` with eigenvalues `1/2` and `0`:
`A V = V diag(1/2, 0)`. -/
theorem shearA_mul_V : shearA * shearV = shearV * diagonal normalEig := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shearA, shearV, normalEig, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- **Sanity check for Theorem 8.1.** The non-normal `shearA` meets every printed hypothesis:
it is diagonalisable as `V diag(1/2, 0) V⁻¹`, its spectrum is simple and inside the unit disc,
and `Σ = diag(8/3, 1) ≻ 0` solves `Σ = A Σ A* + I`. It is not normal. -/
theorem nonNormalExample_hypotheses :
    shearA = shearV * diagonal normalEig * shearV⁻¹ ∧ (∀ k, ‖normalEig k‖ < 1) ∧
      Function.Injective normalEig ∧ shearS.PosDef ∧ shearS = shearA * shearS * star shearA + 1 ∧
      ¬ IsStarNormal shearA := by
  refine ⟨?_, normal_but_not_coincide.2.2.1, normal_but_not_coincide.2.2.2.1, ?_, ?_, ?_⟩
  · rw [← shearA_mul_V, Matrix.mul_assoc, mul_nonsing_inv _ shearV_det, Matrix.mul_one]
  · exact PosDef.diagonal fun i => by fin_cases i <;> simp
  · have hstar : star shearA = !![1 / 2, 0; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shearA]
    rw [hstar, shearS, shearA, diagonal_fin_two, one_fin_two, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro h
    have h00 := congrFun (congrFun h.star_comm_self 0) 0
    simp [shearA, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] at h00

/-- **Theorem 8.1 at work.** For the non-normal `shearA`, the principal directions of its
stationary covariance and its Koopman modes cannot coincide. -/
theorem nonNormalExample_not_coincide : ¬ PrincipalAndModalCoincide shearA shearS :=
  not_coincide_of_not_isStarNormal nonNormalExample_hypotheses.2.2.2.2.2 shearS

end LeanInterp.SpectralIdentifiability
