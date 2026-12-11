import LeanInterp.SpectralIdentifiability.Realisation

/-!
# The control-averaged realisation and its Koopman eigenfunctions

Paper: Dhor and Chen, arXiv 2608.10172, Section 4.2 (the average `K̄`), Section 4.4 (Koopman
eigenfunctions, equation (19)) and Theorem 5.1 (a), (b) and (d).

**The idea.** Lemma 5.2 gives one matrix `A_u` per control. The paper's realisation is their
average over the control law `ν`: `A = E_ν[A_u]`. It moves the lifted state forward on average:
`A Ψ(x) = E_ν[Ψ (F (x, u))]` (Theorem 5.1 (a), equation (24)). We take the average entry by
entry, and ask each entry of `A_u` to be integrable.

A left eigenvector `ϕ` of `A`, with `ϕᵀ A = λ ϕᵀ`, gives the observable `φ(x) = ϕ ⬝ᵥ Ψ(x)`
(equation (19)). Averaging the dynamics multiplies it by `λ`. So every eigenvalue of `A` is an
eigenvalue of the averaged Koopman operator, with an explicit eigenfunction (Theorem 5.1 (d),
in its point-spectrum form). At a fixed control the same holds for `K_u` as a linear map.

## Main declarations

* `koopmanInvariant_iff_exists_realisesAt`: Koopman invariance is the existence of the matrices
  `A_u`.
* `averagedKoopman`, `averagedMatrix`: `K̄` and `E_ν[A_u]`.
* `averagedMatrix_mulVec`, `averagedMatrix_unique`: Theorem 5.1 (a).
* `averagedMatrix_basisChange`: Theorem 5.1 (b), `A' = T A T⁻¹` for the average.
* `averagedKoopman_eigenfunction`, `hasEigenvalue_koopmanAt`: Theorem 5.1 (d).
* `quadraticRich`: a nonlinear layer with a rich dictionary (sanity check for Lemma 5.2).
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix MeasureTheory

variable {X U 𝕜 : Type*} {ι : Type*} [Fintype ι]

/-- **Koopman invariance is the existence of pointwise Koopman matrices.** One direction is
Lemma 5.2. Conversely, if `Ψ (F (x, u)) = A_u Ψ(x)`, then `(c ⬝ᵥ Ψ) ∘ F(·, u) = (c A_u) ⬝ᵥ Ψ`. -/
theorem koopmanInvariant_iff_exists_realisesAt [Field 𝕜] {F : X → U → X} {Ψ : X → ι → 𝕜} :
    KoopmanInvariant F Ψ ↔ ∀ u, ∃ A, RealisesAt F Ψ u A := by
  refine ⟨fun h u => exists_realisesAt h u, fun h u ψ hψ => ?_⟩
  obtain ⟨A, hA⟩ := h u
  obtain ⟨c, rfl⟩ := mem_dictionarySpan_iff.1 hψ
  refine mem_dictionarySpan_iff.2 ⟨c ᵥ* A, ?_⟩
  ext x
  simp only [koopmanAt_apply, hA x, dotProduct_mulVec]

variable [RCLike 𝕜] [MeasurableSpace U] (ν : Measure U)

/-- **The control-averaged Koopman operator** (Section 4.2, `K̄ = E_ν[K_u]`). It averages the
moved observable over the control law: `(K̄ ψ)(x) = ∫ ψ (F (x, u)) dν(u)`. -/
noncomputable def averagedKoopman (F : X → U → X) (ψ : X → 𝕜) (x : X) : 𝕜 :=
  ∫ u, ψ (F x u) ∂ν

/-- **The averaged realisation** `A = E_ν[A_u]` (Theorem 5.1 (a)), entry by entry. -/
noncomputable def averagedMatrix (A : U → Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => ∫ u, A u i j ∂ν

/-- Each moved coordinate is integrable when the pointwise matrices are. -/
theorem integrable_moved {F : X → U → X} {Ψ : X → ι → 𝕜} {A : U → Matrix ι ι 𝕜}
    (hA : ∀ u, RealisesAt F Ψ u (A u)) (hint : ∀ i j, Integrable (fun u => A u i j) ν) (x : X)
    (i : ι) : Integrable (fun u => Ψ (F x u) i) ν := by
  simp only [hA _ x, mulVec, dotProduct]
  exact integrable_finsetSum _ fun j _ => (hint i j).mul_const _

/-- **Theorem 5.1 (a), existence.** The averaged matrix moves the lifted state forward on
average: `E_ν[A_u] Ψ(x) = E_ν[Ψ (F (x, u))]` for every state (equation (24)). -/
theorem averagedMatrix_mulVec {F : X → U → X} {Ψ : X → ι → 𝕜} {A : U → Matrix ι ι 𝕜}
    (hA : ∀ u, RealisesAt F Ψ u (A u)) (hint : ∀ i j, Integrable (fun u => A u i j) ν) (x : X) :
    averagedMatrix ν A *ᵥ Ψ x = fun i => ∫ u, Ψ (F x u) i ∂ν := by
  ext i
  simp only [averagedMatrix, mulVec, dotProduct, of_apply, hA _ x]
  rw [integral_finsetSum _ fun j _ => (hint i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm

/-- **Theorem 5.1 (a), uniqueness.** Under (DR1), any matrix with the averaging property (24) is
the averaged matrix. -/
theorem averagedMatrix_unique {F : X → U → X} {Ψ : X → ι → 𝕜} {A : U → Matrix ι ι 𝕜}
    (hli : LinearIndependent 𝕜 (coordinate Ψ)) (hA : ∀ u, RealisesAt F Ψ u (A u))
    (hint : ∀ i j, Integrable (fun u => A u i j) ν) {A' : Matrix ι ι 𝕜}
    (h : ∀ x, A' *ᵥ Ψ x = fun i => ∫ u, Ψ (F x u) i ∂ν) : A' = averagedMatrix ν A :=
  matrix_eq_of_mulVec_eq hli fun x => (h x).trans (averagedMatrix_mulVec ν hA hint x).symm

/-- **Theorem 5.1 (b) for the average** (end of Lemma 5.3). Averaging commutes with a fixed
change of basis: `E_ν[T A_u T⁻¹] = T E_ν[A_u] T⁻¹`. -/
theorem averagedMatrix_basisChange [DecidableEq ι] {A : U → Matrix ι ι 𝕜}
    (hint : ∀ i j, Integrable (fun u => A u i j) ν) (T : Matrix ι ι 𝕜) :
    averagedMatrix ν (fun u => T * A u * T⁻¹) = T * averagedMatrix ν A * T⁻¹ := by
  ext i j
  simp only [averagedMatrix, of_apply, Matrix.mul_apply]
  have hinner : ∀ l, Integrable (fun u => ∑ k, T i k * A u k l) ν := fun l =>
    integrable_finsetSum _ fun k _ => (hint k l).const_mul _
  rw [integral_finsetSum _ fun l _ => (hinner l).mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_finsetSum _ fun k _ => (hint k l).const_mul _]
  simp only [integral_const_mul]

/-- **Theorem 5.1 (d), averaged form.** Let `ϕ ≠ 0` be a left eigenvector of the averaged
realisation, `ϕᵀ A = λ ϕᵀ`. Then `φ(x) = ϕ ⬝ᵥ Ψ(x)` (equation (19)) is a non-zero observable, and
averaging the dynamics multiplies it by `λ`: `K̄ φ = λ φ`. So `λ` is an eigenvalue of `K̄`. -/
theorem averagedKoopman_eigenfunction {F : X → U → X} {Ψ : X → ι → 𝕜} {A : U → Matrix ι ι 𝕜}
    (hli : LinearIndependent 𝕜 (coordinate Ψ)) (hA : ∀ u, RealisesAt F Ψ u (A u))
    (hint : ∀ i j, Integrable (fun u => A u i j) ν) {ϕ : ι → 𝕜} (hϕ : ϕ ≠ 0) {ev : 𝕜}
    (heig : ϕ ᵥ* averagedMatrix ν A = ev • ϕ) :
    (fun x => ϕ ⬝ᵥ Ψ x) ≠ 0 ∧
      averagedKoopman ν F (fun x => ϕ ⬝ᵥ Ψ x) = ev • fun x => ϕ ⬝ᵥ Ψ x := by
  refine ⟨fun h0 => hϕ ?_, ?_⟩
  · exact coeff_eq_of_dotProduct_eq hli fun x => by simpa using congrFun h0 x
  · ext x
    have hmove : (fun u => ϕ ⬝ᵥ Ψ (F x u)) = fun u => ∑ i, ϕ i * Ψ (F x u) i := rfl
    simp only [averagedKoopman, hmove]
    rw [integral_finsetSum _ fun i _ => (integrable_moved ν hA hint x i).const_mul _]
    simp only [integral_const_mul]
    have hav := averagedMatrix_mulVec ν hA hint x
    have hstep : ∑ i, ϕ i * ∫ u, Ψ (F x u) i ∂ν = ϕ ⬝ᵥ (averagedMatrix ν A *ᵥ Ψ x) := by
      rw [hav]; rfl
    rw [hstep, dotProduct_mulVec, heig, Pi.smul_apply, smul_eq_mul, smul_dotProduct,
      smul_eq_mul]

omit [MeasurableSpace U] in
/-- **Theorem 5.1 (d) at a fixed control.** Every eigenvalue of the pointwise Koopman matrix
`A_u` is an eigenvalue of the Koopman operator `K_u`, a linear map on all observables. The
eigenfunction is `x ↦ ϕ ⬝ᵥ Ψ(x)` for a left eigenvector `ϕ`. -/
theorem hasEigenvalue_koopmanAt [DecidableEq ι] {F : X → U → X} {Ψ : X → ι → 𝕜} {u : U}
    {A : Matrix ι ι 𝕜} (hli : LinearIndependent 𝕜 (coordinate Ψ)) (hA : RealisesAt F Ψ u A)
    {ev : 𝕜} (hdet : (ev • (1 : Matrix ι ι 𝕜) - A).det = 0) :
    (koopmanAt F u).HasEigenvalue ev := by
  obtain ⟨ϕ, hϕ, hker⟩ := exists_vecMul_eq_zero_iff.2 hdet
  have heig : ϕ ᵥ* A = ev • ϕ := by
    rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at hker
    exact hker.symm
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun x => ϕ ⬝ᵥ Ψ x) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext x
    simp only [koopmanAt_apply, hA x, dotProduct_mulVec, heig, Pi.smul_apply, smul_eq_mul,
      smul_dotProduct]
  · exact fun h0 => hϕ (coeff_eq_of_dotProduct_eq hli fun x => by simpa using congrFun h0 x)

end LeanInterp.SpectralIdentifiability
