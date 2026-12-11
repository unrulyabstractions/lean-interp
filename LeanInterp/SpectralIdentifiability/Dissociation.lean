import LeanInterp.SpectralIdentifiability.Spectrum

/-!
# The identifiability–legibility dissociation

Paper: Dhor and Chen, arXiv 2608.10172, Section 8 ("The identifiability–legibility
dissociation"), Theorem 8.1. The paper calls a basis **legible** when a practitioner can read it
off the activations, as with principal components; the spectrum of Sections 5 to 7 is the
**identifiable** object.

**The idea.** A layer has two candidate bases of "features". The **principal directions** are the
eigenvectors of the activation covariance `Σ` (written `S` in Lean); they carry the variance. The
**Koopman modes** are the eigenvectors of the realisation `A`, the matrix with
`Ψ(x_{ℓ+1}) = A Ψ(x_ℓ) + B u_ℓ`; they describe how the lifted state evolves from one layer to the
next. A matrix `A` is **normal** (`IsStarNormal A`) when `A A* = A* A`. Theorem 8.1 says the two
bases cannot coincide when `A` is not normal. If one orthonormal basis consisted of eigenvectors
of both, then `A` would be diagonal in an orthonormal basis, and such a matrix is normal.

**What the proof uses.** The proof uses only the orthonormal basis of common eigenvectors. The
other printed hypotheses (a spectral radius below `1`, diagonalisability, a simple spectrum, and
`Σ` being the stationary covariance) are not needed. We prove the general statement and then the
printed one.

**The converse.** We ask whether a normal `A` makes the two bases agree. It does when the input
noise `B G_u B*` (the control matrix `B` times the control covariance `G_u` times `B*`) is
diagonal in the eigenbasis of `A`, in particular for white noise `B G_u B* = I`
(`coincide_of_normal_of_white_noise` in `DissociationConverse.lean`). It fails in general. A
diagonal `A` with correlated noise meets every hypothesis of Theorem 8.1 and is normal. No
orthonormal eigenbasis of `Σ` consists of eigenvectors of `A` (`normal_but_not_coincide` in
`DissociationExamples.lean`). The paper does not claim the converse: Section 8.3 calls the
theorem one-directional.

## Main declarations

* `column`, `PrincipalAndModalCoincide`: the coincidence of the two bases.
* `isStarNormal_of_coincide`: the general form of Theorem 8.1.
* `modal_principal_dissociation`, `not_coincide_of_not_isStarNormal`: Theorem 8.1 as printed.
* `conditionNumber_eq_one_of_coincide`: the coincidence gives an eigenvector matrix with
  `κ₂ = 1`.
* In `DissociationConverse.lean`: `coincide_of_normal_of_noise_diagonal`,
  `coincide_of_normal_of_white_noise`, the converse under noise that is diagonal in the modal
  basis.
* In `DissociationExamples.lean`: `normal_but_not_coincide`, the converse fails for correlated
  noise; `nonNormalExample_hypotheses`, `nonNormalExample_not_coincide`, a non-normal instance of
  the printed hypotheses, where the bases differ.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {N : ℕ}

/-- **The `k`-th column of a matrix**, as a vector. -/
def column (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) : Fin N → ℂ := fun i => U i k

/-- **The principal and modal bases coincide.** Some orthonormal basis (the columns of a unitary
matrix `U`) consists of vectors that are eigenvectors of `S` and of the realisation `A` at once.
In the paper `S` is the activation covariance `Σ`; the definition accepts any square matrix.
Theorem 8.1 says this forces `A` to be normal. -/
def PrincipalAndModalCoincide (A S : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ k,
    (∃ μ : ℂ, S *ᵥ column U k = μ • column U k) ∧ (∃ ev : ℂ, A *ᵥ column U k = ev • column U k)

/-- If every column of `U` is an eigenvector of `A`, then `A U = U D` for the diagonal `D` of
eigenvalues. -/
theorem mul_eq_mul_diagonal_of_columns {A U : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℂ}
    (h : ∀ k, A *ᵥ column U k = d k • column U k) : A * U = U * diagonal d := by
  ext i k
  have hk := congrFun (h k) i
  simp only [mulVec, dotProduct, column, Pi.smul_apply, smul_eq_mul] at hk
  rw [Matrix.mul_apply, mul_diagonal, hk, mul_comm]

/-- A matrix diagonal in an orthonormal basis is `U D U*`. -/
theorem eq_conj_of_columns {A U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    {d : Fin N → ℂ} (h : ∀ k, A *ᵥ column U k = d k • column U k) :
    A = U * diagonal d * star U := by
  have hAU := mul_eq_mul_diagonal_of_columns h
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  calc A = A * (U * star U) := by rw [hUU, Matrix.mul_one]
    _ = U * diagonal d * star U := by rw [← Matrix.mul_assoc, hAU]

/-- **A matrix that is diagonal in an orthonormal basis is normal.** With `A = U D U*`, both
`A A*` and `A* A` equal `U D D* U*`, because diagonal matrices commute. -/
theorem isStarNormal_of_unitary_diagonal {A U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ) (hA : A = U * diagonal d * star U) :
    IsStarNormal A := by
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hD : Commute (star (diagonal d)) (diagonal d) := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    exact (commute_diagonal _ _)
  refine ⟨?_⟩
  have hstar : star A = U * star (diagonal d) * star U := by
    rw [hA, star_mul, star_mul, star_star, Matrix.mul_assoc]
  rw [Commute, SemiconjBy, hstar, hA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (star U) U, hUU,
    Matrix.one_mul, ← Matrix.mul_assoc (star (diagonal d)), hD.eq, Matrix.mul_assoc]

/-- **Theorem 8.1, general form.** If one orthonormal basis consists of eigenvectors of both the
covariance `Σ` and the realisation `A`, then `A` is normal. Nothing about `Σ` beyond the common
basis is used. -/
theorem isStarNormal_of_coincide {A S : Matrix (Fin N) (Fin N) ℂ}
    (h : PrincipalAndModalCoincide A S) : IsStarNormal A := by
  obtain ⟨U, hU, hcols⟩ := h
  choose d hd using fun k => (hcols k).2
  exact isStarNormal_of_unitary_diagonal hU d (eq_conj_of_columns hU hd)

/-- **Theorem 8.1, contrapositive form.** When the realisation is not normal, the principal
directions of any covariance and the Koopman modes cannot coincide. -/
theorem not_coincide_of_not_isStarNormal {A : Matrix (Fin N) (Fin N) ℂ} (hA : ¬ IsStarNormal A)
    (S : Matrix (Fin N) (Fin N) ℂ) : ¬ PrincipalAndModalCoincide A S :=
  fun h => hA (isStarNormal_of_coincide h)

/-- **Theorem 8.1 (modal–principal dissociation), as printed.** Let `A = V D V⁻¹` be
diagonalisable with a simple spectrum inside the unit disc, and let `Σ ≻ 0` solve the discrete
Lyapunov equation `Σ = A Σ A* + Q` (equation (63); the paper takes `Q = B G_u B*`, and here `Q`
is any matrix). If some orthonormal
eigenbasis of `Σ` consists of eigenvectors of `A`, then `A` is normal.

The hypotheses on the spectrum, on `V`, on `Σ` and on `Q` are those of the paper. The proof
does not use them (`isStarNormal_of_coincide`); they are kept, with names starting with `_`,
only so that the statement matches the printed one. -/
theorem modal_principal_dissociation {A S Q V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ}
    (_hV : IsUnit V.det) (_hA : A = V * diagonal a * V⁻¹) (_hstable : ∀ k, ‖a k‖ < 1)
    (_hsimple : Function.Injective a) (_hS : S.PosDef) (_hLyap : S = A * S * star A + Q)
    (h : PrincipalAndModalCoincide A S) : IsStarNormal A :=
  isStarNormal_of_coincide h

/-- **The coincidence gives a perfectly conditioned eigenvector matrix** (Theorem 8.1,
"equivalently `κ₂(V) = 1`"). The common orthonormal basis is an eigenvector matrix of `A`, and a
unitary matrix has condition number `1`. -/
theorem conditionNumber_eq_one_of_coincide [NeZero N] {A S : Matrix (Fin N) (Fin N) ℂ}
    (h : PrincipalAndModalCoincide A S) :
    ∃ U ∈ unitaryGroup (Fin N) ℂ, ∃ d, A = U * diagonal d * U⁻¹ ∧ conditionNumber U = 1 := by
  obtain ⟨U, hU, hcols⟩ := h
  choose d hd using fun k => (hcols k).2
  have hinv : U⁻¹ = star U := inv_eq_left_inv (Unitary.star_mul_self_of_mem hU)
  refine ⟨U, hU, d, hinv ▸ eq_conj_of_columns hU hd, ?_⟩
  have hU' : star U ∈ unitaryGroup (Fin N) ℂ := Unitary.star_mem hU
  rw [conditionNumber, hinv, CStarRing.norm_of_mem_unitary hU,
    CStarRing.norm_of_mem_unitary hU', one_mul]

end LeanInterp.SpectralIdentifiability
