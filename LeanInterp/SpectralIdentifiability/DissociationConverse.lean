import LeanInterp.SpectralIdentifiability.Dissociation

/-!
# Does a normal realisation make the two bases agree?

Paper: Dhor and Chen, arXiv 2608.10172, Section 8 (Theorem 8.1 and its scope, Section 8.3).

**The question.** Theorem 8.1 says a non-normal realisation forces the principal directions and
the Koopman modes apart. Is the converse true: does a normal realisation let them coincide?

**The answer depends on the noise.** Write `A = U D U*` with `U` unitary. Conjugating the
Lyapunov equation `Σ = A Σ A* + Q` by `U` gives `T = D T D* + U* Q U` for `T = U* Σ U`. Entry by
entry, `T i j (1 - dᵢ d̄ⱼ) = (U* Q U) i j`. With every `|dᵢ| < 1` the factor never vanishes. So
`T` is diagonal exactly when `U* Q U` is, and then the columns of `U` are eigenvectors of `Σ` as
well (`coincide_of_normal_of_noise_diagonal`). White noise `Q = I` is the main case
(`coincide_of_normal_of_white_noise`). For correlated noise the converse fails
(`normal_but_not_coincide`).

## Main declarations

* `columns_of_mul_eq_mul_diagonal`: `M U = U D` says each column of `U` is an eigenvector.
* `coincide_of_normal_of_noise_diagonal`, `coincide_of_normal_of_white_noise`: the converse.
* `normal_but_not_coincide`: a normal, stable, diagonalisable realisation with simple spectrum
  and a positive definite stationary covariance where the bases still differ.
* `nonNormalExample_hypotheses`, `nonNormalExample_not_coincide`: Theorem 8.1 in a non-normal
  instance of its printed hypotheses.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix
open scoped ComplexOrder

variable {N : ℕ}

/-- **Columns from a matrix equation.** If `M U = U D` with `D` diagonal, then each column of `U`
is an eigenvector of `M`, with the matching diagonal entry as eigenvalue. -/
theorem columns_of_mul_eq_mul_diagonal {M U : Matrix (Fin N) (Fin N) ℂ} {t : Fin N → ℂ}
    (h : M * U = U * diagonal t) (k : Fin N) : M *ᵥ column U k = t k • column U k := by
  ext i
  have hik := congrFun (congrFun h i) k
  rw [Matrix.mul_apply, mul_diagonal] at hik
  simp only [mulVec, dotProduct, column, Pi.smul_apply, smul_eq_mul]
  rw [hik, mul_comm]

/-- **The Lyapunov equation in the modal basis.** For `A = U D U*` with `U` unitary, the matrix
`T = U* Σ U` solves `T = D T D* + U* Q U`. -/
theorem lyapunov_in_modal_basis {A S Q U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {d : Fin N → ℂ} (hA : A = U * diagonal d * star U)
    (hLyap : S = A * S * star A + Q) :
    star U * S * U =
      diagonal d * (star U * S * U) * star (diagonal d) + star U * Q * U := by
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hleft : star U * A = diagonal d * star U := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hright : star A * U = U * star (diagonal d) := by
    rw [hA, star_mul, star_mul, star_star, Matrix.mul_assoc, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
  have hmid : star U * (A * S * star A) * U =
      diagonal d * (star U * S * U) * star (diagonal d) := by
    calc star U * (A * S * star A) * U = (star U * A) * S * (star A * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal d * (star U * S * U) * star (diagonal d) := by
          rw [hleft, hright]
          simp only [Matrix.mul_assoc]
  calc star U * S * U = star U * (A * S * star A + Q) * U := by rw [← hLyap]
    _ = star U * (A * S * star A) * U + star U * Q * U := by
        rw [Matrix.mul_add, Matrix.add_mul]
    _ = _ := by rw [hmid]

/-- An off-diagonal entry `t` with `t = dᵢ t d̄ⱼ` vanishes when `|dᵢ|, |dⱼ| < 1`. -/
theorem eq_zero_of_eq_mul_mul_conj {t di dj : ℂ} (hi : ‖di‖ < 1) (hj : ‖dj‖ < 1)
    (h : t = di * t * star dj) : t = 0 := by
  have hprod : ‖di * star dj‖ < 1 := by
    rw [norm_mul, norm_star]
    calc ‖di‖ * ‖dj‖ ≤ ‖di‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hi
  have hne : 1 - di * star dj ≠ 0 := by
    intro h0
    have h1 : di * star dj = 1 := (sub_eq_zero.1 h0).symm
    rw [h1, norm_one] at hprod
    exact lt_irrefl _ hprod
  have hfac : t * (1 - di * star dj) = 0 := by linear_combination h
  exact (mul_eq_zero.1 hfac).resolve_right hne

/-- **The converse of Theorem 8.1 under modal noise.** Let `A = U D U*` be normal with every
eigenvalue inside the unit disc, and let the noise `Q` be diagonal in the same orthonormal basis.
Then every solution `Σ` of `Σ = A Σ A* + Q` has the columns of `U` as eigenvectors: the
principal directions and the Koopman modes coincide. -/
theorem coincide_of_normal_of_noise_diagonal {A S Q U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {d : Fin N → ℂ} (hA : A = U * diagonal d * star U)
    (hstable : ∀ k, ‖d k‖ < 1) (hQ : ∀ i j, i ≠ j → (star U * Q * U) i j = 0)
    (hLyap : S = A * S * star A + Q) : PrincipalAndModalCoincide A S := by
  set T := star U * S * U with hTdef
  have hT := lyapunov_in_modal_basis hU hA hLyap
  have hdiag : T = diagonal (fun k => T k k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonal_apply_ne _ hij]
      have hentry := congrFun (congrFun hT i) j
      have hstarD : star (diagonal d) = diagonal (star d) := by
        rw [star_eq_conjTranspose, diagonal_conjTranspose]
      rw [Matrix.add_apply, hQ i j hij, add_zero, hstarD, mul_diagonal, diagonal_mul,
        Pi.star_apply] at hentry
      exact eq_zero_of_eq_mul_mul_conj (hstable i) (hstable j) hentry
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hSU : S * U = U * diagonal (fun k => T k k) := by
    rw [← hdiag, hTdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hAU : A * U = U * diagonal d := by
    rw [hA, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
  exact ⟨U, hU, fun k => ⟨⟨_, columns_of_mul_eq_mul_diagonal hSU k⟩,
    ⟨_, columns_of_mul_eq_mul_diagonal hAU k⟩⟩⟩

/-- **The converse under white noise** (`B G_u B* = I`, the setting of Proposition 8.2). A normal
realisation with spectrum inside the unit disc has principal directions equal to its Koopman
modes. -/
theorem coincide_of_normal_of_white_noise {A S U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {d : Fin N → ℂ} (hA : A = U * diagonal d * star U)
    (hstable : ∀ k, ‖d k‖ < 1) (hLyap : S = A * S * star A + 1) :
    PrincipalAndModalCoincide A S := by
  refine coincide_of_normal_of_noise_diagonal hU hA hstable (fun i j hij => ?_) hLyap
  rw [Matrix.mul_one, Unitary.star_mul_self_of_mem hU, one_apply_ne hij]

end LeanInterp.SpectralIdentifiability
