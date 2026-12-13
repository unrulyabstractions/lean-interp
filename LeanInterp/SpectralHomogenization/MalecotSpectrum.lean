import LeanInterp.SpectralHomogenization.Malecot
import LeanInterp.SpectralHomogenization.PooledDrift

/-!
# The spectrum of the Malécot operator

The Malécot operator `L_M(H) = S (H − M⁻¹ Diag H) Sᵀ` drives the expected disagreement matrix of
the self-consuming chain (`Malecot.lean`). Its spectrum separates two time scales. This is the
design's target S8.

* **The pooled functional** (S8(a)). Weighting by `π πᵀ` reads off the pooled diversity. One
  step lowers it by exactly `M⁻¹ ∑ᵤ π(u)² H(u, u)`. This is the pooled drift law in matrix form.
* **Infinite samples** (S8(b)). With `M = ∞` the operator is `H ↦ S H Sᵀ`, the Kronecker square
  `S ⊗ S` acting on `vec H`. Products of eigenpairs of `S` are eigenpairs of it. The all-ones
  matrix is fixed, and `π πᵀ` is a left eigenvector with eigenvalue `1`. For finite `M` the
  operator is this one minus a perturbation of size `1/M`.
* **The antisymmetric eigenvectors** (S8(d)). For every eigenpair `S φ = λ φ`, the matrix
  `φ 1ᵀ − 1 φᵀ` is an exact eigenvector of `L_M` with eigenvalue `λ`, for every `M`. Its diagonal
  is zero, so refitting does not touch it. No disagreement matrix takes this direction: a
  disagreement matrix is symmetric.
* **The top eigenvalue on symmetric matrices** (S8(d), open). Numerically it is
  `1 − ∑π²/M + O(1/M²)`. This needs a simple-eigenvalue perturbation result that Mathlib lacks.
  We state it as `MalecotTopEigenvalue`. The provable substitute is the effective-size bracket
  of `EffectiveSize.lean`.

The exchangeable case S8(c) is `exchangeable_within_between_matrix`.

## Main declarations

* `pooled_sandwich`, `malecot_pooled`: S8(a).
* `malecotOp_eq_sub`, `malecot_infinite_kron`, `malecot_infinite_eigen`, `malecot_infinite_ones`:
  S8(b).
* `antisymmMatrix`, `malecot_antisymm_eigen`, `antisymmMatrix_eq_disagreement`: S8(d).
* `MalecotTopEigenvalue`: S8(d), open.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ} {S : Matrix X X ℝ}

/-! ### S8(a): the pooled functional -/

omit [DecidableEq X] in
/-- A sandwich `S A Sᵀ`, entry by entry: `∑ᵤ ∑ᵥ S(x, u) S(x', v) A(u, v)`. -/
theorem sandwich_apply (A : Matrix X X ℝ) (x x' : X) :
    (S * A * S.transpose) x x' = ∑ u, ∑ v, S x u * S x' v * A u v := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

omit [DecidableEq X] in
/-- **A stationary sandwich keeps the `π πᵀ` total**: if `π S = π`, then
`∑ₓ ∑ₓ' π(x) π(x') (S A Sᵀ)(x, x') = ∑ᵤ ∑ᵥ π(u) π(v) A(u, v)`. -/
theorem pooled_sandwich {π : X → ℝ} (hπS : Matrix.vecMul π S = π) (A : Matrix X X ℝ) :
    ∑ x, ∑ x', π x * π x' * (S * A * S.transpose) x x' = ∑ u, ∑ v, π u * π v * A u v := by
  have hcol : ∀ u, ∑ x, π x * S x u = π u := fun u => by
    simpa only [Matrix.vecMul, dotProduct] using congrFun hπS u
  have hpt : ∀ u v, ∑ x, ∑ x', π x * π x' * (S x u * S x' v * A u v) = π u * π v * A u v :=
    fun u v => by
      rw [← hcol u, ← hcol v, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun x' _ => by ring
  simp only [sandwich_apply, mul_sum]
  rw [sum_congr rfl fun x _ => (sum_sum_sum_comm _).symm, ← sum_sum_sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hpt u v

/-- **The pooled functional of one Malécot step** (S8(a)): if `π S = π`, then
`⟨π πᵀ, L_M H⟩ = ⟨π πᵀ, H⟩ − M⁻¹ ∑ᵤ π(u)² H(u, u)`. -/
theorem malecot_pooled {π : X → ℝ} (hπS : Matrix.vecMul π S = π) (H : Matrix X X ℝ) :
    ∑ x, ∑ x', π x * π x' * malecotOp S M H x x' =
      ∑ x, ∑ x', π x * π x' * H x x' - 1 / M * ∑ u, π u ^ 2 * H u u := by
  have hentry : ∀ u v, π u * π v * (H - (M : ℝ)⁻¹ • Matrix.diagonal (Matrix.diag H)) u v =
      π u * π v * H u v - if u = v then 1 / M * (π u ^ 2 * H u u) else 0 := fun u v => by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diag_apply,
      smul_eq_mul]
    split_ifs with h
    · subst h
      ring
    · ring
  change ∑ x, ∑ x', π x * π x' *
      (S * (H - (M : ℝ)⁻¹ • Matrix.diagonal (Matrix.diag H)) * S.transpose) x x' = _
  rw [pooled_sandwich hπS]
  simp only [hentry, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]

/-! ### S8(b): infinite samples -/

/-- **The Malécot operator is the infinite-sample operator minus a `1/M` perturbation**:
`L_M H = S H Sᵀ − M⁻¹ S (Diag H) Sᵀ`. -/
theorem malecotOp_eq_sub (H : Matrix X X ℝ) :
    malecotOp S M H = S * H * S.transpose -
      (M : ℝ)⁻¹ • (S * Matrix.diagonal (Matrix.diag H) * S.transpose) := by
  simp only [malecotOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq X] in
/-- **The infinite-sample operator is the Kronecker square** (S8(b)):
`vec(S H Sᵀ) = (S ⊗ S) vec H`. -/
theorem malecot_infinite_kron (H : Matrix X X ℝ) (x x' : X) :
    (S * H * S.transpose) x x' =
      (Matrix.kroneckerMap (· * ·) S S).mulVec (fun uv : X × X => H uv.1 uv.2) (x, x') := by
  rw [sandwich_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

omit [DecidableEq X] in
/-- **Products of eigenpairs are eigenpairs** (S8(b)). If `S φ = λ φ` and `S ψ = μ ψ`, then
`S (φ ψᵀ) Sᵀ = λ μ (φ ψᵀ)`. Applied to an eigenbasis of `S`, this gives an eigenpair of the
infinite-sample operator with eigenvalue `λ_j λ_k` for each pair `(j, k)`. We do not prove here
that these exhaust its spectrum. -/
theorem malecot_infinite_eigen {φ ψ : X → ℝ} {l m : ℝ} (hφ : S.mulVec φ = l • φ)
    (hψ : S.mulVec ψ = m • ψ) :
    S * Matrix.vecMulVec φ ψ * S.transpose = (l * m) • Matrix.vecMulVec φ ψ := by
  ext x x'
  have h1 := congrFun hφ x
  have h2 := congrFun hψ x'
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [sandwich_apply]
  have hsplit : ∑ u, ∑ v, S x u * S x' v * Matrix.vecMulVec φ ψ u v =
      (∑ u, S x u * φ u) * ∑ v, S x' v * ψ v := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      rw [Matrix.vecMulVec_apply]
      ring
  rw [hsplit, h1, h2, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- **The all-ones matrix is fixed** by the infinite-sample operator when `S` is
row-stochastic (S8(b)). Its left partner is `π πᵀ` (`pooled_sandwich`). -/
theorem malecot_infinite_ones (hS : S ∈ Matrix.rowStochastic ℝ X) :
    S * Matrix.vecMulVec (1 : X → ℝ) 1 * S.transpose = Matrix.vecMulVec (1 : X → ℝ) 1 := by
  have h1 : S.mulVec (1 : X → ℝ) = (1 : ℝ) • 1 := by rw [one_smul]; exact hS.2
  rw [malecot_infinite_eigen h1 h1, one_mul, one_smul]

/-! ### S8(d): the antisymmetric eigenvectors -/

/-- **The antisymmetric matrix** `φ 1ᵀ − 1 φᵀ` of a vector `φ`: its entry `(x, y)` is
`φ(x) − φ(y)`. Its diagonal is zero. -/
def antisymmMatrix (φ : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => φ x - φ y

/-- **An exact eigenvector of the Malécot operator for every `M`** (S8(d)). If `S φ = λ φ` and
the rows of `S` add up to `1`, then `L_M(φ 1ᵀ − 1 φᵀ) = λ (φ 1ᵀ − 1 φᵀ)`. The diagonal is zero,
so the refitting term vanishes. -/
theorem malecot_antisymm_eigen (hS : ∀ x, ∑ u, S x u = 1) {φ : X → ℝ} {l : ℝ}
    (hφ : S.mulVec φ = l • φ) : malecotOp S M (antisymmMatrix φ) = l • antisymmMatrix φ := by
  ext x y
  have hx := congrFun hφ x
  have hy := congrFun hφ y
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hx hy
  rw [malecotOp_apply]
  simp only [antisymmMatrix, Matrix.of_apply, sub_self, zero_div, ite_self, sub_zero,
    Matrix.smul_apply, smul_eq_mul]
  have hsplit : ∑ u, ∑ v, S x u * S y v * (φ u - φ v) =
      (∑ u, S x u * φ u) * ∑ v, S y v - (∑ u, S x u) * ∑ v, S y v * φ v := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [hsplit, hx, hy, hS x, hS y]
  ring

omit [Fintype X] [DecidableEq X] in
/-- **No disagreement matrix is a nonzero antisymmetric matrix.** If `φ 1ᵀ − 1 φᵀ` equals the
disagreement matrix of some state, then `φ` is constant and the matrix is zero. So the chain
never excites the eigenvalue `λ` of `malecot_antisymm_eigen`. -/
theorem antisymmMatrix_eq_disagreement {n : ℕ} {φ : X → ℝ} {q : X → Fin n → ℝ}
    (h : antisymmMatrix φ = disagreement q) (x y : X) : φ x = φ y := by
  have hxy := congrFun (congrFun h x) y
  have hyx := congrFun (congrFun h y) x
  rw [disagreement_symm q y x] at hyx
  simp only [antisymmMatrix, Matrix.of_apply] at hxy hyx
  linarith

/-- **Sanity check for S8(d)**. The lazy filter `[[3/4, 1/4], [1/4, 3/4]]` has the eigenpair
`S (1, −1) = (1/2) (1, −1)`. Its antisymmetric matrix is nonzero and is an eigenvector of `L_M`
with eigenvalue `1/2`, for every `M`. -/
theorem lazyPair_antisymm_eigen :
    antisymmMatrix ![(1 : ℝ), -1] ≠ 0 ∧
      malecotOp lazyPairFilter M (antisymmMatrix ![(1 : ℝ), -1]) =
        (1 / 2 : ℝ) • antisymmMatrix ![(1 : ℝ), -1] := by
  have hrows : ∀ x, ∑ u, lazyPairFilter x u = 1 :=
    Matrix.sum_row_of_mem_rowStochastic lazyPairFilter_rowStochastic
  have heig : lazyPairFilter.mulVec ![(1 : ℝ), -1] = (1 / 2 : ℝ) • ![(1 : ℝ), -1] := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, lazyPairFilter, Fin.sum_univ_two]
  refine ⟨fun h => ?_, malecot_antisymm_eigen hrows heig⟩
  have := congrFun (congrFun h 0) 1
  norm_num [antisymmMatrix] at this

/-! ### S8(d): the top eigenvalue, open -/

/-- **The top eigenvalue of the Malécot operator on symmetric matrices** (S8(d), open). Let `S`
be primitive and row-stochastic, with positive stationary weights `π`. Then there is a constant
`C` such that for every `M ≥ 1` the operator has a real eigenvalue `μ_M` on a nonzero symmetric
matrix, every real eigenvalue on a nonzero symmetric matrix is at most `μ_M` in absolute value,
and `|μ_M − (1 − ∑π²/M)| ≤ C/M²`.

The design checked it numerically. With eigenvalues `(1, 0.7, 0.4)` and `∑π² = 0.375`, the top
eigenvalue is `0.92958, 0.98152, 0.99626, 0.99963` at `M = 5, 20, 100, 1000`, against
`1 − 0.375/M`. The first-order coefficient needs a simple-eigenvalue perturbation result that
Mathlib lacks. The proved substitute is the bracket `pooled_lower_bracket` and
`pooled_upper_bracket_of_doeblin`. -/
def MalecotTopEigenvalue : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (π : X → ℝ),
    S ∈ Matrix.rowStochastic ℝ X → Matrix.vecMul π S = π → IsProbabilityVector π →
    (∀ x, 0 < π x) → (∃ k : ℕ, ∀ x u, 0 < (S ^ k) x u) →
    ∃ C : ℝ, ∀ M : ℕ, 0 < M → ∃ μ : ℝ,
      (∃ H : Matrix X X ℝ, H.IsSymm ∧ H ≠ 0 ∧ malecotOp S M H = μ • H) ∧
      (∀ (μ' : ℝ) (H' : Matrix X X ℝ), H'.IsSymm → H' ≠ 0 → malecotOp S M H' = μ' • H' →
        |μ'| ≤ μ) ∧
      |μ - (1 - (∑ x, π x ^ 2) / M)| ≤ C / (M : ℝ) ^ 2

end LeanInterp.SpectralHomogenization
