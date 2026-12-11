import Mathlib

/-!
# Linear structural causal models

Two papers in this library study linear causal models. Zhu, Garrido Mejia and Janzing
(Section 5) aggregate a linear model `x = A x + n` with a linear map `P`. D'Acunto, Di Lorenzo and
Barbarossa (Sections 4 and 6.1) abstract linear Gaussian models with a matrix `Vᵀ`, where `V` has
orthonormal columns. This file holds the one definition both use.

A **linear structural causal model** has a state space `V`, a noise in the same space, and a
linear **coefficient map** `A`. Its structural equation is `x = A x + n`: each variable is a linear
combination of the variables plus its own noise. A noise entering through a matrix `B`, as in
`x = A x + B n`, is the case of the noise `B n`. For a fixed noise `n`, a **solution** is a state
that satisfies the equation. When `I - A` is invertible, the solution is `(I - A)⁻¹ n`.

An **intervention** changes the equation. In coordinates, a **hard intervention** fixes some
variables to constants, and a **soft intervention** gives some variables new linear mechanisms.
A hard intervention turns a linear model into a linear model with zeroed rows and a new noise
(`isSolution_hard_iff`). A **shift intervention** adds a constant to the noise.

An **abstraction map** is a linear map `P` from the low-level states to the high-level states. It
**commutes** with two linear models when `P A = Ā P`. Then `P` sends solutions to solutions, with
the noise `P n` (`Commutes.isSolution`), and the converse holds as well
(`commutes_iff_isSolution`). A **Stiefel matrix** `V` has orthonormal columns, `Vᵀ V = I`; its
transpose is the abstraction map of a constructive linear causal abstraction.

## Main declarations

* `LinearSCM`, `LinearSCM.mechanism`, `LinearSCM.IsSolution`: the model `x = A x + n`.
* `LinearSCM.identityMinus`, `LinearSCM.existsUnique_isSolution_iff`, `LinearSCM.solutionMap`:
  unique solutions and the solution map `(I - A)⁻¹`.
* `LinearSCM.hard`, `LinearSCM.hardNoise`, `LinearSCM.isSolution_hard_iff`: hard interventions.
* `LinearSCM.soft`, `LinearSCM.soft_mechanism`: soft interventions.
* `LinearSCM.Commutes`, `LinearSCM.Commutes.isSolution`, `LinearSCM.commutes_iff_isSolution`,
  `LinearSCM.Commutes.solutionMap`: abstraction maps.
* `LinearSCM.ofMatrix`, `LinearSCM.commutes_ofMatrix_iff`, `LinearSCM.isSolution_ofMatrix_iff`,
  `LinearSCM.mul_inv_eq_of_commutes`: the matrix form.
* `IsStiefel` and its basic facts: Stiefel matrices.
-/

namespace LeanInterp

open Matrix

/-! ## The model -/

/-- A **linear structural causal model** `x = A x + n`. The state and the noise live in the same
module `V`. The model is the **coefficient map** `A`; the noise is supplied when solving. -/
@[ext]
structure LinearSCM (K : Type*) (V : Type*) [Ring K] [AddCommGroup V] [Module K V] where
  /-- The coefficient map `A`: the linear part of every structural equation. -/
  coeff : V →ₗ[K] V

namespace LinearSCM

variable {K V W U : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

variable (M : LinearSCM K V)

/-- The **mechanism** of the model: from a state `x` and a noise `n`, the new state `A x + n`. -/
def mechanism (x n : V) : V := M.coeff x + n

/-- The mechanism computes `A x + n`. -/
@[simp] theorem mechanism_apply (x n : V) : M.mechanism x n = M.coeff x + n := rfl

/-- The state `x` **solves** the model for the noise `n` when `x = A x + n`. -/
def IsSolution (n x : V) : Prop := x = M.mechanism x n

/-- The map `I - A`. The model has exactly one solution for every noise when it is a bijection. -/
def identityMinus : V →ₗ[K] V := LinearMap.id - M.coeff

/-- `(I - A) x = x - A x`. -/
@[simp] theorem identityMinus_apply (x : V) : M.identityMinus x = x - M.coeff x := rfl

/-- A state solves the model for the noise `n` exactly when `(I - A) x = n`. -/
theorem isSolution_iff {n x : V} : M.IsSolution n x ↔ M.identityMinus x = n := by
  rw [IsSolution, mechanism_apply, identityMinus_apply, sub_eq_iff_eq_add']

/-- For every state `x` there is a noise that makes it a solution: the noise `(I - A) x`. -/
theorem isSolution_identityMinus (x : V) : M.IsSolution (M.identityMinus x) x :=
  M.isSolution_iff.2 rfl

/-- **Unique solvability.** The model has exactly one solution for every noise exactly when
`I - A` is a bijection. -/
theorem existsUnique_isSolution_iff :
    (∀ n, ∃! x, M.IsSolution n x) ↔ Function.Bijective M.identityMinus := by
  simp only [isSolution_iff]
  exact ⟨fun h ↦ Function.bijective_iff_existsUnique _ |>.2 h,
    fun h ↦ (Function.bijective_iff_existsUnique _).1 h⟩

/-- The **solution map** `(I - A)⁻¹`, when `I - A` is a bijection: it sends a noise to the
unique solution for that noise. -/
noncomputable def solutionMap (h : Function.Bijective M.identityMinus) : V ≃ₗ[K] V :=
  (LinearEquiv.ofBijective M.identityMinus h).symm

/-- `I - A` sends the solution for the noise `n` back to `n`. -/
@[simp] theorem identityMinus_solutionMap (h : Function.Bijective M.identityMinus) (n : V) :
    M.identityMinus (M.solutionMap h n) = n :=
  (LinearEquiv.ofBijective M.identityMinus h).apply_symm_apply n

/-- The solution map gives a solution. -/
theorem isSolution_solutionMap (h : Function.Bijective M.identityMinus) (n : V) :
    M.IsSolution n (M.solutionMap h n) :=
  M.isSolution_iff.2 (M.identityMinus_solutionMap h n)

/-- Every solution for the noise `n` is the one the solution map gives. -/
theorem eq_solutionMap (h : Function.Bijective M.identityMinus) {n x : V}
    (hx : M.IsSolution n x) : x = M.solutionMap h n :=
  h.1 (by rw [identityMinus_solutionMap, M.isSolution_iff.1 hx])

/-! ## Interventions -/

/-- A **shift intervention** `x ↦ x + δ` after the mechanism solves the model with the noise
`n + δ`: the shifted equation `x = (A x + n) + δ` is the equation for the shifted noise. -/
theorem isSolution_shift_iff {n δ x : V} :
    x = M.mechanism x n + δ ↔ M.IsSolution (n + δ) x := by
  rw [IsSolution, mechanism_apply, mechanism_apply, add_assoc]

section Coordinates

variable {ι : Type*}

/-- The linear map that keeps the coordinates a partial setting `s` leaves free and sets the
coordinates it fixes to zero. A fixed coordinate is one with `s i = some c`. -/
def keepFree (s : ι → Option K) : (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.pi fun i ↦ (s i).elim (LinearMap.proj i) fun _ ↦ 0

/-- `keepFree s` keeps a free coordinate and zeroes a fixed one. -/
@[simp] theorem keepFree_apply (s : ι → Option K) (x : ι → K) (i : ι) :
    keepFree s x i = (s i).elim (x i) fun _ ↦ 0 := by
  simp only [keepFree, LinearMap.pi_apply]
  cases s i <;> rfl

variable (M : LinearSCM K (ι → K))

/-- The **hard intervention** with syntax `s`, as a linear model: the rows of `A` for the fixed
variables are zeroed. Together with the noise `hardNoise s n`, it gives the equations
`x_i = c` for each fixed variable and `x_i = (A x + n)_i` for each free one. -/
def hard (s : ι → Option K) : LinearSCM K (ι → K) := ⟨keepFree s ∘ₗ M.coeff⟩

/-- The noise of the hard intervention with syntax `s`: the fixed value on each fixed variable,
the old noise on each free one. -/
def hardNoise (s : ι → Option K) (n : ι → K) : ι → K := fun i ↦ (s i).getD (n i)

/-- The mechanism of the hard intervention gives the fixed value on a fixed variable and the old
mechanism on a free one. -/
theorem hard_mechanism (s : ι → Option K) (x n : ι → K) (i : ι) :
    (M.hard s).mechanism x (hardNoise s n) i = (s i).getD (M.mechanism x n i) := by
  simp only [hard, hardNoise, mechanism_apply, LinearMap.comp_apply, Pi.add_apply,
    keepFree_apply]
  cases s i <;> simp

/-- **Solutions under a hard intervention.** A state solves the intervened model exactly when it
takes the fixed value on every fixed variable and satisfies the old equation on every free one. -/
theorem isSolution_hard_iff (s : ι → Option K) (n x : ι → K) :
    (M.hard s).IsSolution (hardNoise s n) x ↔ ∀ i, x i = (s i).getD (M.mechanism x n i) := by
  rw [IsSolution, funext_iff]
  simp only [hard_mechanism]

/-- The **soft intervention** with syntax `r`: each targeted variable `i` gets the new linear
mechanism `r i`, and keeps its additive noise. The other rows of `A` are unchanged. -/
def soft (r : ι → Option ((ι → K) →ₗ[K] K)) : LinearSCM K (ι → K) :=
  ⟨LinearMap.pi fun i ↦ (r i).getD (LinearMap.proj i ∘ₗ M.coeff)⟩

/-- The mechanism of the soft intervention: the new linear mechanism plus the noise on a targeted
variable, the old mechanism on the others. -/
theorem soft_mechanism (r : ι → Option ((ι → K) →ₗ[K] K)) (x n : ι → K) (i : ι) :
    (M.soft r).mechanism x n i = (r i).elim (M.mechanism x n i) fun f ↦ f x + n i := by
  simp only [soft, mechanism_apply, Pi.add_apply, LinearMap.pi_apply]
  cases r i <;> rfl

end Coordinates

/-! ## Abstraction maps -/

/-- The linear abstraction map `P` **commutes** with the low-level model `M` (coefficients `A`)
and the high-level model `M'` (coefficients `Ā`) when `P A = Ā P`. Then abstracting and applying
the mechanism can be done in either order. -/
def Commutes (P : V →ₗ[K] W) (M : LinearSCM K V) (M' : LinearSCM K W) : Prop :=
  P ∘ₗ M.coeff = M'.coeff ∘ₗ P

variable {M} {M' : LinearSCM K W} {P : V →ₗ[K] W}

/-- A commuting abstraction map sends the low-level mechanism to the high-level mechanism, with
the abstracted noise: `P (A x + n) = Ā (P x) + P n`. -/
theorem Commutes.mechanism (h : Commutes P M M') (x n : V) :
    P (M.mechanism x n) = M'.mechanism (P x) (P n) := by
  simp only [mechanism_apply, map_add]
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply]

/-- **A commuting abstraction map sends solutions to solutions.** If `x` solves the low-level
model for the noise `n`, then `P x` solves the high-level model for the noise `P n`. -/
theorem Commutes.isSolution (h : Commutes P M M') {n x : V} (hx : M.IsSolution n x) :
    M'.IsSolution (P n) (P x) := by
  rw [IsSolution, ← h.mechanism, ← hx]

/-- **The precise condition.** The abstraction map `P` sends every low-level solution to a
high-level solution, with the abstracted noise, exactly when it commutes: `P A = Ā P`. For the
converse, every state `x` solves the low-level model for the noise `(I - A) x`. -/
theorem commutes_iff_isSolution :
    Commutes P M M' ↔ ∀ n x, M.IsSolution n x → M'.IsSolution (P n) (P x) := by
  refine ⟨fun h n x ↦ h.isSolution, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  have hx := h _ x (M.isSolution_identityMinus x)
  rw [IsSolution, mechanism_apply, identityMinus_apply, map_sub] at hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have h0 : P (M.coeff x) - M'.coeff (P x) = 0 := by
    rw [← sub_eq_zero.2 hx]; abel
  exact sub_eq_zero.1 h0

/-- A commuting abstraction map intertwines `I - A` and `I - Ā`. -/
theorem Commutes.identityMinus (h : Commutes P M M') :
    P ∘ₗ M.identityMinus = M'.identityMinus ∘ₗ P := by
  unfold Commutes at h
  rw [LinearSCM.identityMinus, LinearSCM.identityMinus, LinearMap.comp_sub, LinearMap.sub_comp, h,
    LinearMap.comp_id, LinearMap.id_comp]

/-- **Solving commutes with abstracting.** If both models are uniquely solvable, the abstraction
of the low-level solution for the noise `n` is the high-level solution for the noise `P n`:
`P (I - A)⁻¹ = (I - Ā)⁻¹ P`. -/
theorem Commutes.solutionMap (h : Commutes P M M') (hM : Function.Bijective M.identityMinus)
    (hM' : Function.Bijective M'.identityMinus) (n : V) :
    P (M.solutionMap hM n) = M'.solutionMap hM' (P n) :=
  M'.eq_solutionMap hM' (h.isSolution (M.isSolution_solutionMap hM n))

/-- The identity map commutes with a model and itself. -/
theorem commutes_id (M : LinearSCM K V) : Commutes LinearMap.id M M := by
  simp [Commutes]

/-- Commuting abstraction maps compose: if `P` commutes with `M`, `M'` and `Q` commutes with
`M'`, `M''`, then `Q P` commutes with `M`, `M''`. -/
theorem Commutes.comp {M'' : LinearSCM K U} {Q : W →ₗ[K] U} (hP : Commutes P M M')
    (hQ : Commutes Q M' M'') : Commutes (Q ∘ₗ P) M M'' := by
  unfold Commutes at *
  rw [LinearMap.comp_assoc, hP, ← LinearMap.comp_assoc, hQ, LinearMap.comp_assoc]

/-! ## Matrices -/

section Matrices

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The linear model `x = A x + n` given by a square matrix `A`. -/
def ofMatrix (A : Matrix ι ι R) : LinearSCM R (ι → R) := ⟨Matrix.mulVecLin A⟩

/-- The coefficient map of `ofMatrix A` multiplies by `A`. -/
@[simp] theorem ofMatrix_coeff_apply (A : Matrix ι ι R) (x : ι → R) :
    (ofMatrix A).coeff x = A *ᵥ x := rfl

/-- For matrices, commuting is the matrix identity `P A = Ā P`. -/
theorem commutes_ofMatrix_iff (P : Matrix κ ι R) (A : Matrix ι ι R) (A' : Matrix κ κ R) :
    Commutes (Matrix.mulVecLin P) (ofMatrix A) (ofMatrix A') ↔ P * A = A' * P := by
  rw [Commutes, ofMatrix, ofMatrix, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
  exact ⟨fun h ↦ Matrix.ext_iff_mulVec.2 fun v ↦ LinearMap.congr_fun h v, fun h ↦ h ▸ rfl⟩

/-- When `I - A` is invertible, `x` solves the matrix model for the noise `n` exactly when
`x = (I - A)⁻¹ n`. -/
theorem isSolution_ofMatrix_iff [DecidableEq ι] {A : Matrix ι ι R} (hA : IsUnit (1 - A).det)
    (n x : ι → R) :
    (ofMatrix A).IsSolution n x ↔ x = (1 - A)⁻¹ *ᵥ n := by
  have hI : ∀ y, (ofMatrix A).identityMinus y = (1 - A) *ᵥ y := fun y ↦ by
    simp [sub_mulVec]
  rw [isSolution_iff, hI]
  constructor
  · rintro rfl
    rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]

/-- **Solving commutes with abstracting, for matrices.** If `P A = Ā P` and `I - A`, `I - Ā` are
invertible, then `P (I - A)⁻¹ = (I - Ā)⁻¹ P`. -/
theorem mul_inv_eq_of_commutes [DecidableEq ι] [DecidableEq κ] {P : Matrix κ ι R}
    {A : Matrix ι ι R} {A' : Matrix κ κ R}
    (h : P * A = A' * P) (hA : IsUnit (1 - A).det) (hA' : IsUnit (1 - A').det) :
    P * (1 - A)⁻¹ = (1 - A')⁻¹ * P := by
  have key : P * (1 - A) = (1 - A') * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_one, Matrix.one_mul]
  calc P * (1 - A)⁻¹
      = (1 - A')⁻¹ * ((1 - A') * P) * (1 - A)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hA', Matrix.one_mul]
    _ = (1 - A')⁻¹ * P * ((1 - A) * (1 - A)⁻¹) := by
        rw [← key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (1 - A')⁻¹ * P := by rw [mul_nonsing_inv _ hA, Matrix.mul_one]

end Matrices

end LinearSCM

/-! ## Stiefel matrices -/

/-- The real matrix `V ∈ ℝ^{ℓ×h}` lies on the **Stiefel manifold** `St(ℓ, h)`: its columns are
orthonormal, `Vᵀ V = I_h`. Read as an embedding of `h` high-level variables into `ℓ` low-level
ones, this says that abstracting an embedded state with `Vᵀ` gives it back. -/
def IsStiefel {ℓ h : ℕ} (V : Matrix (Fin ℓ) (Fin h) ℝ) : Prop := Vᵀ * V = 1

namespace IsStiefel

variable {ℓ m h : ℕ}

/-- Abstracting an embedded vector gives it back: `Vᵀ (V y) = y`. -/
theorem transpose_mulVec_mulVec {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V)
    (y : Fin h → ℝ) : Vᵀ *ᵥ (V *ᵥ y) = y := by
  rw [mulVec_mulVec, hV, one_mulVec]

/-- A Stiefel embedding is injective. -/
theorem mulVec_injective {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V) :
    Function.Injective (V *ᵥ ·) := fun y z hyz ↦ by
  simpa [hV.transpose_mulVec_mulVec] using congrArg (Vᵀ *ᵥ ·) hyz

/-- The abstraction `Vᵀ` of a Stiefel embedding is onto: `y` is the abstraction of `V y`. -/
theorem transpose_mulVec_surjective {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V) :
    Function.Surjective (Vᵀ *ᵥ ·) :=
  fun y ↦ ⟨V *ᵥ y, hV.transpose_mulVec_mulVec y⟩

/-- Stiefel matrices compose: if `V₁ ∈ St(ℓ, m)` and `V₂ ∈ St(m, h)` then `V₁ V₂ ∈ St(ℓ, h)`. -/
theorem mul {V₁ : Matrix (Fin ℓ) (Fin m) ℝ} {V₂ : Matrix (Fin m) (Fin h) ℝ}
    (h₁ : IsStiefel V₁) (h₂ : IsStiefel V₂) : IsStiefel (V₁ * V₂) := by
  unfold IsStiefel at *
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₁ᵀ, h₁, Matrix.one_mul, h₂]

/-- The identity is a Stiefel matrix. -/
theorem one : IsStiefel (1 : Matrix (Fin h) (Fin h) ℝ) := by
  simp [IsStiefel]

/-- A Stiefel matrix `V ∈ St(ℓ, h)` has at least as many rows as columns: `h ≤ ℓ`. -/
theorem le {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V) : h ≤ ℓ := by
  have h1 : (Vᵀ * V).rank = h := by rw [hV, rank_one, Fintype.card_fin]
  have h2 := Matrix.rank_mul_le_right Vᵀ V
  have h3 := Matrix.rank_le_card_height V
  simp only [Fintype.card_fin] at h3
  omega

end IsStiefel

/-! ## Matrices as maps of Euclidean spaces -/

section EuclideanMaps

variable {ℓ m h : ℕ}

/-- The map of a product of matrices is the composite of their maps. -/
theorem toEuclideanLin_mul_apply (A : Matrix (Fin ℓ) (Fin m) ℝ) (B : Matrix (Fin m) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin h)) :
    toEuclideanLin (A * B) y = toEuclideanLin A (toEuclideanLin B y) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-- The transpose of a real matrix is the adjoint of its map between Euclidean spaces:
`⟪y, Vᵀ x⟫ = ⟪V y, x⟫`. -/
theorem inner_toEuclideanLin_transpose (V : Matrix (Fin ℓ) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin ℓ)) :
    inner ℝ y (toEuclideanLin Vᵀ x) = inner ℝ (toEuclideanLin V y) x := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-- **Abstracting an embedded vector gives it back** for a Stiefel embedding: `Vᵀ (V y) = y`. -/
theorem IsStiefel.toEuclideanLin_transpose_apply {V : Matrix (Fin ℓ) (Fin h) ℝ}
    (hV : IsStiefel V) (y : EuclideanSpace ℝ (Fin h)) :
    toEuclideanLin Vᵀ (toEuclideanLin V y) = y := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, hV.transpose_mulVec_mulVec]

/-- **A Stiefel embedding keeps lengths:** `‖V y‖ = ‖y‖` when `Vᵀ V = I`. -/
theorem IsStiefel.norm_toEuclideanLin {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V)
    (y : EuclideanSpace ℝ (Fin h)) : ‖toEuclideanLin V y‖ = ‖y‖ := by
  have hsq : ‖toEuclideanLin V y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_transpose, hV.toEuclideanLin_transpose_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

end EuclideanMaps

end LeanInterp
