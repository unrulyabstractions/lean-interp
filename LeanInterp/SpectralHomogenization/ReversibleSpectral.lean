import LeanInterp.Common.Spectral

/-!
# Reversible kernels have a spectral decomposition

A kernel `S` on prompts is **reversible** for a positive weight `π` when
`π(x) S(x, y) = π(y) S(y, x)`: the flow from `x` to `y` balances the flow back. A reversible
kernel is self-adjoint for the `π`-weighted inner product `⟪f, g⟫_π = ∑ₓ π(x) f(x) g(x)`, so it
has an orthonormal eigenbasis there. We reach it through the **symmetrization**
`A = D^{1/2} S D^{-1/2}`, with `D = diag(π)`, which is a symmetric matrix. The map
`f ↦ √π f` carries the `π`-weighted norm to the Euclidean norm and `S` to `A`
(`symmetrize_apply_sqrtScale`). This file is the shared helper behind target S2 (b) and S6 (a)
of the spectral design.

* `‖Sᵗ f‖²_π = ∑ₖ λₖ^{2t} ⟪bₖ, √π f⟫²`, with `(λₖ, bₖ)` the eigenpairs of `A`
  (`weightedNormSq_pow_eq_modal`).
* A symmetric operator whose eigenvalues all lie in `[-c, c]` shrinks norms by `c`
  (`norm_apply_le_of_abs_eigenvalues_le`).
* On functions of `π`-mean zero, `S` acts as `A − √π √πᵀ` (`centeredSymmetrize_apply`). So the
  largest absolute eigenvalue of that matrix, the second largest absolute eigenvalue `λ_*` of
  `S`, bounds how fast `S` contracts them (`weightedNormSq_le_of_centered`).

## Main declarations

* `IsReversible`, `symmetrize`, `sqrtScale`, `weightedNormSq`, `centeredSymmetrize`.
* `symmetrize_isHermitian`, `symmetrize_apply_sqrtScale`, `symmetrize_pow_apply_sqrtScale`,
  `norm_sqrtScale_sq`.
* `weightedNormSq_pow_eq_modal`, `norm_apply_le_of_abs_eigenvalues_le`,
  `abs_eigenvalues_le_of_quadratic`, `weightedNormSq_le_of_centered`.
* `lazySwapKernel_sanity`: the lazy swap meets every hypothesis with `c = 1/2`.
-/

namespace LeanInterp.SpectralHomogenization

open Matrix Module InnerProductSpace Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **A reversible kernel** for the weight `π`: `π(x) S(x, y) = π(y) S(y, x)` (detailed balance). -/
def IsReversible (π : X → ℝ) (S : Matrix X X ℝ) : Prop :=
  ∀ x y, π x * S x y = π y * S y x

/-- **The symmetrization** `A = D^{1/2} S D^{-1/2}`: `A(x, y) = √π(x) S(x, y) / √π(y)`. -/
noncomputable def symmetrize (π : X → ℝ) (S : Matrix X X ℝ) : Matrix X X ℝ :=
  of fun x y => √(π x) * S x y / √(π y)

omit [Fintype X] [DecidableEq X] in
/-- **The symmetrization of a reversible kernel is symmetric.** -/
theorem symmetrize_isHermitian {π : X → ℝ} (hπ : ∀ x, 0 < π x) {S : Matrix X X ℝ}
    (hS : IsReversible π S) : (symmetrize π S).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [symmetrize, of_apply, star_trivial]
  have hx := Real.sqrt_pos.2 (hπ x)
  have hy := Real.sqrt_pos.2 (hπ y)
  rw [div_eq_div_iff hx.ne' hy.ne']
  have h := hS y x
  have hxx := Real.mul_self_sqrt (hπ x).le
  have hyy := Real.mul_self_sqrt (hπ y).le
  linear_combination (S y x) * hyy - (S x y) * hxx + h

/-- **The scaling** `f ↦ √π f`, from functions with the `π`-weighted norm to Euclidean space. -/
noncomputable def sqrtScale (π : X → ℝ) (f : X → ℝ) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x => √(π x) * f x

/-- **The `π`-weighted squared norm** `‖f‖²_π = ∑ₓ π(x) f(x)²`. -/
def weightedNormSq (π : X → ℝ) (f : X → ℝ) : ℝ := ∑ x, π x * f x ^ 2

omit [DecidableEq X] in
/-- The scaling carries the weighted norm to the Euclidean norm. -/
theorem norm_sqrtScale_sq {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : X → ℝ) :
    ‖sqrtScale π f‖ ^ 2 = weightedNormSq π f := by
  rw [EuclideanSpace.real_norm_sq_eq, weightedNormSq]
  refine sum_congr rfl fun x _ => ?_
  simp only [sqrtScale, mul_pow, Real.sq_sqrt (hπ x)]

/-- **The symmetrization conjugates the kernel.** `A (√π f) = √π (S f)`. -/
theorem symmetrize_apply_sqrtScale {π : X → ℝ} (hπ : ∀ x, 0 < π x) (S : Matrix X X ℝ)
    (f : X → ℝ) :
    toEuclideanLin (symmetrize π S) (sqrtScale π f) = sqrtScale π (S *ᵥ f) := by
  apply WithLp.ofLp_injective 2
  funext x
  simp only [Matrix.ofLp_toLpLin, sqrtScale, mulVec, dotProduct, symmetrize, of_apply, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hy := (Real.sqrt_pos.2 (hπ y)).ne'
  field_simp

/-- Powers of the symmetrization conjugate powers of the kernel: `Aᵗ (√π f) = √π (Sᵗ f)`. -/
theorem symmetrize_pow_apply_sqrtScale {π : X → ℝ} (hπ : ∀ x, 0 < π x) (S : Matrix X X ℝ)
    (t : ℕ) (f : X → ℝ) :
    (toEuclideanLin (symmetrize π S) ^ t) (sqrtScale π f) = sqrtScale π ((S ^ t) *ᵥ f) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_apply_eq_comp, symmetrize_apply_sqrtScale hπ, ih, pow_succ,
      mulVec_mulVec]

/-- Along an eigenvector of a symmetric operator, powers act by powers of the eigenvalue:
`⟪bₖ, Tᵗ v⟫ = λₖᵗ ⟪bₖ, v⟫`. -/
theorem inner_pow_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)
    (k : Fin n) (t : ℕ) (v : E) :
    ⟪hT.eigenvectorBasis hn k, (T ^ t) v⟫_ℝ =
      hT.eigenvalues hn k ^ t * ⟪hT.eigenvectorBasis hn k, v⟫_ℝ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, hT.inner_eigenvectorBasis_apply hn, ih, pow_succ]
    ring

/-- **The modal expansion of a reversible kernel.** `‖Sᵗ f‖²_π = ∑ₖ λₖ^{2t} ⟪bₖ, √π f⟫²`, where
`(λₖ, bₖ)` are the eigenpairs of the symmetrization. Mode `k` decays by `λₖ²` per step. -/
theorem weightedNormSq_pow_eq_modal {π : X → ℝ} (hπ : ∀ x, 0 < π x) {S : Matrix X X ℝ}
    (hS : IsReversible π S) {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ X) = n) (t : ℕ)
    (f : X → ℝ) :
    weightedNormSq π ((S ^ t) *ᵥ f) =
      ∑ k, ((isSymmetric_toEuclideanLin_iff.2 (symmetrize_isHermitian hπ hS)).eigenvalues hn k ^ 2)
          ^ t * ⟪(isSymmetric_toEuclideanLin_iff.2 (symmetrize_isHermitian hπ hS)).eigenvectorBasis
            hn k, sqrtScale π f⟫_ℝ ^ 2 := by
  set hT := isSymmetric_toEuclideanLin_iff.2 (symmetrize_isHermitian hπ hS)
  rw [← norm_sqrtScale_sq (fun x => (hπ x).le), ← symmetrize_pow_apply_sqrtScale hπ,
    hT.norm_sq_eq_sum hn]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_pow_apply hT hn, mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]

/-- **A spectral bound on the norm.** If every eigenvalue of a symmetric operator lies in
`[-c, c]`, the operator shrinks norms by `c`: `‖T v‖ ≤ c ‖v‖`. -/
theorem norm_apply_le_of_abs_eigenvalues_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : finrank ℝ E = n) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ k, |hT.eigenvalues hn k| ≤ c)
    (v : E) : ‖T v‖ ≤ c * ‖v‖ := by
  have hsq : ‖T v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, hT.norm_sq_eq_sum hn, hT.norm_sq_eq_sum hn, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [hT.inner_eigenvectorBasis_apply hn, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _))
    two_ne_zero).1 hsq

/-- **The centered symmetrization** `A − √π √πᵀ`. It removes the stationary mode `√π`. -/
noncomputable def centeredSymmetrize (π : X → ℝ) (S : Matrix X X ℝ) : Matrix X X ℝ :=
  symmetrize π S - vecMulVec (fun x => √(π x)) fun x => √(π x)

omit [Fintype X] [DecidableEq X] in
/-- The centered symmetrization of a reversible kernel is symmetric. -/
theorem centeredSymmetrize_isHermitian {π : X → ℝ} (hπ : ∀ x, 0 < π x) {S : Matrix X X ℝ}
    (hS : IsReversible π S) : (centeredSymmetrize π S).IsHermitian := by
  refine (symmetrize_isHermitian hπ hS).sub ?_
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp [vecMulVec_apply, mul_comm]

/-- **On mean-zero functions the kernel acts as the centered symmetrization.** If
`∑ₓ π(x) f(x) = 0`, then `(A − √π √πᵀ)(√π f) = √π (S f)`. -/
theorem centeredSymmetrize_apply {π : X → ℝ} (hπ : ∀ x, 0 < π x) (S : Matrix X X ℝ)
    {f : X → ℝ} (hf : ∑ x, π x * f x = 0) :
    toEuclideanLin (centeredSymmetrize π S) (sqrtScale π f) = sqrtScale π (S *ᵥ f) := by
  have hdot : (fun x => √(π x)) ⬝ᵥ (fun x => √(π x) * f x) = 0 := by
    rw [← hf]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hπ x).le]
  rw [centeredSymmetrize, map_sub, LinearMap.sub_apply, symmetrize_apply_sqrtScale hπ]
  apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_sub, Matrix.ofLp_toLpLin]
  rw [vecMulVec_mulVec]
  simp only [sqrtScale] at hdot ⊢
  rw [hdot, MulOpposite.op_zero, zero_smul, sub_zero]

/-- **Eigenvalues from the quadratic form.** If `|⟪v, T v⟫| ≤ c ‖v‖²` for every `v`, every
eigenvalue of the symmetric operator `T` lies in `[-c, c]`. -/
theorem abs_eigenvalues_le_of_quadratic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : finrank ℝ E = n) {c : ℝ} (hq : ∀ v, |⟪v, T v⟫_ℝ| ≤ c * ‖v‖ ^ 2) (k : Fin n) :
    |hT.eigenvalues hn k| ≤ c := by
  have hb : ‖hT.eigenvectorBasis hn k‖ = 1 := (hT.eigenvectorBasis hn).orthonormal.1 k
  have h := hq (hT.eigenvectorBasis hn k)
  rwa [hT.apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq, hb,
    one_pow, mul_one, mul_one] at h

omit [DecidableEq X] in
/-- **S2 (b), the contraction of a reversible kernel on mean-zero functions.** Suppose the
centered symmetrization `A − √π √πᵀ` has quadratic form bounded by `c`:
`|vᵀ (A − √π √πᵀ) v| ≤ c ‖v‖²`. Equivalently, all its eigenvalues lie in `[-c, c]`; the least
such `c` is the second largest absolute eigenvalue `λ_*` of `S`. Then for every `f` of `π`-mean
zero, `‖S f‖²_π ≤ c² ‖f‖²_π`. -/
theorem weightedNormSq_le_of_centered {π : X → ℝ} (hπ : ∀ x, 0 < π x) {S : Matrix X X ℝ}
    (hS : IsReversible π S) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v : X → ℝ, |v ⬝ᵥ (centeredSymmetrize π S *ᵥ v)| ≤ c * (v ⬝ᵥ v))
    {f : X → ℝ} (hf : ∑ x, π x * f x = 0) :
    weightedNormSq π (S *ᵥ f) ≤ c ^ 2 * weightedNormSq π f := by
  classical
  have hT := isSymmetric_toEuclideanLin_iff.2 (centeredSymmetrize_isHermitian hπ hS)
  have hq : ∀ v : EuclideanSpace ℝ X,
      |⟪v, toEuclideanLin (centeredSymmetrize π S) v⟫_ℝ| ≤ c * ‖v‖ ^ 2 := fun v => by
    have h := hc v.ofLp
    have hn2 : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, sq]
    have hin : ⟪v, toEuclideanLin (centeredSymmetrize π S) v⟫_ℝ =
        v.ofLp ⬝ᵥ (centeredSymmetrize π S *ᵥ v.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, star_trivial,
        dotProduct_comm]
    rw [hin, hn2]
    exact h
  have h := norm_apply_le_of_abs_eigenvalues_le hT rfl hc0
    (abs_eigenvalues_le_of_quadratic hT rfl hq) (sqrtScale π f)
  rw [centeredSymmetrize_apply hπ S hf] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, norm_sqrtScale_sq (fun x => (hπ x).le),
    norm_sqrtScale_sq (fun x => (hπ x).le)] at hsq

/-- **The lazy swap** on two prompts with uniform weight: stay with probability `3/4`. -/
noncomputable def lazySwapKernel : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

/-- **Sanity for `weightedNormSq_le_of_centered`.** The lazy swap is reversible for the uniform
weight, and its centered symmetrization has quadratic form `(v₀ − v₁)²/4 ≤ (1/2) ‖v‖²`. So every
hypothesis holds with `c = 1/2`, the second eigenvalue: mean-zero functions shrink by `1/4` in
squared norm per step. -/
theorem lazySwapKernel_sanity :
    IsReversible (fun _ => 1 / 2) lazySwapKernel ∧
      ∀ v : Fin 2 → ℝ, |v ⬝ᵥ (centeredSymmetrize (fun _ => 1 / 2) lazySwapKernel *ᵥ v)| ≤
        1 / 2 * (v ⬝ᵥ v) := by
  refine ⟨fun x y => by fin_cases x <;> fin_cases y <;> norm_num [lazySwapKernel], fun v => ?_⟩
  have hform : v ⬝ᵥ (centeredSymmetrize (fun _ => 1 / 2) lazySwapKernel *ᵥ v) =
      (v 0 - v 1) ^ 2 / 4 := by
    have hs : √((1 : ℝ) / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hs0 : √((1 : ℝ) / 2) ≠ 0 := by positivity
    simp only [centeredSymmetrize, symmetrize, lazySwapKernel, dotProduct, mulVec,
      Fin.sum_univ_two, Matrix.sub_apply, of_apply, vecMulVec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    rw [hs]
    ring
  rw [hform, abs_of_nonneg (by positivity)]
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (v 0 + v 1)]

end LeanInterp.SpectralHomogenization
