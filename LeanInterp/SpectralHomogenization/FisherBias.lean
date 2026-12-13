import LeanInterp.SpectralHomogenization.KernelGD

/-!
# Output-side spectral bias of cross-entropy: rare outputs are learned last

A model at one prompt has a law `p` on outputs. Fine-tuning it toward a target law `q` with the
cross-entropy loss and a softmax layer moves `p`. Near `p` the move is linear. In probability
space the linearized update is

  `dp_{t+1} = dp_t − η F (dp_t − (q − p))`,   `F = diag(p) − p pᵀ`,

where `F` is the **Fisher matrix** of the softmax at `p`. We prove target S13 (a) and (c) of the
spectral design, and the first part of (b).

* **It is kernel gradient descent with kernel `F`** (`linearCE`, `linearCE_succ`). So each
  eigenvector of `F` is fitted on its own clock (`linearCE_mode`, from `kernelGD_mode`).
* **Total mass never moves.** `F 1 = 0` (`fisherMatrix_mulVec_one`), so the update keeps the
  total of `dp` at zero (`linearCE_sum_eq_zero`). The vector `1` is the eigenvector with
  eigenvalue `0`.
* **Rare outputs are learned last.** The quadratic form of `F` is `∑ pᵢ uᵢ² − (∑ pᵢ uᵢ)²`
  (`fisher_quadratic`). On a direction `u` supported on outputs of probability at most `ε` it is
  at most `ε ‖u‖²` (`fisher_rayleigh_le`). So an eigenvector supported on the tail has
  eigenvalue at most `ε`, and is fitted at most as fast as a mode of eigenvalue `ε`
  (`fisher_tail_fitFraction_le`). A model fine-tuned for finite time stays peakier than a
  flatter target on its tail.

The linearization is local, at one prompt, with a tabular softmax. Full interlacing of the
eigenvalues of `F` with the sorted `pᵢ` (S13 (b)) is left open.

## Main declarations

* `fisherMatrix`, `fisherMatrix_mulVec_one`, `fisher_quadratic`, `fisher_quadratic_nonneg`,
  `fisher_rayleigh_le`.
* `linearCE`, `linearCE_succ`, `linearCE_mode`, `linearCE_sum_eq_zero`,
  `fisher_tail_fitFraction_le`.
-/

namespace LeanInterp.SpectralHomogenization

open Matrix Module InnerProductSpace Finset

variable {ι : Type*} [DecidableEq ι]

/-- **The Fisher matrix** `F = diag(p) − p pᵀ` of a softmax at the law `p`. It is the Jacobian of
the softmax, and the kernel of the linearized cross-entropy update in probability space. -/
def fisherMatrix (p : ι → ℝ) : Matrix ι ι ℝ := diagonal p - vecMulVec p p

/-- The Fisher matrix is symmetric. -/
theorem fisherMatrix_isHermitian (p : ι → ℝ) : (fisherMatrix p).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [fisherMatrix, Matrix.sub_apply, diagonal_apply, vecMulVec_apply, star_trivial]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte, mul_comm]

variable [Fintype ι]

/-- The Fisher matrix applied to a vector: `(F u)ᵢ = pᵢ uᵢ − pᵢ ∑ⱼ pⱼ uⱼ`. -/
theorem fisherMatrix_mulVec (p u : ι → ℝ) (i : ι) :
    (fisherMatrix p *ᵥ u) i = p i * u i - p i * ∑ j, p j * u j := by
  rw [fisherMatrix, Matrix.sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← mul_sum]

/-- **S13 (b), the zero mode.** For a law `p`, the Fisher matrix kills the constant vector. So
`1` is an eigenvector with eigenvalue `0`, and the update never changes the total mass. -/
theorem fisherMatrix_mulVec_one {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    fisherMatrix p *ᵥ (fun _ => 1) = 0 := by
  funext i
  simp [fisherMatrix_mulVec, hp]

/-- **The quadratic form of the Fisher matrix**: `uᵀ F u = ∑ pᵢ uᵢ² − (∑ pᵢ uᵢ)²`. For a law `p`
it is the variance of `u` under `p`. -/
theorem fisher_quadratic (p u : ι → ℝ) :
    u ⬝ᵥ (fisherMatrix p *ᵥ u) = ∑ i, p i * u i ^ 2 - (∑ i, p i * u i) ^ 2 := by
  simp only [dotProduct, fisherMatrix_mulVec, mul_sub, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · rw [sq, sum_mul]
    exact sum_congr rfl fun i _ => by ring

/-- **The Fisher matrix is positive semidefinite** at a law: a variance is nonnegative. -/
theorem fisher_quadratic_nonneg {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (u : ι → ℝ) : 0 ≤ u ⬝ᵥ (fisherMatrix p *ᵥ u) := by
  set m := ∑ i, p i * u i
  have hvar : ∑ i, p i * u i ^ 2 - m ^ 2 = ∑ i, p i * (u i - m) ^ 2 := by
    have hexp : ∀ i, p i * (u i - m) ^ 2 = p i * u i ^ 2 - 2 * m * (p i * u i) + m ^ 2 * p i :=
      fun i => by ring
    rw [sum_congr rfl fun i _ => hexp i, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, hp]
    ring
  rw [fisher_quadratic, hvar]
  exact sum_nonneg fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)

/-- **S13 (c), the Rayleigh bound.** If `u` lives on outputs of probability at most `ε`, then
`uᵀ F u ≤ ε ‖u‖²`. The correction toward a target on rare outputs sees a small kernel. -/
theorem fisher_rayleigh_le {p : ι → ℝ} {u : ι → ℝ} {ε : ℝ}
    (hsupp : ∀ i, u i ≠ 0 → p i ≤ ε) :
    u ⬝ᵥ (fisherMatrix p *ᵥ u) ≤ ε * ∑ i, u i ^ 2 := by
  rw [fisher_quadratic, mul_sum]
  have hterm : ∀ i, p i * u i ^ 2 ≤ ε * u i ^ 2 := fun i => by
    by_cases h : u i = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hsupp i h) (sq_nonneg _)
  have := sum_le_sum fun i (_ : i ∈ univ) => hterm i
  nlinarith [sq_nonneg (∑ i, p i * u i)]

/-! ### The linearized update is kernel gradient descent -/

/-- **The linearized cross-entropy update**, as kernel gradient descent with the Fisher matrix
as kernel and the target `q − p`, from `dp_0 = 0`. -/
noncomputable def linearCE (p q : ι → ℝ) (η : ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  kernelGD (toEuclideanLin (fisherMatrix p)) η (WithLp.toLp 2 (q - p)) t

/-- **S13 (a).** The update is `dp_{t+1} = dp_t − η F (dp_t − (q − p))`. -/
theorem linearCE_succ (p q : ι → ℝ) (η : ℝ) (t : ℕ) :
    (linearCE p q η (t + 1)).ofLp =
      (linearCE p q η t).ofLp - η • (fisherMatrix p *ᵥ ((linearCE p q η t).ofLp - (q - p))) := by
  simp only [linearCE, kernelGD, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.ofLp_toLpLin]

/-- **Total mass never moves.** Every iterate of the linearized update has entries summing to
zero, so it stays a valid change of a law. -/
theorem linearCE_sum_eq_zero {p : ι → ℝ} (hp : ∑ i, p i = 1) (q : ι → ℝ) (η : ℝ) (t : ℕ) :
    ∑ i, (linearCE p q η t).ofLp i = 0 := by
  have hkill : ∀ v : ι → ℝ, ∑ i, (fisherMatrix p *ᵥ v) i = 0 := fun v => by
    simp only [fisherMatrix_mulVec, sum_sub_distrib, ← sum_mul, hp, one_mul, sub_self]
  induction t with
  | zero => simp [linearCE, kernelGD]
  | succ t ih =>
    rw [linearCE_succ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, hkill, ih]
    ring

variable {p : ι → ℝ} {n : ℕ} (hF : (toEuclideanLin (fisherMatrix p)).IsSymmetric)
  (hn : finrank ℝ (EuclideanSpace ℝ ι) = n)

include hF in
/-- **S13 (a), the modewise fit.** Along the `k`-th eigenvector `b_k` of the Fisher matrix, with
eigenvalue `ν_k`, the update fits `⟪b_k, dp_t⟫ = (1 − (1 − ην_k)^t) ⟪b_k, q − p⟫`. -/
theorem linearCE_mode (q : ι → ℝ) (η : ℝ) (t : ℕ) (k : Fin n) :
    ⟪hF.eigenvectorBasis hn k, linearCE p q η t⟫_ℝ =
      fitFraction (η * hF.eigenvalues hn k) t *
        ⟪hF.eigenvectorBasis hn k, WithLp.toLp 2 (q - p)⟫_ℝ :=
  kernelGD_mode hF hn η _ t k

include hF in
/-- **S13 (c), the tail is fitted last.** Let the `k`-th eigenvector of the Fisher matrix live on
outputs of probability at most `ε`, and let `ηε ≤ 1`. Then its eigenvalue is at most `ε`, and
after any number of steps its fitted fraction is at most that of a mode with eigenvalue `ε`. -/
theorem fisher_tail_fitFraction_le {ε η : ℝ} (hη : 0 ≤ η)
    (hηε : η * ε ≤ 1) (k : Fin n)
    (hsupp : ∀ i, (hF.eigenvectorBasis hn k).ofLp i ≠ 0 → p i ≤ ε) (t : ℕ) :
    fitFraction (η * hF.eigenvalues hn k) t ≤ fitFraction (η * ε) t := by
  set b := hF.eigenvectorBasis hn k
  have hb : ∑ i, b.ofLp i ^ 2 = 1 := by
    have h1 : ‖b‖ = 1 := (hF.eigenvectorBasis hn).orthonormal.1 k
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hquad : hF.eigenvalues hn k = b.ofLp ⬝ᵥ (fisherMatrix p *ᵥ b.ofLp) := by
    have h := hF.apply_eigenvectorBasis hn k
    have hinner : ⟪b, toEuclideanLin (fisherMatrix p) b⟫_ℝ = hF.eigenvalues hn k := by
      rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq,
        (hF.eigenvectorBasis hn).orthonormal.1 k]
      simp
    rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin]
    simp [dotProduct_comm]
  have hle : hF.eigenvalues hn k ≤ ε := by
    have := fisher_rayleigh_le hsupp
    rw [hb, mul_one] at this
    rw [hquad]
    exact this
  exact fitFraction_mono (mul_le_mul_of_nonneg_left hle hη) hηε t

/-! ### Sanity instance -/

/-- **Sanity: a tail direction sees a small kernel.** At `p = (3/5, 3/10, 1/10)`, the direction
`u = (0, 0, 1)` on the rarest output has `uᵀ F u = 9/100`, below `ε ‖u‖² = 1/10`. The
hypotheses of `fisher_rayleigh_le` hold with `ε = 1/10`. -/
theorem fisher_rayleigh_example :
    let p : Fin 3 → ℝ := ![3 / 5, 3 / 10, 1 / 10]
    let u : Fin 3 → ℝ := ![0, 0, 1]
    u ⬝ᵥ (fisherMatrix p *ᵥ u) = 9 / 100 ∧ (∀ i, u i ≠ 0 → p i ≤ 1 / 10) := by
  intro p u
  refine ⟨?_, ?_⟩
  · rw [fisher_quadratic]
    simp [p, u, Fin.sum_univ_three]
    norm_num
  · intro i hi
    fin_cases i <;> simp_all [p, u]

end LeanInterp.SpectralHomogenization
