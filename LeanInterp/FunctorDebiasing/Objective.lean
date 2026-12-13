import Mathlib

/-!
# The debiasing objective (Section 4, Eqs. 4 to 7; Appendix D.1, Eqs. 9 to 17)

Ranjan, Grover and Polyzou, *Position: LLMs Must Use Functor-Based and RAG-Driven Bias
Mitigation for Fairness* (arXiv 2603.07368v1).

The paper debiases concept embeddings in `ℝ^{d_c}` with a matrix `P` of shape `d_u × d_c`. The
demographic concepts `D` (such as "man", "woman") and the occupational concepts `O` (such as
"doctor", "nurse") each have an embedding. The objective of Eq. 4 adds the squared distances
between projected demographic embeddings and `λ` times the squared distances between projected
occupational embeddings. The constraint is that `P` has orthonormal rows.

Eqs. 5 and 6 collect the pairwise differences into the **scatter matrices** `S_D` and `S_O`.
Eqs. 15 to 17 rewrite the objective as the trace `Tr(P (S_D + λ S_O) Pᵀ)`. We prove this
identity, that scatter matrices are symmetric and positive semidefinite, that the combined
matrix is positive semidefinite for `λ ≥ 0`, and that the rank constraint of Eq. 4 follows from
the orthonormality constraint.

## Main declarations

* `sqNorm`, `scatter`, `combinedScatter`, `spread`, `objective`, `OrthonormalRows`.
* `trace_combinedScatter_eq_objective`: Eqs. 15 to 17.
* `quadForm_scatter`, `scatter_transpose`, `quadForm_combinedScatter_nonneg`.
* `rank_eq_of_orthonormalRows`: the constraint `rank P = d_u` is implied by `P Pᵀ = I`.
* `IsOptimalProjection`: a minimizer of Eq. 4 under the constraint.
-/

namespace LeanInterp.FunctorDebiasing

open Matrix Finset

variable {d du : ℕ}

/-- The squared Euclidean norm `‖x‖² = x · x` of a vector. The paper writes `‖x‖²`. -/
def sqNorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ := x ⬝ᵥ x

/-- A squared norm is a sum of squares, so it is never negative. -/
theorem sqNorm_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- **Scatter matrix** (Eqs. 5, 6, 13, 14). For embeddings `v i` of a finite family of concepts,
`S = ∑_{i,j} (v_i − v_j)(v_i − v_j)ᵀ`, summed over ordered pairs. -/
def scatter {ι : Type*} [Fintype ι] (v : ι → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, ∑ j, vecMulVec (v i - v j) (v i - v j)

/-- The combined matrix `C = S_D + λ S_O` of Section 4 (called `R` in the main text and `C` in
Appendix D). `vD` embeds the demographic concepts and `vO` the occupational ones. -/
def combinedScatter {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] (lam : ℝ)
    (vD : ιD → Fin d → ℝ) (vO : ιO → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  scatter vD + lam • scatter vO

/-- The **spread** of a family of embeddings after a projection `P`: the sum of the squared
distances `‖P v_i − P v_j‖²` over ordered pairs. It is one sum of Eq. 4. -/
def spread {ι : Type*} [Fintype ι] (v : ι → Fin d → ℝ) (P : Matrix (Fin du) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, sqNorm (P *ᵥ (v i - v j))

/-- **The objective of Eq. 4 (and Eq. 9).** The demographic spread plus `λ` times the
occupational spread, both measured after the projection `P`. -/
def objective {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] (lam : ℝ)
    (vD : ιD → Fin d → ℝ) (vO : ιO → Fin d → ℝ) (P : Matrix (Fin du) (Fin d) ℝ) : ℝ :=
  spread vD P + lam * spread vO P

/-- **The constraint of Eq. 4 (Eq. 10):** `P Pᵀ = I`, so the rows of `P` are orthonormal. -/
def OrthonormalRows (P : Matrix (Fin du) (Fin d) ℝ) : Prop := P * Pᵀ = 1

/-- A spread is a sum of squared norms, so it is never negative. -/
theorem spread_nonneg {ι : Type*} [Fintype ι] (v : ι → Fin d → ℝ)
    (P : Matrix (Fin du) (Fin d) ℝ) : 0 ≤ spread v P :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sqNorm_nonneg _

/-- The trace of `P M Pᵀ` is the sum over the rows `p_j` of `P` of the quadratic forms
`p_j · (M p_j)`. -/
theorem trace_mul_mul_transpose (P : Matrix (Fin du) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    trace (P * M * Pᵀ) = ∑ j, P j ⬝ᵥ (M *ᵥ P j) := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The quadratic form of the rank-one matrix `w wᵀ` is `(w · x)²`. -/
theorem quadForm_vecMulVec {n : Type*} [Fintype n] (w x : n → ℝ) :
    x ⬝ᵥ (vecMulVec w w *ᵥ x) = (w ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x, sq]

/-- **Eqs. 11 and 12.** The trace of `P (x xᵀ) Pᵀ` is the squared norm of `P x`. -/
theorem trace_vecMulVec (P : Matrix (Fin du) (Fin d) ℝ) (x : Fin d → ℝ) :
    trace (P * vecMulVec x x * Pᵀ) = sqNorm (P *ᵥ x) := by
  rw [trace_mul_mul_transpose]
  simp only [quadForm_vecMulVec, sqNorm, sq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_comm]; rfl

/-- The trace of `P S Pᵀ` for a scatter matrix `S` is the spread of the family after `P`
(Eq. 16, one term at a time). -/
theorem trace_scatter {ι : Type*} [Fintype ι] (v : ι → Fin d → ℝ)
    (P : Matrix (Fin du) (Fin d) ℝ) : trace (P * scatter v * Pᵀ) = spread v P := by
  simp only [scatter, Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_vecMulVec, spread]

/-- **Eqs. 15 to 17.** The objective of Eq. 4 is the trace `Tr(P (S_D + λ S_O) Pᵀ)` of Eq. 7. -/
theorem trace_combinedScatter_eq_objective {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] (lam : ℝ)
    (vD : ιD → Fin d → ℝ) (vO : ιO → Fin d → ℝ) (P : Matrix (Fin du) (Fin d) ℝ) :
    trace (P * combinedScatter lam vD vO * Pᵀ) = objective lam vD vO P := by
  simp only [combinedScatter, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, trace_scatter, objective, smul_eq_mul]

/-- The quadratic form of a scatter matrix: `xᵀ S x = ∑_{i,j} ((v_i − v_j) · x)²`. -/
theorem quadForm_scatter {ι : Type*} [Fintype ι] (v : ι → Fin d → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (scatter v *ᵥ x) = ∑ i, ∑ j, ((v i - v j) ⬝ᵥ x) ^ 2 := by
  simp only [scatter, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ quadForm_vecMulVec _ _

/-- A scatter matrix is positive semidefinite: its quadratic form is a sum of squares. -/
theorem quadForm_scatter_nonneg {ι : Type*} [Fintype ι] (v : ι → Fin d → ℝ) (x : Fin d → ℝ) :
    0 ≤ x ⬝ᵥ (scatter v *ᵥ x) := by
  rw [quadForm_scatter]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A scatter matrix is symmetric. -/
theorem scatter_transpose {ι : Type*} [Fintype ι] (v : ι → Fin d → ℝ) :
    (scatter v)ᵀ = scatter v := by
  simp only [scatter, transpose_sum, transpose_vecMulVec]

/-- The combined matrix `C = S_D + λ S_O` is symmetric. -/
theorem combinedScatter_transpose {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] (lam : ℝ)
    (vD : ιD → Fin d → ℝ) (vO : ιO → Fin d → ℝ) :
    (combinedScatter lam vD vO)ᵀ = combinedScatter lam vD vO := by
  simp only [combinedScatter, transpose_add, transpose_smul, scatter_transpose]

/-- **Appendix D.1, after Eq. 17.** For `λ ≥ 0` the combined matrix `C = S_D + λ S_O` is
positive semidefinite. The paper states this without the sign condition on `λ`, which it never
fixes; `not_psd_of_neg` in `Counterexamples.lean` shows the condition is needed. -/
theorem quadForm_combinedScatter_nonneg {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] {lam : ℝ}
    (hlam : 0 ≤ lam) (vD : ιD → Fin d → ℝ) (vO : ιO → Fin d → ℝ) (x : Fin d → ℝ) :
    0 ≤ x ⬝ᵥ (combinedScatter lam vD vO *ᵥ x) := by
  simp only [combinedScatter, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  exact add_nonneg (quadForm_scatter_nonneg vD x)
    (mul_nonneg hlam (quadForm_scatter_nonneg vO x))

/-- **The rank constraint of Eq. 4 is redundant.** A matrix with orthonormal rows has rank
`d_u`, the number of its rows. -/
theorem rank_eq_of_orthonormalRows {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P) :
    P.rank = du := by
  refine le_antisymm ?_ ?_
  · simpa using P.rank_le_card_height
  · have h := rank_mul_le_left P Pᵀ
    rw [hP, rank_one, Fintype.card_fin] at h
    exact h

/-- **An optimal projection for Eq. 4:** a matrix with orthonormal rows whose objective is at
most the objective of every other matrix with orthonormal rows. -/
def IsOptimalProjection {ιD ιO : Type*} [Fintype ιD] [Fintype ιO] (lam : ℝ)
    (vD : ιD → Fin d → ℝ) (vO : ιO → Fin d → ℝ) (P : Matrix (Fin du) (Fin d) ℝ) : Prop :=
  OrthonormalRows P ∧ ∀ Q : Matrix (Fin du) (Fin d) ℝ, OrthonormalRows Q →
    objective lam vD vO P ≤ objective lam vD vO Q

end LeanInterp.FunctorDebiasing
