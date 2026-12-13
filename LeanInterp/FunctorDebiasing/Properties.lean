import LeanInterp.FunctorDebiasing.KyFan

/-!
# The analytical properties of `P*` (Appendix D.2, Properties 1 to 5)

Appendix D.2 lists five properties of the optimal projection `P*`. This file proves what is true
in each.

* **Property 1** says the demographic distances are minimized. What follows from optimality is an
  upper bound: the whole demographic spread is at most the optimal value `λ₁ + ⋯ + λ_{d_u}`
  (`spread_le_smallestSum`). `Counterexamples.lean` shows that the distances need not be
  minimized and need not shrink at all.
* **Property 2** says `λ` controls the preservation of occupational distances. Optimality bounds
  the occupational spread from above by the optimal value divided by `λ`
  (`lam_mul_spread_le_smallestSum`). If some feasible projection collapses the occupational
  concepts, the occupational spread of every optimal projection is at most a constant over `λ`
  (`lam_mul_spread_le_of_collapsing`) and tends to zero as `λ` grows
  (`tendsto_spread_occupational`). So `λ` removes occupational distances; it does not preserve
  them. The proof of Property 2 also uses the split `x = u_∥ + u_⊥` and concludes
  `‖P* x‖ ≈ ‖u_⊥‖`; in fact `P* u_⊥ = 0` and `‖P* x‖ = ‖u_∥‖` (`mulVec_residual_eq_zero`,
  `sqNorm_mulVec_eq_sqNorm_parallel`).
* **Property 3:** the optimal value grows with `d_u` when the eigenvalues are nonnegative
  (`smallestSum_mono`).
* **Property 4, Eq. 41:** `‖P* x‖² = ∑_{i ≤ d_u} αᵢ²` with `αᵢ = φᵢ · x`
  (`sqNorm_optimalProjection_mulVec`).
* **Property 5, Eq. 43:** the projection error is `∑_{i > d_u} βᵢ²` (`projectionError_eq`). It is
  at most `vᵀ C v / λ_{d_u + 1}`, the smallest excluded eigenvalue (`projectionError_le`), when
  every eigenvalue is nonnegative and `λ_{d_u + 1} > 0`. The paper's heading says "the largest
  excluded eigenvalue"; that version is false (`Counterexamples.lean`).
-/

namespace LeanInterp.FunctorDebiasing

open Matrix Finset Filter Topology

variable {d du : ℕ} {ιD ιO : Type*} [Fintype ιD] [Fintype ιO]

/-! ## Property 1: the demographic spread is bounded by the optimal value -/

/-- **Property 1, corrected.** For `λ ≥ 0`, an optimal projection has demographic spread at most
the optimal value `λ₁ + ⋯ + λ_{d_u}`. -/
theorem spread_le_smallestSum {lam : ℝ} (hlam : 0 ≤ lam) {vD : ιD → Fin d → ℝ}
    {vO : ιO → Fin d → ℝ} (E : SortedEigenbasis (combinedScatter lam vD vO)) (h : du ≤ d)
    {P : Matrix (Fin du) (Fin d) ℝ} (hP : IsOptimalProjection lam vD vO P) :
    spread vD P ≤ smallestSum E du := by
  rw [← objective_of_isOptimal E h hP, objective]
  exact le_add_of_nonneg_right (mul_nonneg hlam (spread_nonneg vO P))

/-! ## Property 2: `λ` shrinks the occupational spread -/

/-- **Property 2, what optimality gives.** `λ` times the occupational spread of an optimal
projection is at most the optimal value. The bound is from above: nothing in Eq. 4 keeps the
occupational distances from shrinking. -/
theorem lam_mul_spread_le_smallestSum {lam : ℝ} {vD : ιD → Fin d → ℝ} {vO : ιO → Fin d → ℝ}
    (E : SortedEigenbasis (combinedScatter lam vD vO)) (h : du ≤ d)
    {P : Matrix (Fin du) (Fin d) ℝ} (hP : IsOptimalProjection lam vD vO P) :
    lam * spread vO P ≤ smallestSum E du := by
  rw [← objective_of_isOptimal E h hP, objective]
  exact le_add_of_nonneg_left (spread_nonneg vD P)

/-- **Property 2, the limit `λ → ∞`.** Suppose some projection `P₀` with orthonormal rows
collapses the occupational concepts (their spread after `P₀` is zero; the paper's condition that
the `d_u` smallest eigenvectors fit in the null space of `S_O`). Then every optimal projection
for `λ` has `λ` times its occupational spread at most the demographic spread of `P₀`. -/
theorem lam_mul_spread_le_of_collapsing {lam : ℝ} {vD : ιD → Fin d → ℝ} {vO : ιO → Fin d → ℝ}
    {P₀ : Matrix (Fin du) (Fin d) ℝ} (hP₀ : OrthonormalRows P₀) (hcollapse : spread vO P₀ = 0)
    {P : Matrix (Fin du) (Fin d) ℝ} (hP : IsOptimalProjection lam vD vO P) :
    lam * spread vO P ≤ spread vD P₀ := by
  have hle := hP.2 P₀ hP₀
  simp only [objective, hcollapse, mul_zero, add_zero] at hle
  linarith [spread_nonneg vD P]

/-- **Property 2: the occupational spread vanishes as `λ → ∞`.** Under the collapsing hypothesis
of `lam_mul_spread_le_of_collapsing`, any choice of optimal projections `P λ` has occupational
spread tending to zero. This is the paper's own limit `‖u_∥‖ → 0`, and it removes the
occupational distances instead of preserving them. -/
theorem tendsto_spread_occupational {vD : ιD → Fin d → ℝ} {vO : ιO → Fin d → ℝ}
    {P₀ : Matrix (Fin du) (Fin d) ℝ} (hP₀ : OrthonormalRows P₀) (hcollapse : spread vO P₀ = 0)
    (P : ℝ → Matrix (Fin du) (Fin d) ℝ) (hP : ∀ lam, IsOptimalProjection lam vD vO (P lam)) :
    Tendsto (fun lam ↦ spread vO (P lam)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ lam in atTop, spread vO (P lam) ≤ spread vD P₀ / lam := by
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    rw [le_div_iff₀ hlam, mul_comm]
    exact lam_mul_spread_le_of_collapsing hP₀ hcollapse (hP lam)
  have hlim : Tendsto (fun lam : ℝ ↦ spread vD P₀ / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun lam ↦ spread_nonneg vO (P lam)) hbound

/-- **The split in the proof of Property 2.** For `P` with orthonormal rows, write
`x = u_∥ + u_⊥` with `u_∥ = Pᵀ P x` in the row space. Then `P u_⊥ = 0`. -/
theorem mulVec_residual_eq_zero {P : Matrix (Fin du) (Fin d) ℝ} (hP : OrthonormalRows P)
    (x : Fin d → ℝ) : P *ᵥ (x - Pᵀ *ᵥ (P *ᵥ x)) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, show P * Pᵀ = 1 from hP, one_mulVec, sub_self]

/-- **The split in the proof of Property 2, continued.** `‖P x‖ = ‖u_∥‖`: the projection keeps
exactly the row-space part `u_∥` of `x`. The paper concludes `‖P* x‖ ≈ ‖u_⊥‖` instead. -/
theorem sqNorm_mulVec_eq_sqNorm_parallel {P : Matrix (Fin du) (Fin d) ℝ}
    (hP : OrthonormalRows P) (x : Fin d → ℝ) :
    sqNorm (P *ᵥ x) = sqNorm (Pᵀ *ᵥ (P *ᵥ x)) := by
  have hback : P *ᵥ (Pᵀ *ᵥ (P *ᵥ x)) = P *ᵥ x := by
    rw [mulVec_mulVec, show P * Pᵀ = 1 from hP, one_mulVec]
  have h := sqNorm_eq_add_residual hP (Pᵀ *ᵥ (P *ᵥ x))
  rwa [hback, sub_self, show sqNorm (0 : Fin d → ℝ) = 0 from zero_dotProduct _, add_zero,
    eq_comm] at h

/-! ## Property 3: the optimal value grows with `d_u` -/

/-- **Property 3.** With nonnegative eigenvalues, the optimal value `λ₁ + ⋯ + λ_k` grows with the
number `k` of kept eigenvectors. -/
theorem smallestSum_mono {C : Matrix (Fin d) (Fin d) ℝ} (E : SortedEigenbasis C)
    (hnn : ∀ i, 0 ≤ E.val i) {k k' : ℕ} (hk : k ≤ k') : smallestSum E k ≤ smallestSum E k' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hnn i
  simp only [lowIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-! ## Properties 4 and 5: the projected vector and the projection error -/

/-- **Property 4, Eq. 41.** `‖P* x‖² = ∑_{i ≤ d_u} αᵢ²` with `αᵢ = φᵢ · x`. -/
theorem sqNorm_optimalProjection_mulVec {C : Matrix (Fin d) (Fin d) ℝ} (E : SortedEigenbasis C)
    (h : du ≤ d) (x : Fin d → ℝ) :
    sqNorm (optimalProjection E h *ᵥ x) = ∑ i ∈ lowIndices du d, (E.vec i ⬝ᵥ x) ^ 2 := by
  rw [sum_lowIndices h, sqNorm_mulVec_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [optimalProjection, dotProduct_comm]

/-- **Property 5, Eqs. 42 and 43.** The squared projection error `‖v − P*ᵀ P* v‖²` is
`∑_{i > d_u} βᵢ²` with `βᵢ = φᵢ · v`. -/
theorem projectionError_eq {C : Matrix (Fin d) (Fin d) ℝ} (E : SortedEigenbasis C)
    (h : du ≤ d) (v : Fin d → ℝ) :
    sqNorm (v - (optimalProjection E h)ᵀ *ᵥ (optimalProjection E h *ᵥ v)) =
      ∑ i ∈ (lowIndices du d)ᶜ, (E.vec i ⬝ᵥ v) ^ 2 := by
  have hsplit := sqNorm_eq_add_residual (orthonormalRows_optimalProjection E h) v
  rw [sqNorm_optimalProjection_mulVec, E.sqNorm_eq_sum,
    ← Finset.sum_add_sum_compl (lowIndices du d)] at hsplit
  linarith

/-- **Property 5, corrected (Eqs. 44 and 45).** If every eigenvalue is nonnegative and the
smallest excluded eigenvalue `λ_{d_u + 1}` is positive, the squared projection error of any `v`
is at most `vᵀ C v / λ_{d_u + 1}`. So `vᵀ C v ≤ ε` bounds the error by `ε / λ_{d_u + 1}`. -/
theorem projectionError_le {C : Matrix (Fin d) (Fin d) ℝ} (E : SortedEigenbasis C)
    (hlt : du < d) (hnn : ∀ i, 0 ≤ E.val i) (hpos : 0 < E.val ⟨du, hlt⟩) (v : Fin d → ℝ) :
    sqNorm (v - (optimalProjection E hlt.le)ᵀ *ᵥ (optimalProjection E hlt.le *ᵥ v)) ≤
      v ⬝ᵥ (C *ᵥ v) / E.val ⟨du, hlt⟩ := by
  rw [projectionError_eq, le_div_iff₀ hpos, E.quadForm_eq_sum,
    ← Finset.sum_add_sum_compl (lowIndices du d), Finset.sum_mul]
  have hhigh : ∀ i ∈ (lowIndices du d)ᶜ,
      (E.vec i ⬝ᵥ v) ^ 2 * E.val ⟨du, hlt⟩ ≤ E.val i * (E.vec i ⬝ᵥ v) ^ 2 := by
    intro i hi
    simp only [lowIndices, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt] at hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (E.sorted (Fin.mk_le_mk.mpr hi)) (sq_nonneg _)
  have hlow : 0 ≤ ∑ i ∈ lowIndices du d, E.val i * (E.vec i ⬝ᵥ v) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn i) (sq_nonneg _)
  linarith [Finset.sum_le_sum hhigh]

end LeanInterp.FunctorDebiasing
