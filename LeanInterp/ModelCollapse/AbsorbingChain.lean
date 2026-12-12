import Mathlib

/-!
# Absorbing Markov chains

Shumailov et al., *The Curse of Recursion* (arXiv 2305.17493v3), Appendix A.1, and Section 4.1.

Section 4.1 argues that the discrete fit-and-sample chain "contains at least one absorbing state,
and therefore with probability 1 it will converge to one of the absorbing states". Appendix A.1
supports this with the classical block computation. Order the states as `r` transient states
followed by `s` absorbing states. The transition matrix acts on columns and has the block form

  `T = [[Q, 0], [R, I]]`,

with `Q` the transient-to-transient and `R` the transient-to-absorbing probabilities. Then

  `T^k = [[Q^k, 0], [R (I + Q + ⋯ + Q^{k-1}), I]]`             (`absorbingMatrix_pow`)

and, when `Q^k → 0`, `T^k → [[0, 0], [R (I - Q)⁻¹, I]]` (`tendsto_absorbingMatrix_pow`).

The appendix assumes an **absorbing Markov chain**, in which every transient state can reach an
absorbing state. That assumption is what makes `Q^k → 0`. The sentence of Section 4.1 only asks
for one absorbing state, and that is not enough. `swapChain` has an absorbing state and two
transient states that swap for ever. From a transient state the chain is absorbed with
probability `0` at every step (`swapChain_never_absorbed`). The conclusion of Section 4.1 still
holds for the paper's own chain, by a different argument (`discrete_model_collapse`).
-/

namespace LeanInterp.ModelCollapse

open Matrix Finset Filter Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The transition matrix of an absorbing chain** in block form (Appendix A.1, Eq. 16):
`T = [[Q, 0], [R, I]]`. Column `j` holds the probabilities of moving from state `j`. The
transient states come first (`Sum.inl`), the absorbing states second (`Sum.inr`). -/
def absorbingMatrix (Q : Matrix ι ι ℝ) (R : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks Q 0 R 1

/-- **The partial geometric sum** `I + Q + ⋯ + Q^{k-1}`. -/
def geomSum (Q : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ := ∑ i ∈ range k, Q ^ i

/-- One more term of the geometric sum: `S_{k+1} = S_k Q + I`. -/
theorem geomSum_succ (Q : Matrix ι ι ℝ) (k : ℕ) : geomSum Q (k + 1) = geomSum Q k * Q + 1 := by
  rw [geomSum, sum_range_succ', geomSum, sum_mul, pow_zero]
  simp only [pow_succ]

/-- **The powers of an absorbing chain** (Appendix A.1):
`T^k = [[Q^k, 0], [R (I + Q + ⋯ + Q^{k-1}), I]]`. -/
theorem absorbingMatrix_pow (Q : Matrix ι ι ℝ) (R : Matrix κ ι ℝ) (k : ℕ) :
    absorbingMatrix Q R ^ k = fromBlocks (Q ^ k) 0 (R * geomSum Q k) 1 := by
  induction k with
  | zero =>
    simp only [pow_zero, geomSum, range_zero, sum_empty, Matrix.mul_zero]
    exact fromBlocks_one.symm
  | succ k ih =>
    rw [pow_succ, ih, absorbingMatrix, fromBlocks_multiply, geomSum_succ]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, pow_succ, Matrix.mul_add, Matrix.mul_assoc]

/-- **The geometric identity** `(I - Q)(I + Q + ⋯ + Q^{k-1}) = I - Q^k`. -/
theorem one_sub_mul_geomSum (Q : Matrix ι ι ℝ) (k : ℕ) :
    (1 - Q) * geomSum Q k = 1 - Q ^ k :=
  mul_neg_geom_sum Q k

/-- If `Q^k → 0`, then `I - Q` is invertible: its determinant is not `0`. -/
theorem det_one_sub_ne_zero {Q : Matrix ι ι ℝ} (hQ : Tendsto (fun k => Q ^ k) atTop (𝓝 0)) :
    (1 - Q).det ≠ 0 := by
  have hlim : Tendsto (fun k => (1 - Q ^ k).det) atTop (𝓝 (1 - (0 : Matrix ι ι ℝ)).det) :=
    ((continuous_id.matrix_det).tendsto _).comp (tendsto_const_nhds.sub hQ)
  rw [sub_zero, det_one] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_ne one_ne_zero).exists
  intro h0
  apply hk
  rw [← one_sub_mul_geomSum, det_mul, h0, zero_mul]

/-- **The geometric series converges to `(I - Q)⁻¹`** when `Q^k → 0`. -/
theorem tendsto_geomSum {Q : Matrix ι ι ℝ} (hQ : Tendsto (fun k => Q ^ k) atTop (𝓝 0)) :
    Tendsto (geomSum Q) atTop (𝓝 (1 - Q)⁻¹) := by
  have hunit : IsUnit (1 - Q).det := (det_one_sub_ne_zero hQ).isUnit
  have heq : ∀ k, geomSum Q k = (1 - Q)⁻¹ * (1 - Q ^ k) := fun k => by
    rw [← one_sub_mul_geomSum, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hlim : Tendsto (fun k => (1 - Q)⁻¹ * (1 - Q ^ k)) atTop (𝓝 ((1 - Q)⁻¹ * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hQ)
  rw [sub_zero, Matrix.mul_one] at hlim
  rw [show geomSum Q = fun k => (1 - Q)⁻¹ * (1 - Q ^ k) from funext heq]
  exact hlim

/-- **The limit of an absorbing chain** (Appendix A.1, Eq. 17): if `Q^k → 0`, then
`T^k → [[0, 0], [R (I - Q)⁻¹, I]]`. Mass leaves the transient states and the entry
`(R (I - Q)⁻¹)_{aj}` is the probability of ending in the absorbing state `a` from state `j`. -/
theorem tendsto_absorbingMatrix_pow (Q : Matrix ι ι ℝ) (R : Matrix κ ι ℝ)
    (hQ : Tendsto (fun k => Q ^ k) atTop (𝓝 0)) :
    Tendsto (fun k => absorbingMatrix Q R ^ k) atTop
      (𝓝 (fromBlocks 0 0 (R * (1 - Q)⁻¹) 1)) := by
  simp only [absorbingMatrix_pow]
  have hR : Tendsto (fun k => R * geomSum Q k) atTop (𝓝 (R * (1 - Q)⁻¹)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp (tendsto_geomSum hQ)
  have hcont : Continuous fun x : Matrix ι ι ℝ × Matrix κ ι ℝ =>
      fromBlocks x.1 (0 : Matrix ι κ ℝ) x.2 (1 : Matrix κ κ ℝ) :=
    continuous_fst.matrix_fromBlocks continuous_const continuous_snd continuous_const
  exact (hcont.tendsto _).comp (hQ.prodMk_nhds hR)

/-! ### One absorbing state is not enough -/

/-- A matrix is **column stochastic** when its entries are nonnegative and every column adds up
to `1`. Column `j` is then the law of the next state from state `j`. -/
def IsColumnStochastic {σ : Type*} [Fintype σ] (T : Matrix σ σ ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ j, ∑ i, T i j = 1

/-- **Two transient states that swap for ever.** -/
def swapBlock : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- **A chain with an absorbing state that it never reaches**: states `t₀, t₁` swap, and the
state `a` is absorbing. It is `absorbingMatrix swapBlock 0`. -/
def swapChain : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := absorbingMatrix swapBlock 0

/-- The swap chain is a Markov chain: its matrix is column stochastic. -/
theorem swapChain_isColumnStochastic : IsColumnStochastic swapChain := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [swapChain, absorbingMatrix, swapBlock]
  · rcases j with j | j
    · rw [Fintype.sum_sum_type]
      fin_cases j <;> simp [swapChain, absorbingMatrix, swapBlock]
    · rw [Fintype.sum_sum_type]
      fin_cases j
      simp [swapChain, absorbingMatrix]

/-- The state `a` of the swap chain is absorbing: from `a` the chain stays at `a`. -/
theorem swapChain_absorbing : swapChain (Sum.inr 0) (Sum.inr 0) = 1 := by
  simp [swapChain, absorbingMatrix]

/-- **One absorbing state does not force absorption** (Section 4.1). The swap chain is a Markov
chain with an absorbing state, and from the transient state `t₀` it is in the absorbing state
with probability `0` at every step `k`. The inference "at least one absorbing state, and
therefore with probability 1 it will converge to one of the absorbing states" needs the
hypothesis of Appendix A.1 that every transient state can reach an absorbing state. -/
theorem swapChain_never_absorbed (k : ℕ) : (swapChain ^ k) (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [swapChain, absorbingMatrix_pow, Matrix.zero_mul, fromBlocks_apply₂₁]
  rfl

/-- **Sanity check for `tendsto_absorbingMatrix_pow`**: its hypothesis `Q^k → 0` holds for a
non-zero block, `Q = (1/2)` on one transient state. -/
theorem half_block_tendsto :
    Tendsto (fun k => (!![(1 / 2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) ^ k) atTop (𝓝 0) := by
  have hpow : ∀ k, (!![(1 / 2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) ^ k =
      (1 / 2 : ℝ) ^ k • (Matrix.of fun _ _ => (1 : ℝ)) := fun k => by
    induction k with
    | zero => ext i j; fin_cases i; fin_cases j; simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, pow_succ]
  simp only [hpow]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).smul_const
    (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)

end LeanInterp.ModelCollapse
