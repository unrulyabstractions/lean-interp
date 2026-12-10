import LeanInterp.AbstractionNetworks.CLCA
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Learning a causal abstraction network: the problem statement

D'Acunto, Di Lorenzo and Barbarossa, Section 7.

Section 7 learns the edges of a network and their CLCAs from the agents' Gaussian mixtures. We
formalize the definitions and the structural claims, not the algorithms.

* **Couplings (Equation 12).** The couplings `Π(w_i, w_j)` of two weight vectors are the nonnegative
  matrices with row sums `w_i` and column sums `w_j`. The product coupling shows the set is never
  empty (`productCoupling_mem`).
* **Problem (P1) decomposes into edge-local problems.** The constraint of (P1) is one inequality per
  edge. So the edges whose local problem is feasible form the unique largest feasible edge set
  (`p1_solution`). This is the paper's remark that "solving (P1) reduces to finding the set of
  CLCAs satisfying the local constraints".
* **Compositionality (Section 7.1).** Exact abstractions compose: if `χ_j` is the pushforward of
  `χ_i` by `V_ijᵀ` and `χ_k` the pushforward of `χ_j` by `V_jkᵀ`, then `χ_k` is the pushforward of
  `χ_i` by `(V_ij V_jk)ᵀ` (`pushforward_comp`; for Gaussian mixtures by parameters,
  `CLCA.AbstractsMixture.comp`). With Lemma 6 (`CLCA.comp_isStiefel`) this is the transitive
  closure the search procedure exploits.

Out of scope: the 2-Wasserstein distance between Gaussians (Equation 43) and the mixture projection
discrepancy (Equation 44), which need matrix square roots and optimal transport; the search and
local solvers of Sections 7.1 and 7.2.
-/

namespace AbstractionNetworks

open Matrix MeasureTheory
open scoped ENNReal

/-! ## Couplings -/

/-- **Equation 12.** The couplings `Π(w_i, w_j)`: nonnegative `I × J` matrices whose rows sum to
`w_i` and whose columns sum to `w_j`. -/
def Coupling {I J : ℕ} (wi : Fin I → ℝ) (wj : Fin J → ℝ) : Set (Matrix (Fin I) (Fin J) ℝ) :=
  {Ω | (∀ p q, 0 ≤ Ω p q) ∧ (∀ p, ∑ q, Ω p q = wi p) ∧ (∀ q, ∑ p, Ω p q = wj q)}

/-- The **product coupling** `w_i w_jᵀ` lies in `Π(w_i, w_j)` when both are probability vectors.
So the set of couplings is never empty. -/
theorem productCoupling_mem {I J : ℕ} {wi : Fin I → ℝ} {wj : Fin J → ℝ}
    (hi : ∀ p, 0 ≤ wi p) (hj : ∀ q, 0 ≤ wj q) (si : ∑ p, wi p = 1) (sj : ∑ q, wj q = 1) :
    vecMulVec wi wj ∈ Coupling wi wj := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · simp only [vecMulVec_apply]; exact mul_nonneg (hi p) (hj q)
  · simp only [vecMulVec_apply]; rw [← Finset.mul_sum, sj, mul_one]
  · simp only [vecMulVec_apply]; rw [← Finset.sum_mul, si, one_mul]

/-! ## Problem (P1) -/

/-- **Problem (P1).** An edge set `E` is **feasible** for the candidate set `F`, the local optimal
discrepancies `localCost e = inf_{V} D_{Vᵀ}(χ_j, χ_i)` and the tolerance `τ`, when `E ⊆ F` and
every edge of `E` meets its local constraint. -/
def P1Feasible {α : Type*} (F : Finset α) (localCost : α → ℝ≥0∞) (τ : ℝ≥0∞) (E : Finset α) :
    Prop :=
  E ⊆ F ∧ ∀ e ∈ E, localCost e ≤ τ

/-- **(P1) decomposes into edge-local problems.** The candidate edges whose local problem meets the
tolerance form a feasible set, every feasible set is contained in it, and so it has the largest
size. -/
theorem p1_solution {α : Type*} [DecidableEq α] (F : Finset α) (localCost : α → ℝ≥0∞)
    (τ : ℝ≥0∞) :
    P1Feasible F localCost τ (F.filter fun e ↦ localCost e ≤ τ) ∧
      ∀ E, P1Feasible F localCost τ E →
        E ⊆ F.filter (fun e ↦ localCost e ≤ τ) ∧
          E.card ≤ (F.filter fun e ↦ localCost e ≤ τ).card := by
  refine ⟨⟨Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.1 he).2⟩, fun E hE ↦ ?_⟩
  have hsub : E ⊆ F.filter (fun e ↦ localCost e ≤ τ) :=
    fun e he ↦ Finset.mem_filter.2 ⟨hE.1 he, hE.2 e he⟩
  exact ⟨hsub, Finset.card_le_card hsub⟩

/-! ## Compositionality -/

/-- **Exact abstractions compose (Section 7.1).** If `χ_j = (V_ijᵀ)_# χ_i` and
`χ_k = (V_jkᵀ)_# χ_j`, then `χ_k = ((V_ij V_jk)ᵀ)_# χ_i`. -/
theorem pushforward_comp {di dj dk : ℕ} (Vij : Matrix (Fin di) (Fin dj) ℝ)
    (Vjk : Matrix (Fin dj) (Fin dk) ℝ) {χi : Measure (EuclideanSpace ℝ (Fin di))}
    {χj : Measure (EuclideanSpace ℝ (Fin dj))} {χk : Measure (EuclideanSpace ℝ (Fin dk))}
    (hij : χj = χi.map (Matrix.toEuclideanLin Vijᵀ))
    (hjk : χk = χj.map (Matrix.toEuclideanLin Vjkᵀ)) :
    χk = χi.map (Matrix.toEuclideanLin (Vij * Vjk)ᵀ) := by
  have hm : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ), Measurable (Matrix.toEuclideanLin M) :=
    fun M ↦ (Matrix.toEuclideanLin M).continuous_of_finiteDimensional.measurable
  rw [hjk, hij, Measure.map_map (hm _) (hm _)]
  congr 1
  funext x
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, transpose_mul, mulVec_mulVec]

end AbstractionNetworks
