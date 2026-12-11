import LeanInterp.AbstractionNetworks.Diffusion
import LeanInterp.AbstractionNetworks.Smoothness
import LeanInterp.AbstractionNetworks.Learning
import LeanInterp.AbstractionNetworks.Bridge

/-!
# Sanity theorems: the hypotheses of the main theorems can hold

Every main theorem with hypotheses gets an instance here, or next to it, where the hypotheses hold
in a non-degenerate way. This guards against theorems that are true only because their hypotheses
are contradictory.

* `exists_step_size`: for every positive semidefinite `T` some step size `γ > 0` meets the
  step-size condition of `tendsto_diffusion`.
* `Examples.TwoNodes.meanStep_tendsto_sanity`: the mean dynamics of the two-node network converges
  to the projection onto its one-dimensional space of global sections.
* `Examples.Example5.connected`, `Examples.Example5.finrank_le_sanity`: Example 5 meets the
  hypotheses of the dimension bound.
* `TwoNodesCK.sectionCochain`: a global section of CK that is not the Dirac cochain at the origin;
  it is fixed (Theorem 19), smooth (Remark 26), and Lemma 18 applies to it.
* `ParallelEdges`: a network with an edge of zero assimilation weight, for
  `ckLaplacian_removeEdges`.
* `BridgeSanity`: a non-trivial structurally commuting CLCA with invertible `I - A` and `I - Ā`.
-/

namespace AbstractionNetworks

open Module MeasureTheory Filter Topology
open scoped NNReal

/-! ## Step sizes exist -/

/-- **Sanity for `tendsto_diffusion`.** Every positive semidefinite self-adjoint operator admits a
step size `γ > 0` with `γ λ_i < 2` for every eigenvalue: take `γ = 1 / (Σ_i λ_i + 1)`. -/
theorem exists_step_size {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)
    (hpos : ∀ i, 0 ≤ hT.eigenvalues hn i) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ i, γ * hT.eigenvalues hn i < 2 := by
  set S := ∑ i, hT.eigenvalues hn i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hpos i
  refine ⟨1 / (S + 1), by positivity, fun i ↦ ?_⟩
  have hle : hT.eigenvalues hn i ≤ S :=
    Finset.single_le_sum (fun j _ ↦ hpos j) (Finset.mem_univ i)
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  linarith

namespace Examples.TwoNodes

/-- **Sanity for `meanStep_tendsto`.** The two-node network is consistent, and some step size meets
the step-size condition, so its mean dynamics converges to the projection onto the global sections,
a space of dimension one (`finrank_globalSections_eq_one`). -/
theorem meanStep_tendsto_sanity (x : network.toSheaf.Cochain0) :
    ∃ γ : ℝ, 0 < γ ∧ Tendsto
      (fun t : ℕ ↦ (CausalAbstractionNetwork.meanStep
        (CausalAbstractionNetwork.heatWeights (G := network) γ))^[t] x)
      atTop (𝓝 (network.toSheaf.globalSections.starProjection x)) := by
  obtain ⟨γ, hγ, hstep⟩ := exists_step_size network.toSheaf.laplacian_isSymmetric rfl
    (network.toSheaf.eigenvalues_nonneg rfl)
  exact ⟨γ, hγ, CausalAbstractionNetwork.meanStep_tendsto consistent rfl hγ hstep x⟩

end Examples.TwoNodes

namespace Examples.Example5

/-- Example 5 is connected through `M₁`. -/
theorem connected : network.toSheaf.graph.Connected := by
  have h1 := network.toSheaf.graph_adj_of_edge .e12 (by simp [network, coarse])
  have h2 := network.toSheaf.graph_adj_of_edge .e13 (by simp [network, coarse])
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v ↦ ?_, ⟨.m1⟩⟩
  have h : ∀ w, network.toSheaf.graph.Reachable .m1 w := by
    rintro (_ | _ | _)
    · rfl
    · exact h1.reachable
    · exact h2.reachable
  exact (h u).symm.trans (h v)

/-- **Sanity for `CausalAbstractionNetwork.finrank_globalSections_le`.** Example 5 is connected and
consistent, and its one-dimensional space of global sections fits under the bound `d₂ = 2`. -/
theorem finrank_le_sanity : finrank ℝ network.toSheaf.globalSections ≤ network.dim .m2 :=
  network.finrank_globalSections_le connected consistent .m2

end Examples.Example5

/-! ## A non-trivial global section of CK -/

namespace TwoNodesCK

open CausalAbstractionNetwork Examples.TwoNodes

/-- The point `(3/5, 4/5)` of the fine agent's value space. -/
noncomputable def fineOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3/5, 4/5]

/-- The point `1` of the coarse agent's value space. -/
noncomputable def coarseOne : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

/-- The cochain with fine CK `δ_{(3/5,4/5)}` and coarse CK `δ_1`. -/
noncomputable def sectionCochain : network.CKCochain
  | .fine => Measure.dirac fineOne
  | .coarse => Measure.dirac coarseOne

/-- The embedding `(3/5, 4/5)ᵀ` sends `1` to `(3/5, 4/5)`. -/
theorem embed_coarseOne :
    Matrix.toEuclideanLin (!![3/5; 4/5] : Matrix (Fin 2) (Fin 1) ℝ) coarseOne = fineOne := by
  apply WithLp.ofLp_injective 2
  simp only [Matrix.ofLp_toLpLin]
  ext i
  fin_cases i <;> simp [fineOne, coarseOne, Matrix.mulVec, dotProduct]

/-- `sectionCochain` is a global section, and not the Dirac cochain at the origin. -/
theorem sectionCochain_isGlobalSection : network.IsGlobalSection sectionCochain := by
  intro e
  exact ((embedPush_dirac (G := network) () coarseOne).trans
    (congrArg Measure.dirac embed_coarseOne)).symm

/-- `sectionCochain` is a probability cochain. -/
theorem isProbability_sectionCochain : IsProbability sectionCochain := by
  rintro (_ | _) <;> exact Measure.dirac_apply_of_mem (Set.mem_univ _)

/-- **Sanity for `isFixed_of_isGlobalSection`, `smoothness_eq_zero_of_isGlobalSection` and
`lemma18_of_isProbability`.** On the consistent two-node network, with `λ = 1/2`, the global
section `sectionCochain` is fixed, smooth for every discrepancy, and equal to its own CK
Laplacian. -/
theorem sectionCochain_sanity (D : Discrepancy) :
    IsFixed (params 1 (1 / 2) le_rfl (by norm_num)) sectionCochain ∧
      smoothness D sectionCochain = 0 ∧
      ckLaplacian (params 1 (1 / 2) le_rfl (by norm_num)) sectionCochain .fine =
        sectionCochain .fine := by
  have hfix := isFixed_of_isGlobalSection consistent (params 1 (1 / 2) le_rfl (by norm_num))
    sectionCochain_isGlobalSection
  refine ⟨hfix, smoothness_eq_zero_of_isGlobalSection consistent D
    sectionCochain_isGlobalSection, ?_⟩
  exact lemma18_of_isProbability _ isProbability_sectionCochain hfix (by norm_num [params])

end TwoNodesCK

/-! ## An edge with zero assimilation weight -/

namespace ParallelEdges

open CausalAbstractionNetwork Examples.TwoNodes

/-- Two parallel edges from the fine to the coarse agent of the two-node network, both with the
embedding `(1, 0)ᵀ`. -/
noncomputable def network2 : CausalAbstractionNetwork Node Bool where
  dim := dim
  fine _ := .fine
  coarse _ := .coarse
  embedding _ := !![1; 0]

/-- Parameters that put all assimilation weight on the edge `true`; the edge `false` has weight
zero at both ends but aggregation `1/2`. -/
noncomputable def params2 : network2.CKParams where
  aggregation _ := 1 / 2
  aggregation_le _ := by norm_num
  assimFine e := if e then 1 else 0
  assimCoarse e := if e then 1 else 0
  assim_sum v := by
    cases v <;> simp [network2, Finset.filter_true_of_mem, Finset.filter_false_of_mem]
  update _ := 1 / 2
  update_le _ := by norm_num

/-- **Sanity for `ckLaplacian_removeEdges`.** The edge `false` carries zero assimilation weight, so
the CK Laplacian of `network2` equals that of the network with only the edge `true`. -/
theorem removeEdges_sanity (χ : network2.CKCochain) :
    ckLaplacian (params2.removeEdges (fun e ↦ e = false) (fun e he ↦ by simp [params2, he]))
      χ = ckLaplacian params2 χ :=
  ckLaplacian_removeEdges _ _ _ χ

end ParallelEdges

/-! ## A structurally commuting CLCA -/

namespace BridgeSanity

open Matrix

/-- The CLCA that keeps the first of two variables: both variables lie in the single cell, and
`V = (1, 0)ᵀ`. -/
def keepFirst : CLCA 2 1 where
  cell _ := 0
  cell_surjective := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  embedding := !![1; 0]
  support _ _ _ := Subsingleton.elim _ _

/-- The low-level chain `X₁ := N₁`, `X₂ := X₁ + N₂` (the matrix `A` of `ReversedChain`). -/
def aChain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- **Sanity for `CLCA.abstract_solution` and `CLCA.abstractsMixture_solution`.** Keeping `X₁`
of the chain commutes structurally with the high-level model `x̄ = n̄` (`Ā = 0`), and `I - A`,
`I - Ā` are invertible. The embedding is Stiefel. -/
theorem keepFirst_sanity :
    IsStiefel keepFirst.embedding ∧ keepFirst.StructurallyCommutes aChain 0 ∧
      IsUnit (1 - aChain).det ∧ IsUnit (1 - (0 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsStiefel LeanInterp.IsStiefel
    ext i j; fin_cases i; fin_cases j
    simp [keepFirst, Matrix.mul_apply, Fin.sum_univ_succ]
  · unfold CLCA.StructurallyCommutes
    ext i j; fin_cases i; fin_cases j <;>
      simp [keepFirst, aChain, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two]
    simp [aChain]
  · simp

end BridgeSanity

end AbstractionNetworks
