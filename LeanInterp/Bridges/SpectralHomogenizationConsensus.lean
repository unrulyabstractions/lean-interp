import LeanInterp.SpectralHomogenization.KernelGD
import LeanInterp.Common.GraphLaplacian

/-!
# Bridge: consensus on a communication graph counts the surviving norms

Spectral homogenization (target S14 of the spectral design), the diffusion of Section 6.6 of
D'Acunto, Di Lorenzo and Barbarossa, and the shared graph Laplacian.

`M` agents sit on the vertices of a weighted graph. Each holds a behavior score. In one round of
the **soft channel** every agent moves toward its neighbours by the step `η`:
`x_{t+1} = (I − ηL) x_t`, with `L` the graph Laplacian. This is the DeGroot model of consensus.
It is heat diffusion with the Laplacian as kernel, so the diffusion results of
`AbstractionNetworks` apply as they stand.

* **Consensus forms within components.** For `0 < ηℓ < 2` on every eigenvalue `ℓ`, the scores
  converge to the projection of the start onto `ker L` (`consensus_tendsto_projection`).
* **The group default is conserved.** The sum of the scores never changes
  (`consensus_sum_conserved`).
* **The rate is set by the spectrum.** If `|1 − ηℓ| ≤ ρ` for every nonzero eigenvalue, the
  distance to the limit shrinks by `ρ` per round (`consensus_rate_le`). With
  `ℓ₂ ≤ ℓ ≤ 1/η` on the nonzero eigenvalues, `ρ = 1 − ηℓ₂` (`consensus_rate_le_fiedler`).
* **The surviving norms count components.** The limit takes at most as many distinct values as
  the graph has connected components, which is `dim ker L` (`consensus_limit_count_le`).

A linear channel across agents homogenizes only as monoculture. It erases disagreement between
agents in a component; it makes no single agent peakier.

## Main declarations

* `consensusStep`, `consensusStep_apply`.
* `consensus_tendsto_projection`, `consensus_sum_conserved`, `consensus_rate_le`,
  `consensus_rate_le_fiedler`, `consensus_limit_count_le`.
* `pathConsensus_sanity`: the path on three vertices.
-/

namespace LeanInterp.Bridges

open Matrix Module InnerProductSpace Filter Topology Finset AbstractionNetworks
  LeanInterp.SpectralHomogenization

variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

/-- **One round of the soft channel on a graph**: `x ↦ x − η L x`, heat diffusion with the graph
Laplacian as kernel. -/
noncomputable def consensusStep (η : ℝ) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
  diffusionStep (toEuclideanLin G.laplacian) η

/-- In coordinates, one round moves each agent toward its neighbours:
`x_v ↦ x_v − η ∑_w W(v, w) (x_v − x_w)`. -/
theorem consensusStep_apply (η : ℝ) (x : EuclideanSpace ℝ V) (v : V) :
    (consensusStep G η x).ofLp v = x.ofLp v - η * ∑ w, G.weight v w * (x.ofLp v - x.ofLp w) := by
  simp only [consensusStep, diffusionStep, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.ofLp_toLpLin, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, G.laplacian_mulVec_apply]

/-- The Laplacian, as an operator on Euclidean space, is positive. -/
theorem isPositive_laplacian : (toEuclideanLin G.laplacian).IsPositive :=
  Matrix.isPositive_toEuclideanLin_iff.2 G.posSemidef_laplacian

/-- **S14, the group default is conserved.** The total score of the agents, and so their mean,
never changes. Each edge moves the same amount in both directions. -/
theorem consensus_sum_conserved (η : ℝ) (t : ℕ) (x : EuclideanSpace ℝ V) :
    ∑ v, ((consensusStep G η ^ t) x).ofLp v = ∑ v, x.ofLp v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simp only [consensusStep_apply, sum_sub_distrib, ← mul_sum, ih]
    have hzero : ∑ v, ∑ w, G.weight v w *
        (((consensusStep G η ^ t) x).ofLp v - ((consensusStep G η ^ t) x).ofLp w) = 0 := by
      set y := ((consensusStep G η ^ t) x).ofLp
      have hswap : ∑ v, ∑ w, G.weight v w * (y v - y w) =
          ∑ v, ∑ w, G.weight v w * (y w - y v) := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [G.weight_comm]
      have hneg : ∑ v, ∑ w, G.weight v w * (y w - y v) =
          -∑ v, ∑ w, G.weight v w * (y v - y w) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun w _ => by ring
      linarith
    rw [hzero, mul_zero, sub_zero]

variable {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)

/-- **S14, consensus forms.** For a step with `0 < η` and `ηℓ < 2` on every eigenvalue `ℓ` of the
Laplacian, every start converges to its projection onto `ker L`: within each component, the
agents agree on the average of their starting scores. -/
theorem consensus_tendsto_projection {η : ℝ} (hη : 0 < η)
    (hstep : ∀ k, η * (isPositive_laplacian G).isSymmetric.eigenvalues hn k < 2)
    (x : EuclideanSpace ℝ V) :
    Tendsto (fun t : ℕ => (consensusStep G η ^ t) x) atTop
      (𝓝 ((LinearMap.ker (toEuclideanLin G.laplacian)).starProjection x)) :=
  tendsto_diffusion (isPositive_laplacian G).isSymmetric hn
    ((isPositive_laplacian G).nonneg_eigenvalues hn) hη hstep x

/-- **S14, the rate.** If every nonzero Laplacian eigenvalue `ℓ` has `|1 − ηℓ| ≤ ρ`, then after
`t` rounds the distance to the consensus limit is at most `ρ^t` times the starting distance. -/
theorem consensus_rate_le {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ k, (isPositive_laplacian G).isSymmetric.eigenvalues hn k ≠ 0 →
      |1 - η * (isPositive_laplacian G).isSymmetric.eigenvalues hn k| ≤ ρ)
    (t : ℕ) (x : EuclideanSpace ℝ V) :
    ‖(consensusStep G η ^ t) x - (LinearMap.ker (toEuclideanLin G.laplacian)).starProjection x‖
      ≤ ρ ^ t * ‖x - (LinearMap.ker (toEuclideanLin G.laplacian)).starProjection x‖ :=
  norm_diffusionStep_pow_sub_le (isPositive_laplacian G).isSymmetric hn hρ hstep t x

/-- **S14, the Fiedler rate.** If every nonzero Laplacian eigenvalue lies in `[ℓ₂, 1/η]`, the rate
is `1 − ηℓ₂`. On a connected graph `ℓ₂` is the algebraic connectivity. -/
theorem consensus_rate_le_fiedler {η ℓ₂ : ℝ} (hη : 0 ≤ η) (hℓ : η * ℓ₂ ≤ 1)
    (hspec : ∀ k, (isPositive_laplacian G).isSymmetric.eigenvalues hn k ≠ 0 →
      ℓ₂ ≤ (isPositive_laplacian G).isSymmetric.eigenvalues hn k ∧
        η * (isPositive_laplacian G).isSymmetric.eigenvalues hn k ≤ 1)
    (t : ℕ) (x : EuclideanSpace ℝ V) :
    ‖(consensusStep G η ^ t) x - (LinearMap.ker (toEuclideanLin G.laplacian)).starProjection x‖
      ≤ (1 - η * ℓ₂) ^ t *
        ‖x - (LinearMap.ker (toEuclideanLin G.laplacian)).starProjection x‖ := by
  refine consensus_rate_le G hn (by linarith) (fun k hk => ?_) t x
  obtain ⟨hlow, hhigh⟩ := hspec k hk
  rw [abs_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hlow hη]

/-- **S14, the surviving norms count components.** A score vector in `ker L`, such as the
consensus limit, takes at most as many distinct values as the graph has connected components.
That number is `dim ker L` (`finrank_ker_laplacian`). -/
theorem consensus_limit_count_le (y : EuclideanSpace ℝ V)
    (hy : y ∈ LinearMap.ker (toEuclideanLin G.laplacian)) :
    (univ.image y.ofLp).card ≤ finrank ℝ (LinearMap.ker G.laplacian.mulVecLin) := by
  classical
  rw [G.finrank_ker_laplacian]
  have hker : G.laplacian *ᵥ y.ofLp = 0 := by
    have h := congrArg WithLp.ofLp (LinearMap.mem_ker.1 hy)
    simpa only [Matrix.ofLp_toLpLin, WithLp.ofLp_zero] using h
  have hconst := (G.laplacian_mulVec_eq_zero_iff_reachable).1 hker
  set g : G.support.ConnectedComponent → ℝ := fun c => y.ofLp c.out
  have hyg : ∀ v, y.ofLp v = g (G.support.connectedComponentMk v) := fun v => by
    refine hconst v _ ?_
    exact SimpleGraph.ConnectedComponent.exact (G.support.connectedComponentMk v).out_eq.symm
  have hsub : univ.image y.ofLp ⊆ univ.image g := by
    intro r hr
    obtain ⟨v, -, rfl⟩ := mem_image.1 hr
    exact mem_image.2 ⟨_, mem_univ _, (hyg v).symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-! ### Sanity instance -/

/-- **Sanity: the path on three vertices.** Agents `0 − 1 − 2` with unit weights hold the scores
`(1, 0, 0)`. One round with `η = 1/3` gives `(2/3, 1/3, 0)`, and the total stays `1`. The
channel is not trivial: the scores move, and the hypotheses of `consensus_sum_conserved` hold. -/
theorem pathConsensus_sanity :
    let G : WeightedGraph (Fin 3) :=
      ⟨!![0, 1, 0; 1, 0, 1; 0, 1, 0], fun v w => by fin_cases v <;> fin_cases w <;> rfl,
        fun v w => by fin_cases v <;> fin_cases w <;> simp⟩
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    (consensusStep G (1 / 3) x).ofLp = ![2 / 3, 1 / 3, 0] ∧
      ∑ v, (consensusStep G (1 / 3) x).ofLp v = 1 := by
  intro G x
  have hstep : (consensusStep G (1 / 3) x).ofLp = ![2 / 3, 1 / 3, 0] := by
    funext v
    rw [consensusStep_apply]
    fin_cases v <;> norm_num [G, x, Fin.sum_univ_three]
  refine ⟨hstep, ?_⟩
  rw [hstep]
  simp [Fin.sum_univ_three]
  norm_num

end LeanInterp.Bridges
