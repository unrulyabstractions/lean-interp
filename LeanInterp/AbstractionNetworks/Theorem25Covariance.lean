import LeanInterp.AbstractionNetworks.Theorem25Counterexample
import LeanInterp.AbstractionNetworks.GaussianMixture

/-!
# Theorem 25 also misplaces the limit covariances

D'Acunto, Di Lorenzo and Barbarossa, Section 6.6, Theorem 25, Equations (37), (38) and (92).

Theorem 25 claims that the dynamics converges to a global section `χ⋆` whose covariances are built
from a basis `u_1, …, u_k` of the kernel of the normalized Laplacian `L̃ = D^{-1/2} L D^{-1/2}`
(Equation 38): every limit covariance `Σ⋆_n` is one of the matrices `½ (u_in u_jnᵀ + u_jn u_inᵀ)`
with `i ≤ j`. The same kernel vectors build the limit means of Equation (36), which
`Theorem25Counterexample` refutes. We show the covariance claim fails too.

We work with the covariance recursion the paper writes in the proof (Equation 92):
`Σ_i(t + 1) = a_ii Σ_i(t) + Σ b_ij V_ij Σ_j(t) V_ijᵀ + Σ c_ij V_jiᵀ Σ_j(t) V_ji`, with the
mixing shares of the mean dynamics (`MeanWeights`). We do not derive this recursion from the
measure-level update; we take it as printed. The statement lives at the level of covariance
matrices.

* **Kernel of `L̃`.** When every node has an edge, `L̃ x = 0` exactly when `D^{-1/2} x` is a global
  section (`normalizedLaplacian_eq_zero_iff`). So `ker L̃` and `ker L` have the same dimension `k`
  (`finrank_ker_normalizedLaplacian`).
* **Covariance sections are fixed.** If `Σ_i = V_ij Σ_j V_ijᵀ` on every edge of a consistent
  network, one step of Equation (92) leaves the covariances unchanged, for every choice of shares
  (`covStep_eq_self`). So a trajectory started there stays there and converges to it.
* **The chain.** On the chain `a ⩽ b ⩽ c` with dimensions `3, 2, 1`, take the global section `v`
  with `v_c = 1` and the covariances `Σ_n = s² v_n v_nᵀ`, the covariances of the pushforwards of
  `N(0, s²)` at `c`. Here `k = 1`, and for `s ≠ 0` no vector `u` of `ker L̃` gives `Σ_n = u_n u_nᵀ`
  at every node: rescaling by `√2` at the middle agent breaks it (`Chain.not_eq38`).

## Main declarations

* `NetworkSheaf.normalizedLaplacian_eq_zero_iff`, `NetworkSheaf.finrank_ker_normalizedLaplacian`.
* `CausalAbstractionNetwork.covStep`, `IsCovSection`, `covStep_eq_self`,
  `isCovSection_outer`.
* `CausalAbstractionNetwork.Eq38Holds`: the claim of Equation (38) for a covariance cochain.
* `Chain.covSection`, `Chain.finrank_ker_normalizedLaplacian`, `Chain.not_eq38`,
  `Chain.theorem25_covariance_sanity`.
-/

namespace AbstractionNetworks

open Matrix Module Filter Topology

/-! ## The kernel of the normalized Laplacian -/

namespace NetworkSheaf

variable {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N] (F : NetworkSheaf N E)

/-- Scaling every node by a non-zero factor is a linear equivalence; its inverse scales by the
inverse factors. -/
noncomputable def nodeScaleEquiv (s : N → ℝ) (hs : ∀ v, s v ≠ 0) :
    F.Cochain0 ≃ₗ[ℝ] F.Cochain0 :=
  LinearEquiv.ofLinearMap (F.nodeScale s) (F.nodeScale fun v ↦ (s v)⁻¹)
    (LinearMap.ext fun x ↦ PiLp.ext fun v ↦ by simp [smul_smul, mul_inv_cancel₀ (hs v)])
    (LinearMap.ext fun x ↦ PiLp.ext fun v ↦ by simp [smul_smul, inv_mul_cancel₀ (hs v)])

omit [Fintype N] in
/-- When every node has an edge, the factors `deg(v)^{-1/2}` of `D^{-1/2}` are non-zero. -/
theorem invSqrtDegree_ne_zero (hdeg : ∀ v, F.degree v ≠ 0) (v : N) :
    (Real.sqrt (F.degree v))⁻¹ ≠ 0 :=
  inv_ne_zero (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hdeg v))))

/-- **The kernel of `L̃` is `D^{1/2}` times the kernel of `L`.** When every node has an edge,
`L̃ x = 0` exactly when `D^{-1/2} x` is a global section. -/
theorem normalizedLaplacian_eq_zero_iff (hdeg : ∀ v, F.degree v ≠ 0) (x : F.Cochain0) :
    F.normalizedLaplacian x = 0 ↔
      F.nodeScale (fun v ↦ (Real.sqrt (F.degree v))⁻¹) x ∈ F.globalSections := by
  refine ⟨fun h ↦ ?_, normalizedLaplacian_eq_zero F⟩
  let e := F.nodeScaleEquiv _ (F.invSqrtDegree_ne_zero hdeg)
  rw [← ker_laplacian, LinearMap.mem_ker]
  apply e.injective
  rw [map_zero]
  exact h

/-- **`ker L̃` and `ker L` have the same dimension** when every node has an edge. -/
theorem finrank_ker_normalizedLaplacian (hdeg : ∀ v, F.degree v ≠ 0) :
    finrank ℝ (LinearMap.ker F.normalizedLaplacian) = finrank ℝ F.globalSections := by
  let e := F.nodeScaleEquiv _ (F.invSqrtDegree_ne_zero hdeg)
  have hker : LinearMap.ker F.normalizedLaplacian = F.globalSections.comap e.toLinearMap := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, normalizedLaplacian_eq_zero_iff F hdeg]
    rfl
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end NetworkSheaf

/-! ## The covariance recursion (Equation 92) -/

namespace CausalAbstractionNetwork

variable {N E : Type*} {G : CausalAbstractionNetwork N E}

variable (G) in
/-- A **covariance cochain**: a `d_v × d_v` matrix at every node. -/
abbrev CovCochain := ∀ v, Matrix (Fin (G.dim v)) (Fin (G.dim v)) ℝ

/-- **One step of the covariance recursion (Equation 92).** Node `i` keeps the share `a_ii` of its
own covariance, takes the share `b_e` of `V_e Σ_coarse V_eᵀ` along every edge where it is fine, and
the share `c_e` of `V_eᵀ Σ_fine V_e` along every edge where it is coarse. -/
noncomputable def covStep [Fintype E] [DecidableEq N] (W : MeanWeights G) (S : G.CovCochain) :
    G.CovCochain :=
  (fun i ↦ W.keep i • S i) +
    ∑ e, (Pi.single (G.fine e) (W.down e • (G.embedding e * S (G.coarse e) * (G.embedding e)ᵀ)) +
      Pi.single (G.coarse e) (W.up e • ((G.embedding e)ᵀ * S (G.fine e) * G.embedding e)))

/-- A covariance cochain is a **covariance section** when every fine covariance is the embedded
coarse covariance: `Σ_i = V_ij Σ_j V_ijᵀ` on every edge. These are the covariances of a global
section of Gaussians. -/
def IsCovSection (S : G.CovCochain) : Prop :=
  ∀ e, S (G.fine e) = G.embedding e * S (G.coarse e) * (G.embedding e)ᵀ

/-- Gathering one term per edge at the chosen end of each edge, for matrices. -/
theorem sum_pi_single_smul [Fintype E] [DecidableEq N] (f : E → N) (c : E → ℝ) (S : G.CovCochain) :
    ∑ e, Pi.single (f e) (c e • S (f e)) =
      fun i ↦ (∑ e ∈ Finset.univ.filter (fun e ↦ f e = i), c e) • S i := by
  funext i
  rw [Finset.sum_apply, Finset.sum_filter, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : f e = i
  · subst h; simp
  · simp [h]

/-- **Covariance sections are fixed by the covariance recursion**, for every choice of shares
that sum to one at each node (Equation 34), in a consistent network. -/
theorem covStep_eq_self [Fintype E] [DecidableEq N] (hG : G.IsConsistent) (W : MeanWeights G)
    {S : G.CovCochain}
    (hS : IsCovSection S) : covStep W S = S := by
  have hdown : ∀ e, G.embedding e * S (G.coarse e) * (G.embedding e)ᵀ = S (G.fine e) :=
    fun e ↦ (hS e).symm
  have hup : ∀ e, (G.embedding e)ᵀ * S (G.fine e) * G.embedding e = S (G.coarse e) := by
    intro e
    have hV : (G.embedding e)ᵀ * G.embedding e = 1 := hG e
    rw [hS e]
    calc (G.embedding e)ᵀ * (G.embedding e * S (G.coarse e) * (G.embedding e)ᵀ) * G.embedding e
        = ((G.embedding e)ᵀ * G.embedding e) * S (G.coarse e) *
            ((G.embedding e)ᵀ * G.embedding e) := by simp only [Matrix.mul_assoc]
      _ = S (G.coarse e) := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  simp only [covStep, hdown, hup, Finset.sum_add_distrib]
  rw [sum_pi_single_smul G.fine W.down S, sum_pi_single_smul G.coarse W.up S]
  funext i
  simp only [Pi.add_apply, ← add_smul]
  rw [← add_assoc, W.sum_eq_one i, one_smul]

/-- A trajectory of the covariance recursion that starts at a covariance section stays there, so it
converges to it. -/
theorem tendsto_covStep_of_isCovSection [Fintype E] [DecidableEq N] (hG : G.IsConsistent)
    (W : MeanWeights G)
    {S : G.CovCochain} (hS : IsCovSection S) :
    Tendsto (fun t : ℕ ↦ (covStep W)^[t] S) atTop (𝓝 S) := by
  have hconst : ∀ t : ℕ, (covStep W)^[t] S = S :=
    fun t ↦ Function.iterate_fixed (covStep_eq_self hG W hS) t
  simp only [hconst]
  exact tendsto_const_nhds

/-- **Outer products of a global section form a covariance section.** If `x` is a vector global
section, then `Σ_v = s² x_v x_vᵀ` satisfies `Σ_i = V_ij Σ_j V_ijᵀ` on every edge. These are the
covariances of the pushforwards of `N(0, s²)` along the section's embeddings. -/
theorem isCovSection_outer [Finite N] [Finite E] {x : G.toSheaf.Cochain0}
    (hx : x ∈ G.toSheaf.globalSections) (s : ℝ) :
    IsCovSection (G := G) fun v ↦ s ^ 2 • vecMulVec (x v).ofLp (x v).ofLp := by
  have := Fintype.ofFinite N
  have := Fintype.ofFinite E
  intro e
  dsimp only
  have he : (x (G.fine e)).ofLp = G.embedding e *ᵥ (x (G.coarse e)).ofLp := by
    rw [G.mem_globalSections_iff.1 hx e, Matrix.ofLp_toLpLin]
  rw [he, GaussianMixture.vecMulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul]

/-- **Equation (38), as a claim about a covariance cochain `Σ`.** There is a basis `u_1, …, u_k`
of the kernel of the normalized Laplacian (`k` linearly independent kernel vectors, with `k` the
dimension of the kernel) such that at every node `n` the covariance `Σ_n` is one of the matrices
`½ (u_in u_jnᵀ + u_jn u_inᵀ)` with `i ≤ j`. -/
def Eq38Holds [Fintype N] [Fintype E] [DecidableEq N] (S : G.CovCochain) : Prop :=
  ∃ (k : ℕ) (u : Fin k → G.toSheaf.Cochain0),
    k = finrank ℝ (LinearMap.ker G.toSheaf.normalizedLaplacian) ∧ LinearIndependent ℝ u ∧
      (∀ i, G.toSheaf.normalizedLaplacian (u i) = 0) ∧
      ∀ n, ∃ i j, i ≤ j ∧
        S n = (1 / 2 : ℝ) • (vecMulVec (u i n).ofLp (u j n).ofLp +
          vecMulVec (u j n).ofLp (u i n).ofLp)

end CausalAbstractionNetwork

/-! ## The chain -/

namespace Chain

open CausalAbstractionNetwork

/-- Every agent of the chain has an edge. -/
theorem degree_ne_zero (v : Node) : network.toSheaf.degree v ≠ 0 := by
  cases v <;> simp [degree_a, degree_b, degree_c]

/-- The composite embeddings from the coarsest agent `c`: `V_ab V_bc` at `a`, `V_bc` at `b` and the
identity at `c`. -/
noncomputable def compositeEmbeddings : network.CompositeEmbeddings .c where
  map
    | .a => vab * vbc
    | .b => vbc
    | .c => 1
  map_self := rfl
  map_edge
    | .ab => rfl
    | .bc => (Matrix.mul_one vbc).symm

/-- The global sections of the chain form a line. -/
theorem finrank_globalSections : finrank ℝ network.toSheaf.globalSections = 1 :=
  (network.finrank_globalSections_eq_dim_iff connected consistent .c).2 ⟨compositeEmbeddings⟩

/-- **`k = 1` on the chain:** the kernel of the normalized Laplacian is a line. -/
theorem finrank_ker_normalizedLaplacian :
    finrank ℝ (LinearMap.ker network.toSheaf.normalizedLaplacian) = 1 := by
  rw [network.toSheaf.finrank_ker_normalizedLaplacian degree_ne_zero, finrank_globalSections]

/-- The covariances `Σ_n = s² v_n v_nᵀ` of the global section `v` with `v_c = 1`: the covariances
of the pushforwards of `N(0, s²)` at the coarsest agent. -/
noncomputable def covSection (s : ℝ) : network.CovCochain :=
  fun v ↦ s ^ 2 • vecMulVec (sec v).ofLp (sec v).ofLp

/-- `covSection s` is a covariance section. -/
theorem isCovSection_covSection (s : ℝ) : IsCovSection (covSection s) :=
  isCovSection_outer sec_mem s

/-- If `L̃ u = 0`, the values `u_b ∈ ℝ²` and `u_c ∈ ℝ` satisfy `u_b = √2 V_bc u_c`. In the first
coordinate: `u_b 0 = √2 · (3/5) · u_c 0`. -/
theorem kernel_coord {u : network.toSheaf.Cochain0}
    (hu : network.toSheaf.normalizedLaplacian u = 0) {ub : EuclideanSpace ℝ (Fin 2)}
    {uc : EuclideanSpace ℝ (Fin 1)} (hb : u .b = ub) (hc : u .c = uc) :
    ub 0 = Real.sqrt 2 * (3 / 5 * uc 0) := by
  have hy := (network.toSheaf.normalizedLaplacian_eq_zero_iff degree_ne_zero u).1 hu
  have hbc := network.mem_globalSections_iff.1 hy .bc
  change (Real.sqrt (network.toSheaf.degree .b))⁻¹ • u .b =
    Matrix.toEuclideanLin vbc ((Real.sqrt (network.toSheaf.degree .c))⁻¹ • u .c) at hbc
  rw [degree_b, degree_c, hb, hc, Nat.cast_ofNat, Nat.cast_one, Real.sqrt_one, inv_one] at hbc
  change (Real.sqrt 2)⁻¹ • ub = Matrix.toEuclideanLin vbc ((1 : ℝ) • uc) at hbc
  rw [one_smul] at hbc
  have h0 := Examples.coord hbc 0
  simp [vbc, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct] at h0
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp at h0 ⊢
  linear_combination h0

/-- The entry `(0, 0)` of `covSection s` at `c` is `s²`. -/
theorem covSection_c (s : ℝ) {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : covSection s .c = M) :
    M 0 0 = s ^ 2 := by
  subst hM
  change s ^ 2 * ((1 : ℝ) * 1) = s ^ 2
  ring

/-- The entry `(0, 0)` of `covSection s` at `b` is `(9/25) s²`. -/
theorem covSection_b (s : ℝ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : covSection s .b = M) :
    M 0 0 = s ^ 2 * (9 / 25) := by
  subst hM
  change s ^ 2 * ((3 / 5 : ℝ) * (3 / 5)) = s ^ 2 * (9 / 25)
  ring

/-- **Equation (38) fails on the chain.** For `s ≠ 0`, the covariance section `Σ_n = s² v_n v_nᵀ`
is not of the form the paper claims: no basis of `ker L̃` builds it. Since `k = 1`, the claim
would give a single kernel vector `u` with `Σ_n = u_n u_nᵀ` at every node. At `c` this forces
`u_c² = s²`; at `b`, where `u_b = √2 V_bc u_c`, it forces `(9/25) s² = 2 (9/25) u_c²`.
So `s = 0`. -/
theorem not_eq38 {s : ℝ} (hs : s ≠ 0) : ¬ Eq38Holds (covSection s) := by
  rintro ⟨k, u, hk, -, hker, hS⟩
  rw [finrank_ker_normalizedLaplacian] at hk
  subst hk
  have hnode : ∀ n, covSection s n = vecMulVec (u 0 n).ofLp (u 0 n).ofLp := by
    intro n
    obtain ⟨i, j, -, h⟩ := hS n
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← two_smul ℝ, smul_smul] at h
    norm_num at h
    exact h
  set ub : EuclideanSpace ℝ (Fin 2) := u 0 .b with hub
  set uc : EuclideanSpace ℝ (Fin 1) := u 0 .c with huc
  have hc := covSection_c s (hnode .c)
  have hb := covSection_b s (hnode .b)
  have hcoord := kernel_coord (hker 0) hub.symm huc.symm
  change uc 0 * uc 0 = s ^ 2 at hc
  change ub 0 * ub 0 = s ^ 2 * (9 / 25) at hb
  rw [hcoord] at hb
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : s ^ 2 = 0 := by nlinarith
  exact hs (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs2)

/-- **Sanity for `not_eq38`: Theorem 25's hypotheses hold.** The chain is consistent and connected,
the heat shares with `γ = 1/4` keep a positive share at every node, and `covSection 1` is a
non-zero covariance section, so the covariance trajectory that starts there converges to it. -/
theorem theorem25_covariance_sanity :
    network.IsConsistent ∧ network.toSheaf.graph.Connected ∧
      (∀ v, 0 < (heatWeights (G := network) (1 / 4)).keep v) ∧ covSection 1 ≠ 0 ∧
      Tendsto (fun t : ℕ ↦ (covStep (heatWeights (G := network) (1 / 4)))^[t] (covSection 1))
        atTop (𝓝 (covSection 1)) := by
  refine ⟨consistent, connected, heatWeights_keep_pos, fun h ↦ ?_,
    tendsto_covStep_of_isCovSection consistent _ (isCovSection_covSection 1)⟩
  have h0 := covSection_c 1 (congrFun h .c)
  change (0 : ℝ) = 1 ^ 2 at h0
  norm_num at h0

end Chain

end AbstractionNetworks
