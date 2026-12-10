import LeanInterp.AbstractionNetworks.Examples

/-!
# Diffusion of causal knowledge and convergence to global sections

D'Acunto, Di Lorenzo and Barbarossa, Sections 6.5 and 6.6.

The paper lets every agent repeatedly mix its own causal knowledge with what its neighbours send
along the edges (Equations 28 and 35). For the **means** of the Gaussian mixtures this is a linear
iteration `µ(t + 1) = M µ(t)` (Equations 82 to 84). We formalize the part of Section 6.6 that is
linear algebra.

* **Sheaf heat diffusion.** For a self-adjoint positive semidefinite operator `T` and a step size
  `γ > 0`, the iteration `x ↦ x - γ T x` converges, from every start, to the orthogonal projection
  of the start onto `ker T` exactly when `γ λ < 2` for every nonzero eigenvalue `λ`
  (`tendsto_diffusion_iff`). For the sheaf Laplacian this is the convergence of the paper's
  dynamics to the space of global sections, with the step-size condition `γ λ_max < 2`
  (`NetworkSheaf.tendsto_diffusion`).
* **The paper's mean dynamics.** Every agent keeps a share `a_i` of its own mean and takes shares
  `b_e`, `c_e` of what its edges send (Equation 82). If the shares at each node sum to one
  (Equation 34), every global section is a fixed point (`meanStep_apply_of_mem`, the corrected
  Equation 91). With `a_i = 1 - γ deg(i)` and `b_e = c_e = γ` the mean dynamics is exactly the sheaf
  heat diffusion `x ↦ x - γ L x` (`meanStep_heatWeights`), so it converges to the orthogonal
  projection onto the global sections (`meanStep_tendsto`).
* **An error in Theorem 25.** The paper places the limit means in the kernel of the normalized
  Laplacian `L̃ = D^{-1/2} L D^{-1/2}` and claims (Equation 91) that kernel vectors of `L̃` are
  fixed by `M`. On a chain of three agents with dimensions `3, 2, 1`, a kernel vector of `L̃` is
  neither a global section nor a fixed point (`Chain`). The chain meets the paper's hypotheses. The
  simpler `PathOfThree` shows the same with identity edges, which break the antisymmetry of the
  poset of Eq. (11).

## Main declarations

* `diffusionStep`, `diffusionStep_pow_eigenvector`, `diffusionStep_pow_apply`.
* `tendsto_diffusion`, `tendsto_diffusion_iff`, `tendsto_diffusion_of_largest`.
* `NetworkSheaf.tendsto_diffusion`: Section 6.6 for the sheaf Laplacian.
* `CausalAbstractionNetwork.MeanWeights`, `meanStep`, `meanStep_apply_of_mem`,
  `meanStep_heatWeights`, `meanStep_tendsto`.
* `CausalAbstractionNetwork.meanStep_heatWeights_eq_self_iff`: with heat shares, the fixed points
  are exactly the global sections.
* `MeanDynamicsConverges`: the general mean part of Theorem 25, stated and left open.
* `NetworkSheaf.normalizedLaplacian` (Equation 37), `Chain.normalizedLaplacian_u`,
  `Chain.u_not_mem`, `Chain.u_not_fixed`: the counterexample to Theorem 25.
-/

namespace AbstractionNetworks

open Module InnerProductSpace Filter Topology

set_option linter.unusedSectionVars false

/-! ## Heat diffusion for a self-adjoint positive operator -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One step of **heat diffusion** with step size `γ`: `x ↦ x - γ T x`. -/
def diffusionStep (T : E →ₗ[ℝ] E) (γ : ℝ) : E →ₗ[ℝ] E := LinearMap.id - γ • T

variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

include hT in
/-- Diffusion scales each eigenvector: after `t` steps the eigenvector `b_i` with eigenvalue `λ_i`
becomes `(1 - γ λ_i)^t b_i`. -/
theorem diffusionStep_pow_eigenvector (γ : ℝ) (t : ℕ) (i : Fin n) :
    (diffusionStep T γ ^ t) (hT.eigenvectorBasis hn i) =
      (1 - γ * hT.eigenvalues hn i) ^ t • hT.eigenvectorBasis hn i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have h1 : diffusionStep T γ (hT.eigenvectorBasis hn i) =
        (1 - γ * hT.eigenvalues hn i) • hT.eigenvectorBasis hn i := by
      simp only [diffusionStep, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        hT.apply_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq, smul_smul, sub_smul, one_smul]
    rw [h1, map_smul, ih, smul_smul, pow_succ, mul_comm]

include hT in
/-- **Diffusion in the eigenbasis.** After `t` steps,
`x(t) = Σ_i (1 - γ λ_i)^t ⟪b_i, x⟫ b_i`. -/
theorem diffusionStep_pow_apply (γ : ℝ) (t : ℕ) (x : E) :
    (diffusionStep T γ ^ t) x = ∑ i, ((1 - γ * hT.eigenvalues hn i) ^ t *
      ⟪hT.eigenvectorBasis hn i, x⟫_ℝ) • hT.eigenvectorBasis hn i := by
  conv_lhs => rw [← (hT.eigenvectorBasis hn).sum_repr' x]
  simp only [map_sum, map_smul, diffusionStep_pow_eigenvector hT hn, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

include hT in
/-- An eigenvector with a nonzero eigenvalue is orthogonal to the kernel. -/
theorem inner_eigenvector_eq_zero_of_mem_ker {i : Fin n} (hi : hT.eigenvalues hn i ≠ 0)
    {w : E} (hw : w ∈ LinearMap.ker T) : ⟪hT.eigenvectorBasis hn i, w⟫_ℝ = 0 := by
  have h := hT (hT.eigenvectorBasis hn i) w
  rw [LinearMap.mem_ker.1 hw, inner_zero_right, hT.apply_eigenvectorBasis, inner_smul_left] at h
  simpa [hi] using h

include hT in
/-- The orthogonal projection onto `ker T` keeps exactly the eigencomponents with eigenvalue `0`:
`P x = Σ_{λ_i = 0} ⟪b_i, x⟫ b_i`. -/
theorem starProjection_ker_eq (x : E) :
    (LinearMap.ker T).starProjection x = ∑ i, (if hT.eigenvalues hn i = 0 then
      ⟪hT.eigenvectorBasis hn i, x⟫_ℝ else 0) • hT.eigenvectorBasis hn i := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    split_ifs with hi
    · refine Submodule.smul_mem _ _ ?_
      rw [LinearMap.mem_ker, hT.apply_eigenvectorBasis, hi]
      simp
    · simp
  · intro w hw
    nth_rewrite 1 [← (hT.eigenvectorBasis hn).sum_repr' x]
    rw [← Finset.sum_sub_distrib, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← sub_smul, inner_smul_left]
    split_ifs with hi
    · simp
    · simp [inner_eigenvector_eq_zero_of_mem_ker hT hn hi hw]

include hT in
/-- **Convergence of heat diffusion.** If every nonzero eigenvalue `λ` of `T` satisfies
`|1 - γ λ| < 1`, then from every start `x` the diffusion converges to the orthogonal projection of
`x` onto `ker T`. -/
theorem tendsto_diffusion_of_abs_lt {γ : ℝ}
    (hstep : ∀ i, hT.eigenvalues hn i ≠ 0 → |1 - γ * hT.eigenvalues hn i| < 1) (x : E) :
    Tendsto (fun t : ℕ ↦ (diffusionStep T γ ^ t) x) atTop
      (𝓝 ((LinearMap.ker T).starProjection x)) := by
  simp_rw [diffusionStep_pow_apply hT hn, starProjection_ker_eq hT hn]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  refine Tendsto.smul_const ?_ _
  split_ifs with hi
  · simp [hi]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hstep i hi)).mul_const
      ⟪hT.eigenvectorBasis hn i, x⟫_ℝ

include hT in
/-- **Section 6.6, convergence to the projection onto `ker T`.** For a positive semidefinite
self-adjoint `T` (all eigenvalues `≥ 0`) and a step size `γ > 0` with `γ λ_i < 2` for every
eigenvalue, heat diffusion converges from every start to the orthogonal projection onto `ker T`. -/
theorem tendsto_diffusion (hpos : ∀ i, 0 ≤ hT.eigenvalues hn i) {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ i, γ * hT.eigenvalues hn i < 2) (x : E) :
    Tendsto (fun t : ℕ ↦ (diffusionStep T γ ^ t) x) atTop
      (𝓝 ((LinearMap.ker T).starProjection x)) := by
  refine tendsto_diffusion_of_abs_lt hT hn (fun i hi ↦ ?_) x
  have hpos' : 0 < γ * hT.eigenvalues hn i := mul_pos hγ (lt_of_le_of_ne (hpos i) (Ne.symm hi))
  rw [abs_lt]
  constructor <;> linarith [hstep i]

include hT in
/-- **The step-size condition is necessary.** If every start converges to its projection onto
`ker T`, then every nonzero eigenvalue satisfies `|1 - γ λ| < 1`. Otherwise the eigenvector of that
eigenvalue is orthogonal to `ker T` but its iterates keep norm at least one. -/
theorem abs_lt_of_tendsto_diffusion {γ : ℝ}
    (h : ∀ x, Tendsto (fun t : ℕ ↦ (diffusionStep T γ ^ t) x) atTop
      (𝓝 ((LinearMap.ker T).starProjection x))) (i : Fin n) (hi : hT.eigenvalues hn i ≠ 0) :
    |1 - γ * hT.eigenvalues hn i| < 1 := by
  by_contra hge
  push Not at hge
  set b := hT.eigenvectorBasis hn i
  have hproj : (LinearMap.ker T).starProjection b = 0 := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
    intro w hw
    rw [sub_zero]
    exact inner_eigenvector_eq_zero_of_mem_ker hT hn hi hw
  have hlim := (h b).norm
  rw [hproj, norm_zero] at hlim
  have hb : ‖b‖ = 1 := (hT.eigenvectorBasis hn).orthonormal.1 i
  have hge' : ∀ t : ℕ, 1 ≤ ‖(diffusionStep T γ ^ t) b‖ := by
    intro t
    rw [diffusionStep_pow_eigenvector hT hn, norm_smul, hb, mul_one, norm_pow, Real.norm_eq_abs]
    exact one_le_pow₀ hge
  have := ge_of_tendsto' hlim hge'
  linarith

include hT in
/-- **Section 6.6, the step-size criterion as an equivalence.** For positive semidefinite
self-adjoint `T` and `γ > 0`, heat diffusion converges from every start to the orthogonal
projection onto `ker T` exactly when `γ λ < 2` for every eigenvalue `λ`. -/
theorem tendsto_diffusion_iff (hpos : ∀ i, 0 ≤ hT.eigenvalues hn i) {γ : ℝ} (hγ : 0 < γ) :
    (∀ x, Tendsto (fun t : ℕ ↦ (diffusionStep T γ ^ t) x) atTop
      (𝓝 ((LinearMap.ker T).starProjection x))) ↔ ∀ i, γ * hT.eigenvalues hn i < 2 := by
  constructor
  · intro h i
    by_cases hi : hT.eigenvalues hn i = 0
    · simp [hi]
    · have := abs_lt_of_tendsto_diffusion hT hn h i hi
      rw [abs_lt] at this
      linarith [this.1]
  · exact fun hstep x ↦ tendsto_diffusion hT hn hpos hγ hstep x

include hT in
/-- The step-size condition through the **largest eigenvalue**: eigenvalues are sorted in
decreasing order, so `γ λ_max < 2` is enough. -/
theorem tendsto_diffusion_of_largest (hpos : ∀ i, 0 ≤ hT.eigenvalues hn i) {γ : ℝ}
    (hγ : 0 < γ) (h0 : 0 < n) (hmax : γ * hT.eigenvalues hn ⟨0, h0⟩ < 2) (x : E) :
    Tendsto (fun t : ℕ ↦ (diffusionStep T γ ^ t) x) atTop
      (𝓝 ((LinearMap.ker T).starProjection x)) := by
  refine tendsto_diffusion hT hn hpos hγ (fun i ↦ ?_) x
  have := hT.eigenvalues_antitone hn (show (⟨0, h0⟩ : Fin n) ≤ i from Nat.zero_le _)
  nlinarith

end General

/-! ## Diffusion on a network sheaf -/

namespace NetworkSheaf

variable {N E : Type*} [Fintype N] [Fintype E] (F : NetworkSheaf N E)

/-- **Section 6.6 for network sheaves.** If `0 < γ` and `γ λ < 2` for every eigenvalue `λ` of the
sheaf Laplacian, the diffusion `x ↦ x - γ L x` converges from every start to the orthogonal
projection of the start onto the space of global sections. -/
theorem tendsto_diffusion {n : ℕ} (hn : finrank ℝ F.Cochain0 = n) {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ i, γ * F.laplacian_isSymmetric.eigenvalues hn i < 2) (x : F.Cochain0) :
    Tendsto (fun t : ℕ ↦ (diffusionStep F.laplacian γ ^ t) x) atTop
      (𝓝 (F.globalSections.starProjection x)) := by
  have h := AbstractionNetworks.tendsto_diffusion F.laplacian_isSymmetric hn
    (F.eigenvalues_nonneg hn) hγ hstep x
  simpa only [ker_laplacian] using h

/-- The limit of sheaf diffusion is a global section. -/
theorem starProjection_mem_globalSections (x : F.Cochain0) :
    F.globalSections.starProjection x ∈ F.globalSections :=
  Submodule.starProjection_apply_mem _ x

end NetworkSheaf

/-! ## The mean dynamics of the paper -/

namespace NetworkSheaf

variable {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N] (F : NetworkSheaf N E)

/-- The **degree** of a node: the number of edge ends at it. An edge whose both ends sit at the
node counts twice. In a consistent causal abstraction network the diagonal block of the Laplacian at
`v` is `degree v • I` (Equation 25), so this is the degree matrix `D` of Equation 37. -/
def degree (v : N) : ℕ :=
  (Finset.univ.filter fun e ↦ F.head e = v).card + (Finset.univ.filter fun e ↦ F.tail e = v).card

/-- Gathering one term per edge at the chosen end of each edge: node `i` receives the sum of the
weights of the edges whose chosen end is `i`, times its own value. -/
theorem sum_single_smul (f : E → N) (s : E → ℝ) (x : F.Cochain0) :
    ∑ e, PiLp.single 2 (f e) (s e • x (f e)) =
      WithLp.toLp 2 fun i ↦ (∑ e ∈ Finset.univ.filter (fun e ↦ f e = i), s e) • x i := by
  refine PiLp.ext fun i ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.toLp_apply, Finset.sum_filter, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : f e = i
  · subst h; simp
  · rw [PiLp.single_eq_of_ne' 2 h]; simp [h]

/-- Scalars pass through `PiLp.single`. -/
theorem single_smul (v : N) (c : ℝ) (a : Stalk (F.nodeDim v)) :
    (PiLp.single 2 v (c • a) : F.Cochain0) = c • PiLp.single 2 v a := by
  refine PiLp.ext fun w ↦ ?_
  by_cases h : v = w
  · subst h; simp
  · rw [PiLp.smul_apply, PiLp.single_eq_of_ne' 2 h, PiLp.single_eq_of_ne' 2 h, smul_zero]

/-- Scaling every node value by its own factor: `x ↦ (s v • x v)_v`, a block-diagonal operator. -/
def nodeScale (s : N → ℝ) : F.Cochain0 →ₗ[ℝ] F.Cochain0 where
  toFun x := WithLp.toLp 2 fun v ↦ s v • x v
  map_add' x y := by refine PiLp.ext fun v ↦ ?_; simp [smul_add]
  map_smul' c x := by refine PiLp.ext fun v ↦ ?_; simp [smul_comm (s v) c]

/-- `nodeScale` scales the value at each node. -/
@[simp]
theorem nodeScale_apply (s : N → ℝ) (x : F.Cochain0) (v : N) :
    F.nodeScale s x v = s v • x v := rfl

/-- The **normalized Laplacian** `L̃ = D^{-1/2} L D^{-1/2}` of Equation 37, with `D` the degree
matrix (`degree`). -/
noncomputable def normalizedLaplacian : F.Cochain0 →ₗ[ℝ] F.Cochain0 :=
  F.nodeScale (fun v ↦ (Real.sqrt (F.degree v))⁻¹) ∘ₗ F.laplacian ∘ₗ
    F.nodeScale (fun v ↦ (Real.sqrt (F.degree v))⁻¹)

/-- If `D^{-1/2} x` is a global section, then `x` lies in the kernel of the normalized Laplacian.
This is how the paper produces kernel vectors `u = D^{1/2} v` of `L̃` from global sections `v`. -/
theorem normalizedLaplacian_eq_zero {x : F.Cochain0}
    (hx : F.nodeScale (fun v ↦ (Real.sqrt (F.degree v))⁻¹) x ∈ F.globalSections) :
    F.normalizedLaplacian x = 0 := by
  rw [← ker_laplacian, LinearMap.mem_ker] at hx
  simp [normalizedLaplacian, hx]

end NetworkSheaf

namespace CausalAbstractionNetwork

open scoped Matrix

variable {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N]
  (G : CausalAbstractionNetwork N E)

/-- The **mixing shares** of the mean dynamics (Equations 33 and 34). Node `i` keeps the share
`keep i` of its own mean (the paper's `a_ii`). Along an edge `e`, the fine end takes the share
`down e` of the embedded coarse mean (the paper's `b_ij`), and the coarse end takes the share
`up e` of the abstracted fine mean (the paper's `c_ij`). The shares at each node sum to one
(Equation 34). We do not need the paper's formulas (33) in terms of `λ, α, β`, nor signs. -/
structure MeanWeights where
  /-- The share `a_ii` a node keeps of its own mean. -/
  keep : N → ℝ
  /-- The share `b_ij` the fine end of an edge takes of the embedded coarse mean. -/
  down : E → ℝ
  /-- The share `c_ij` the coarse end of an edge takes of the abstracted fine mean. -/
  up : E → ℝ
  /-- Equation 34: the shares at every node sum to one. -/
  sum_eq_one : ∀ v, keep v + ∑ e ∈ Finset.univ.filter (fun e ↦ G.fine e = v), down e +
    ∑ e ∈ Finset.univ.filter (fun e ↦ G.coarse e = v), up e = 1

variable {G}

/-- **One step of the mean dynamics** (Equations 82 to 84):
`µ_i(t + 1) = a_ii µ_i(t) + Σ_{fine e = i} b_e V_e µ_{coarse e}(t)
  + Σ_{coarse e = i} c_e V_eᵀ µ_{fine e}(t)`. -/
noncomputable def meanStep (W : MeanWeights G) (x : G.toSheaf.Cochain0) : G.toSheaf.Cochain0 :=
  (WithLp.toLp 2 fun i ↦ W.keep i • x i) +
    ∑ e, (PiLp.single 2 (G.fine e)
        (W.down e • Matrix.toEuclideanLin (G.embedding e) (x (G.coarse e))) +
      PiLp.single 2 (G.coarse e)
        (W.up e • Matrix.toEuclideanLin (G.embedding e)ᵀ (x (G.fine e))))

/-- In a consistent network, a global section is unchanged by one step of the mean dynamics. This
is the corrected content of Equation 91: the paper applies it to kernel vectors of the normalized
Laplacian, for which it fails (`Chain`). -/
theorem meanStep_apply_of_mem (hG : G.IsConsistent) (W : MeanWeights G) {x : G.toSheaf.Cochain0}
    (hx : x ∈ G.toSheaf.globalSections) : meanStep W x = x := by
  have h := G.mem_globalSections_iff.1 hx
  have hdown : ∀ e, Matrix.toEuclideanLin (G.embedding e) (x (G.coarse e)) = x (G.fine e) :=
    fun e ↦ (h e).symm
  have hup : ∀ e, Matrix.toEuclideanLin (G.embedding e)ᵀ (x (G.fine e)) = x (G.coarse e) := by
    intro e
    rw [h e]
    apply WithLp.ofLp_injective 2
    simp [Matrix.ofLp_toLpLin, (hG e).transpose_mulVec_mulVec]
  simp only [meanStep, hdown, hup, Finset.sum_add_distrib]
  rw [G.toSheaf.sum_single_smul G.fine W.down x, G.toSheaf.sum_single_smul G.coarse W.up x]
  refine PiLp.ext fun i ↦ ?_
  simp only [PiLp.add_apply, ← add_smul]
  rw [← add_assoc, W.sum_eq_one i, one_smul]

/-- The **heat shares** with step size `γ`: keep `1 - γ deg(i)` and take `γ` along every edge. -/
noncomputable def heatWeights (γ : ℝ) : MeanWeights G where
  keep v := 1 - γ * G.toSheaf.degree v
  down _ := γ
  up _ := γ
  sum_eq_one v := by
    simp only [Finset.sum_const, nsmul_eq_mul, NetworkSheaf.degree]
    push_cast
    ring

/-- With the heat shares, **the mean dynamics is sheaf heat diffusion**: one step is
`x ↦ x - γ L x` for the sheaf Laplacian `L`. -/
theorem meanStep_heatWeights (hG : G.IsConsistent) (γ : ℝ) (x : G.toSheaf.Cochain0) :
    meanStep (heatWeights γ) x = diffusionStep G.toSheaf.laplacian γ x := by
  simp only [diffusionStep, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    G.laplacian_apply_of_consistent hG, Finset.smul_sum, smul_add, meanStep, heatWeights]
  have hs1 := G.toSheaf.sum_single_smul G.fine (fun _ ↦ γ) x
  have hs2 := G.toSheaf.sum_single_smul G.coarse (fun _ ↦ γ) x
  have key : ∀ e, γ • (PiLp.single 2 (G.fine e)
      (x (G.fine e) - Matrix.toEuclideanLin (G.embedding e) (x (G.coarse e))) :
        G.toSheaf.Cochain0) +
      γ • (PiLp.single 2 (G.coarse e)
      (x (G.coarse e) - Matrix.toEuclideanLin (G.embedding e)ᵀ (x (G.fine e))) :
        G.toSheaf.Cochain0) =
      ((PiLp.single 2 (G.fine e) (γ • x (G.fine e)) : G.toSheaf.Cochain0) +
        PiLp.single 2 (G.coarse e) (γ • x (G.coarse e))) -
      ((PiLp.single 2 (G.fine e) (γ • Matrix.toEuclideanLin (G.embedding e) (x (G.coarse e))) :
          G.toSheaf.Cochain0) +
        PiLp.single 2 (G.coarse e)
          (γ • Matrix.toEuclideanLin (G.embedding e)ᵀ (x (G.fine e)))) := by
    intro e
    simp only [PiLp.single_sub, G.toSheaf.single_smul, smul_sub]
    abel
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2]
  refine PiLp.ext fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.sub_apply, Finset.sum_const, nsmul_eq_mul,
    NetworkSheaf.degree, toSheaf, sub_smul, one_smul, mul_comm γ]
  push_cast
  simp only [mul_smul, add_smul]
  abel

/-- With heat shares of nonzero step size, **the fixed points of the mean dynamics are exactly the
global sections**. -/
theorem meanStep_heatWeights_eq_self_iff (hG : G.IsConsistent) {γ : ℝ} (hγ : γ ≠ 0)
    (x : G.toSheaf.Cochain0) :
    meanStep (heatWeights γ) x = x ↔ x ∈ G.toSheaf.globalSections := by
  rw [meanStep_heatWeights hG, ← G.toSheaf.ker_laplacian, LinearMap.mem_ker]
  simp only [diffusionStep, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    sub_eq_self, smul_eq_zero, hγ, false_or]

/-- **Section 6.6 for the mean dynamics.** In a consistent network with heat shares of step size
`0 < γ`, and `γ λ < 2` for every eigenvalue `λ` of the Laplacian, the means converge from every
start to the orthogonal projection of the start onto the global sections. -/
theorem meanStep_tendsto (hG : G.IsConsistent) {n : ℕ} (hn : finrank ℝ G.toSheaf.Cochain0 = n)
    {γ : ℝ} (hγ : 0 < γ) (hstep : ∀ i, γ * G.toSheaf.laplacian_isSymmetric.eigenvalues hn i < 2)
    (x : G.toSheaf.Cochain0) :
    Tendsto (fun t : ℕ ↦ (meanStep (heatWeights (G := G) γ))^[t] x) atTop
      (𝓝 (G.toSheaf.globalSections.starProjection x)) := by
  have heq : meanStep (heatWeights (G := G) γ) = diffusionStep G.toSheaf.laplacian γ :=
    funext (meanStep_heatWeights hG γ)
  simp_rw [heq, ← pow_apply_eq_iterate]
  exact G.toSheaf.tendsto_diffusion hn hγ hstep x

/-- **The mean part of Theorem 25, without the limit.** For a consistent and connected network
and mixing shares with `a_ii > 0` and nonnegative edge shares, the mean dynamics converges from
every start. We do not prove this statement. The paper argues with Gerschgorin discs, which bound
the eigenvalues but do not exclude non-trivial Jordan blocks or complex eigenvalues of modulus one,
since `M` is not symmetric. The limit need not be the orthogonal projection onto the global
sections, and the paper's description of it (Equation 36) is wrong (`Chain`). -/
def MeanDynamicsConverges : Prop :=
  ∀ (N E : Type) [Fintype N] [Fintype E] [DecidableEq N] (G : CausalAbstractionNetwork N E)
    (W : MeanWeights G), G.IsConsistent → G.toSheaf.graph.Connected →
    (∀ v, 0 < W.keep v) → (∀ e, 0 ≤ W.down e) → (∀ e, 0 ≤ W.up e) →
    ∀ x, ∃ y, Tendsto (fun t : ℕ ↦ (meanStep W)^[t] x) atTop (𝓝 y)

end CausalAbstractionNetwork

/-! ## Theorem 25 places the limit in the wrong kernel -/

namespace PathOfThree

open CausalAbstractionNetwork

/-- Three agents on a path `a ∼ b ∼ c`, each with one variable. -/
inductive Node
  /-- The end agent `a`. -/
  | a
  /-- The middle agent `b`. -/
  | b
  /-- The end agent `c`. -/
  | c
  deriving DecidableEq, Fintype

/-- The two edges: `a` and `c` are both refinements of `b`. -/
inductive Edge
  /-- The edge with fine end `a` and coarse end `b`. -/
  | ab
  /-- The edge with fine end `c` and coarse end `b`. -/
  | cb
  deriving DecidableEq, Fintype

/-- The finer end of each edge. -/
def fine : Edge → Node
  | .ab => .a
  | .cb => .c

/-- The path of three agents. Every embedding is the `1 × 1` identity, so the sheaf is the constant
sheaf and the Laplacian is the graph Laplacian of the path, with degrees `1, 2, 1`. The identity
edges make `a ⩽ b` and `b ⩽ a` both CLCAs, so the poset of Eq. (11) would not be antisymmetric;
`Chain` avoids this. -/
noncomputable def network : CausalAbstractionNetwork Node Edge where
  dim _ := 1
  fine := fine
  coarse _ := .b
  embedding _ := 1

/-- The network is consistent. -/
theorem consistent : network.IsConsistent := fun _ ↦ IsStiefel.one

/-- The network is connected. -/
theorem connected : network.toSheaf.graph.Connected := by
  have h1 := network.toSheaf.graph_adj_of_edge .ab (by simp [network, fine])
  have h2 := network.toSheaf.graph_adj_of_edge .cb (by simp [network, fine])
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v ↦ ?_, ⟨.b⟩⟩
  have h : ∀ w, network.toSheaf.graph.Reachable .b w := by
    rintro (_ | _ | _)
    · exact h1.reachable.symm
    · rfl
    · exact h2.reachable.symm
  exact (h u).symm.trans (h v)

/-- The end agent `a` has degree one. -/
theorem degree_a : network.toSheaf.degree .a = 1 := by decide
/-- The middle agent `b` has degree two. -/
theorem degree_b : network.toSheaf.degree .b = 2 := by decide
/-- The end agent `c` has degree one. -/
theorem degree_c : network.toSheaf.degree .c = 1 := by decide

/-- The values `1, √2, 1` of the vector `u = D^{1/2} (1, 1, 1)`. -/
noncomputable def uValue : Node → ℝ
  | .b => Real.sqrt 2
  | _ => 1

/-- The vector `u = D^{1/2} v` built from the global section `v = (1, 1, 1)`, as in the proof of
Theorem 25. -/
noncomputable def u : network.toSheaf.Cochain0 :=
  WithLp.toLp 2 fun w ↦ (WithLp.toLp 2 ![uValue w] : EuclideanSpace ℝ (Fin 1))

/-- The `1 × 1` identity embedding acts as the identity. -/
theorem toEuclideanLin_one_apply (y : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) y = y := by
  apply WithLp.ofLp_injective 2; simp

/-- The constant cochain `v = (1, 1, 1)`. -/
noncomputable def ones : network.toSheaf.Cochain0 :=
  WithLp.toLp 2 fun _ ↦ (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))

/-- The constant cochain is a global section. -/
theorem ones_mem : ones ∈ network.toSheaf.globalSections := by
  rw [network.mem_globalSections_iff]
  rintro (_ | _) <;> exact (toEuclideanLin_one_apply _).symm

/-- `D^{-1/2} u = (1, 1, 1)`. -/
theorem nodeScale_u :
    network.toSheaf.nodeScale (fun v ↦ (Real.sqrt (network.toSheaf.degree v))⁻¹) u = ones := by
  refine PiLp.ext fun w ↦ ?_
  rw [NetworkSheaf.nodeScale_apply]
  cases w
  · change (Real.sqrt (network.toSheaf.degree .a))⁻¹ •
      (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![1]
    rw [degree_a]; simp
  · change (Real.sqrt (network.toSheaf.degree .b))⁻¹ •
      (WithLp.toLp 2 ![Real.sqrt 2] : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![1]
    rw [degree_b]
    refine PiLp.ext fun i ↦ ?_; fin_cases i; simp
  · change (Real.sqrt (network.toSheaf.degree .c))⁻¹ •
      (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![1]
    rw [degree_c]; simp

/-- `u` lies in the kernel of the normalized Laplacian `L̃`. -/
theorem normalizedLaplacian_u : network.toSheaf.normalizedLaplacian u = 0 := by
  apply NetworkSheaf.normalizedLaplacian_eq_zero
  rw [nodeScale_u]
  exact ones_mem

/-- `u` is not a global section: `u_a = 1` but `V_ab u_b = √2`. -/
theorem u_not_mem : u ∉ network.toSheaf.globalSections := by
  intro h
  have he : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![Real.sqrt 2] := by
    have := network.mem_globalSections_iff.1 h .ab
    exact this.trans (toEuclideanLin_one_apply _)
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) he
  have hs : Real.sqrt 2 ≠ 1 := by
    intro h1
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [h1] at this
    norm_num at this
  simp at this
  exact hs this.symm

/-- **Theorem 25 and Equation 91 fail on the path of three.** The path is consistent and connected
(`consistent`, `connected`), and the heat shares with step `γ = 1/4` keep a positive share
`a_ii > 0` at every node. The vector `u = D^{1/2}(1, 1, 1)` lies in the kernel of the normalized
Laplacian (`normalizedLaplacian_u`), yet it is neither a global section (`u_not_mem`) nor a fixed
point of the mean dynamics. The paper claims (Equation 91) that every such `u` is a fixed point and
that the limit means are built from such vectors (Equation 36). -/
theorem u_not_fixed : meanStep (heatWeights (G := network) (1 / 4)) u ≠ u := by
  rw [Ne, meanStep_heatWeights_eq_self_iff consistent (by norm_num)]
  exact u_not_mem

/-- The heat shares with `γ = 1/4` keep a positive share at every node, as Theorem 25 requires. -/
theorem heatWeights_keep_pos (v : Node) : 0 < (heatWeights (G := network) (1 / 4)).keep v := by
  cases v <;> simp [heatWeights, degree_a, degree_b, degree_c] <;> norm_num

end PathOfThree

/-! ## A chain of three agents with dimensions `3, 2, 1` -/

namespace Chain

open CausalAbstractionNetwork Examples

/-- Three agents on a chain `a ⩽ b ⩽ c` with three, two and one variables. -/
inductive Node
  /-- The finest agent, with three variables. -/
  | a
  /-- The middle agent, with two variables. -/
  | b
  /-- The coarsest agent, with one variable. -/
  | c
  deriving DecidableEq, Fintype

/-- The two edges of the transitive reduction. -/
inductive Edge
  /-- The edge from `a` up to `b`. -/
  | ab
  /-- The edge from `b` up to `c`. -/
  | bc
  deriving DecidableEq, Fintype

/-- The dimensions `3, 2, 1`, distinct as the paper assumes. -/
def dim : Node → ℕ
  | .a => 3
  | .b => 2
  | .c => 1

/-- The finer end of each edge. -/
def fine : Edge → Node
  | .ab => .a
  | .bc => .b

/-- The coarser end of each edge. -/
def coarse : Edge → Node
  | .ab => .b
  | .bc => .c

/-- The embedding `V_ab`, the CLCA with cells `{1}` and `{2, 3}`: every row has exactly one
non-zero entry, so every variable of `a` is relevant. -/
noncomputable def vab : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 3/5; 0, 4/5]

/-- The embedding `V_bc`, the CLCA with the single cell `{1, 2}`; both entries are non-zero. -/
noncomputable def vbc : Matrix (Fin 2) (Fin 1) ℝ := !![3/5; 4/5]

/-- The chain. Its poset `a ⩽ b ⩽ c` is a total order with distinct dimensions, so it is
antisymmetric, its transitive reduction has the two edges, and there is one oriented path between
any two agents, so the functoriality of Definition 7 asks nothing beyond the edges. -/
noncomputable def network : CausalAbstractionNetwork Node Edge where
  dim := dim
  fine := fine
  coarse := coarse
  embedding
    | .ab => vab
    | .bc => vbc

/-- Both embeddings are Stiefel. -/
theorem consistent : network.IsConsistent := by
  rintro (_ | _)
  · change IsStiefel vab; unfold vab; stiefel_tac
  · change IsStiefel vbc; unfold vbc; stiefel_tac

/-- The chain is connected through `b`. -/
theorem connected : network.toSheaf.graph.Connected := by
  have h1 := network.toSheaf.graph_adj_of_edge .ab (by simp [network, fine, coarse])
  have h2 := network.toSheaf.graph_adj_of_edge .bc (by simp [network, fine, coarse])
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v ↦ ?_, ⟨.b⟩⟩
  have h : ∀ w, network.toSheaf.graph.Reachable .b w := by
    rintro (_ | _ | _)
    · exact h1.reachable.symm
    · rfl
    · exact h2.reachable
  exact (h u).symm.trans (h v)

/-- The end agent `a` has degree one. -/
theorem degree_a : network.toSheaf.degree .a = 1 := by decide
/-- The middle agent `b` has degree two. -/
theorem degree_b : network.toSheaf.degree .b = 2 := by decide
/-- The end agent `c` has degree one. -/
theorem degree_c : network.toSheaf.degree .c = 1 := by decide

/-- The value `V_ab V_bc 1 = (3/5, 12/25, 16/25)` of the global section at `a`. -/
noncomputable def secA : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3/5, 12/25, 16/25]
/-- The value `V_bc 1 = (3/5, 4/5)` of the global section at `b`. -/
noncomputable def secB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3/5, 4/5]
/-- The value `1` of the global section at `c`. -/
noncomputable def secC : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

/-- `V_ab` sends `secB` to `secA`. -/
theorem vab_secB : Matrix.toEuclideanLin vab secB = secA := by
  apply WithLp.ofLp_injective 2
  simp only [Matrix.ofLp_toLpLin]
  ext i
  fin_cases i <;> simp [secA, secB, vab, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- `V_bc` sends `secC` to `secB`. -/
theorem vbc_secC : Matrix.toEuclideanLin vbc secC = secB := by
  apply WithLp.ofLp_injective 2
  simp only [Matrix.ofLp_toLpLin]
  ext i
  fin_cases i <;> simp [secB, secC, vbc, Matrix.mulVec, dotProduct]

/-- The global section `v` generated by the value `1` at the coarsest agent. -/
noncomputable def sec : network.toSheaf.Cochain0 :=
  WithLp.toLp 2 fun w ↦ match w with
    | .a => secA
    | .b => secB
    | .c => secC

/-- `sec` is a global section. -/
theorem sec_mem : sec ∈ network.toSheaf.globalSections := by
  rw [network.mem_globalSections_iff]
  rintro (_ | _)
  · exact vab_secB.symm
  · exact vbc_secC.symm

/-- The vector `u = D^{1/2} v`, as in the proof of Theorem 25: it multiplies the value at `b`, of
degree two, by `√2`. -/
noncomputable def u : network.toSheaf.Cochain0 :=
  WithLp.toLp 2 fun w ↦ match w with
    | .a => secA
    | .b => Real.sqrt 2 • secB
    | .c => secC

/-- `D^{-1/2} u = v`. -/
theorem nodeScale_u :
    network.toSheaf.nodeScale (fun v ↦ (Real.sqrt (network.toSheaf.degree v))⁻¹) u = sec := by
  refine PiLp.ext fun w ↦ ?_
  rw [NetworkSheaf.nodeScale_apply]
  cases w
  · change (Real.sqrt (network.toSheaf.degree .a))⁻¹ • secA = secA
    rw [degree_a]; simp
  · change (Real.sqrt (network.toSheaf.degree .b))⁻¹ • (Real.sqrt 2 • secB) = secB
    rw [degree_b, smul_smul]
    have h2 : (Real.sqrt ((2 : ℕ) : ℝ))⁻¹ * Real.sqrt 2 = 1 := by
      rw [Nat.cast_ofNat]
      exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num))
    rw [h2, one_smul]
  · change (Real.sqrt (network.toSheaf.degree .c))⁻¹ • secC = secC
    rw [degree_c]; simp

/-- `u` lies in the kernel of the normalized Laplacian `L̃`. -/
theorem normalizedLaplacian_u : network.toSheaf.normalizedLaplacian u = 0 := by
  apply NetworkSheaf.normalizedLaplacian_eq_zero
  rw [nodeScale_u]
  exact sec_mem

/-- `u` is not a global section: on the edge `bc`, `u_b = √2 (3/5, 4/5)` but
`V_bc u_c = (3/5, 4/5)`. -/
theorem u_not_mem : u ∉ network.toSheaf.globalSections := by
  intro h
  have he : Real.sqrt 2 • secB = secB := by
    have := network.mem_globalSections_iff.1 h .bc
    exact this.trans vbc_secC
  have h0 := coord he 0
  simp [secB] at h0

/-- **Theorem 25 and Equation 91 fail on a network that meets the paper's hypotheses.** The chain
is consistent and connected (`consistent`, `connected`), its embeddings are CLCAs in which every
variable is relevant, its dimensions are distinct, and its poset is antisymmetric. The heat shares
with `γ = 1/4` keep a positive share at every node (`heatWeights_keep_pos`). The vector
`u = D^{1/2} v` lies in the kernel of the normalized Laplacian (`normalizedLaplacian_u`), yet it is
neither a global section (`u_not_mem`) nor a fixed point of the mean dynamics. -/
theorem u_not_fixed : meanStep (heatWeights (G := network) (1 / 4)) u ≠ u := by
  rw [Ne, meanStep_heatWeights_eq_self_iff consistent (by norm_num)]
  exact u_not_mem

/-- The heat shares with `γ = 1/4` keep a positive share at every node, as Theorem 25 requires. -/
theorem heatWeights_keep_pos (v : Node) : 0 < (heatWeights (G := network) (1 / 4)).keep v := by
  cases v <;> simp [heatWeights, degree_a, degree_b, degree_c] <;> norm_num

end Chain

end AbstractionNetworks
