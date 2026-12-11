import LeanInterp.Wanderings.Spectral
import LeanInterp.AbstractionNetworks.ConstantSheaf

/-!
# Bridge: the spectral distance of Wanderings from the sheaf Laplacian of D'Acunto et al.

Rios-Sialer's *Wanderings* (Section 6, "Observational faithfulness") compares two graphs through
the spectra of their normalized Laplacians `𝓛 = I - D^{-1/2} A D^{-1/2}` (the spectral distance of
Gu, Hua and Liu). D'Acunto, Di Lorenzo and Barbarossa (Section 6.6, Equation 37) normalize the
sheaf Laplacian of a network: `L̃ = D^{-1/2} L D^{-1/2}`.

This file puts a simple graph `H` into D'Acunto's framework. Its **dart network** has the
vertices of `H` as nodes and one oriented edge for each direction of each edge of `H` (Mathlib's
darts). The constant sheaf with stalk `ℝ` on it (`dartSheaf`) has identity restriction maps.

* Its weighted graph has weight `2` on every edge of `H` (`dartSheaf_weight`), so its normalized
  Laplacian is the one of `H` (normalizing ignores the factor `2`).
* D'Acunto's `L̃` acts as the matrix `𝓛 - J`, where `J` marks the isolated vertices of `H`
  (`dartSheaf_normalizedLaplacian_apply`). Its characteristic polynomial is that of `𝓛 - J`
  (`charpoly_dartSheaf_normalizedLaplacian`).
* **When `H` has no isolated vertex**, the two normalized Laplacians have the same spectrum
  (`laplacianSpectrum_eq_roots_dartSheaf`). So Wanderings' spectral distance is computed from
  D'Acunto's normalized sheaf Laplacians (`graphSpectralDistance_eq_dartSheaf`).
* **Where they differ.** At an isolated vertex `𝓛` acts as the identity and `L̃` as zero. Two
  isolated vertices give the spectrum `{1, 1}` in Wanderings and `{0, 0}` for D'Acunto's `L̃`
  (`spectra_differ_on_isolated_vertices`).

## Main declarations

* `dartSheaf`, `dartSheaf_edgeCount`, `dartSheaf_weight`.
* `dartSheaf_normalizedLaplacian_apply`, `charpoly_dartSheaf_normalizedLaplacian`.
* `laplacianSpectrum_eq_roots_dartSheaf`, `graphSpectralDistance_eq_dartSheaf`.
* `spectra_differ_on_isolated_vertices`, `laplacianSpectrum_top_eq_roots_dartSheaf` (the
  hypothesis "no isolated vertex" holds for the edge on two vertices).
-/

noncomputable section

namespace Bridges.WanderingsNetworks

open AbstractionNetworks AbstractionNetworks.NetworkSheaf Matrix Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Cochains of a sheaf with one-dimensional stalks are functions -/

/-- A cochain of the constant sheaf with stalk `ℝ` is a real function on the nodes. -/
def lineCochainEquiv {E : Type*} (head tail : E → V) :
    (constant head tail 1).Cochain0 ≃ₗ[ℝ] (V → ℝ) where
  toFun x v := x v 0
  invFun y := WithLp.toLp 2 fun v ↦ WithLp.toLp 2 fun _ ↦ y v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    refine PiLp.ext fun v ↦ PiLp.ext fun i ↦ ?_
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl

/-- **A sheaf operator that acts by a matrix has that matrix's characteristic polynomial.** If an
operator on the cochains of the constant sheaf with stalk `ℝ` acts as the matrix `M` at every
node, its characteristic polynomial is the one of `M`. -/
theorem charpoly_eq_of_apply {E : Type*} {head tail : E → V}
    (T : (constant head tail 1).Cochain0 →ₗ[ℝ] (constant head tail 1).Cochain0)
    (M : Matrix V V ℝ) (hT : ∀ x v, T x v = ∑ w, M v w • x w) :
    LinearMap.charpoly T = M.charpoly := by
  set e := lineCochainEquiv head tail
  have hconj : e.conj T = M.mulVecLin := by
    refine LinearMap.ext fun y ↦ funext fun v ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      mulVecLin_apply, mulVec, dotProduct]
    change (T (e.symm y)) v 0 = _
    rw [hT, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [← LinearEquiv.charpoly_conj e, hconj, charpoly_mulVecLin]

/-! ## The dart network of a simple graph -/

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The **dart sheaf** of a simple graph: the constant sheaf with stalk `ℝ` on the network whose
oriented edges are the darts of `H`, one for each direction of each edge. Every restriction map is
the identity. -/
abbrev dartSheaf : NetworkSheaf V H.Dart :=
  constant (fun d : H.Dart ↦ d.fst) (fun d : H.Dart ↦ d.snd) 1

/-- Exactly one dart goes from `v` to `w` when they are adjacent, and none otherwise. -/
theorem dartSheaf_edgeCount (v w : V) : (dartSheaf H).edgeCount v w = H.adjMatrix ℝ v w := by
  rw [edgeCount, SimpleGraph.adjMatrix_apply]
  by_cases hadj : H.Adj v w
  · simp only [hadj, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨(v, w), hadj⟩ : H.Dart)]
    · simp
    · intro d _ hne
      have hnot : ¬ (d.fst = v ∧ d.snd = w) := fun ⟨hfst, hsnd⟩ ↦
        hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd))
      simp only [hnot, ↓reduceIte]
    · simp
  · simp only [hadj, ↓reduceIte]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hnot : ¬ (d.fst = v ∧ d.snd = w) := by
      rintro ⟨rfl, rfl⟩
      exact hadj d.adj
    simp only [hnot, ↓reduceIte]

/-- The weighted graph of the dart network has weight `2` on every edge of `H`: one dart in each
direction. -/
theorem dartSheaf_weight (v w : V) :
    (dartSheaf H).weightedGraph.weight v w = 2 * H.toWeightedGraph.weight v w := by
  change (dartSheaf H).edgeCount v w + (dartSheaf H).edgeCount w v = 2 * H.adjMatrix ℝ v w
  rw [dartSheaf_edgeCount, dartSheaf_edgeCount, (SimpleGraph.isSymm_adjMatrix H).apply w v]
  ring

/-- **D'Acunto's normalized Laplacian of the dart sheaf** (Equation 37) acts as the matrix
`𝓛 - J`: Wanderings' normalized Laplacian of `H` minus the indicator of the isolated vertices. -/
theorem dartSheaf_normalizedLaplacian_apply (x : (dartSheaf H).Cochain0) (v : V) :
    (dartSheaf H).normalizedLaplacian x v =
      ∑ w, (Wanderings.normalizedLaplacian H - diagonal H.toWeightedGraph.isolatedIndicator) v w •
        x w := by
  have hscale := dartSheaf_weight H
  rw [constant_normalizedLaplacian_apply,
    WeightedGraph.normalizedLaplacian_eq_of_weight_eq_mul _ two_pos hscale,
    WeightedGraph.isolatedIndicator_eq_of_weight_eq_mul two_pos hscale]

/-- **The characteristic polynomials agree up to the isolated vertices.** D'Acunto's `L̃` of the
dart sheaf has the characteristic polynomial of `𝓛 - J`. -/
theorem charpoly_dartSheaf_normalizedLaplacian :
    LinearMap.charpoly (dartSheaf H).normalizedLaplacian =
      (Wanderings.normalizedLaplacian H - diagonal H.toWeightedGraph.isolatedIndicator).charpoly :=
  charpoly_eq_of_apply _ _ (dartSheaf_normalizedLaplacian_apply H)

omit [DecidableEq V] in
/-- A graph without isolated vertices has no isolated indicator. -/
theorem isolatedIndicator_eq_zero (hdeg : ∀ v, H.degree v ≠ 0) :
    H.toWeightedGraph.isolatedIndicator = 0 := by
  funext v
  simp [WeightedGraph.isolatedIndicator, WeightedGraph.degree_toWeightedGraph, hdeg v]

/-- **The same spectrum without isolated vertices.** If every vertex of `H` has a neighbour, the
spectrum that Wanderings compares (`laplacianSpectrum`) is the multiset of roots of the
characteristic polynomial of D'Acunto's normalized sheaf Laplacian of the dart sheaf. -/
theorem laplacianSpectrum_eq_roots_dartSheaf (hdeg : ∀ v, H.degree v ≠ 0) :
    Wanderings.laplacianSpectrum H =
      (LinearMap.charpoly (dartSheaf H).normalizedLaplacian).roots := by
  have hzero : diagonal (0 : V → ℝ) = 0 := diagonal_zero
  rw [charpoly_dartSheaf_normalizedLaplacian, isolatedIndicator_eq_zero H hdeg, hzero, sub_zero,
    Wanderings.laplacianSpectrum]

/-- **Wanderings' spectral distance from D'Acunto's sheaf Laplacians.** For two graphs without
isolated vertices, the spectral distance of Gu, Hua and Liu is the Wasserstein distance between
the spectra of the normalized sheaf Laplacians (Equation 37) of their dart sheaves. -/
theorem graphSpectralDistance_eq_dartSheaf {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (hH : ∀ v, H.degree v ≠ 0)
    (hK : ∀ w, K.degree w ≠ 0) :
    Wanderings.graphSpectralDistance H K =
      Wanderings.wassersteinOne.dist
        (LinearMap.charpoly (dartSheaf H).normalizedLaplacian).roots
        (LinearMap.charpoly (dartSheaf K).normalizedLaplacian).roots := by
  rw [Wanderings.graphSpectralDistance, laplacianSpectrum_eq_roots_dartSheaf H hH,
    laplacianSpectrum_eq_roots_dartSheaf K hK]

/-! ## Examples -/

/-- **Sanity check: the hypothesis holds on the edge between two vertices.** Both vertices of
`⊤ : SimpleGraph (Fin 2)` have a neighbour, and the shared spectrum is `{0, 2}`. -/
theorem laplacianSpectrum_top_eq_roots_dartSheaf :
    (∀ v, (⊤ : SimpleGraph (Fin 2)).degree v ≠ 0) ∧
      (LinearMap.charpoly (dartSheaf (⊤ : SimpleGraph (Fin 2))).normalizedLaplacian).roots =
        {0, 2} := by
  have hdeg : ∀ v, (⊤ : SimpleGraph (Fin 2)).degree v ≠ 0 := fun v ↦ by
    rw [SimpleGraph.complete_graph_degree]
    decide
  refine ⟨hdeg, ?_⟩
  rw [← laplacianSpectrum_eq_roots_dartSheaf _ hdeg, Wanderings.laplacianSpectrum_top_fin_two]

/-- **Where the normalizations differ: isolated vertices.** On two isolated vertices, Wanderings'
normalized Laplacian is the identity, with spectrum `{1, 1}`. D'Acunto's normalized sheaf
Laplacian of the dart sheaf is zero, with spectrum `{0, 0}`. -/
theorem spectra_differ_on_isolated_vertices :
    Wanderings.laplacianSpectrum (⊥ : SimpleGraph (Fin 2)) = {1, 1} ∧
      (LinearMap.charpoly (dartSheaf (⊥ : SimpleGraph (Fin 2))).normalizedLaplacian).roots =
        {0, 0} := by
  refine ⟨Wanderings.laplacianSpectrum_bot_fin_two, ?_⟩
  have hiso : (⊥ : SimpleGraph (Fin 2)).toWeightedGraph.isolatedIndicator = 1 := by
    funext v
    simp [WeightedGraph.isolatedIndicator, WeightedGraph.degree_toWeightedGraph]
  have hzero : Wanderings.normalizedLaplacian (⊥ : SimpleGraph (Fin 2)) -
      diagonal (⊥ : SimpleGraph (Fin 2)).toWeightedGraph.isolatedIndicator = 0 := by
    rw [hiso, Wanderings.normalizedLaplacian_eq]
    ext i j
    simp
  rw [charpoly_dartSheaf_normalizedLaplacian, hzero, charpoly_zero, Fintype.card_fin,
    roots_pow, roots_X]
  rfl

end Bridges.WanderingsNetworks
