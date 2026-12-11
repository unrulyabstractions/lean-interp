import Mathlib

/-!
# Weighted graphs and their Laplacians

A **weighted graph** on a finite vertex set puts a nonnegative weight `W v w` on every pair of
vertices, the same in both directions. A weight of `0` means "no edge". The **degree** of a vertex
is the total weight at it, `d v = Σ_w W v w`.

Two matrices describe how a function on the vertices varies along the edges.

* The **combinatorial Laplacian** `L = D - W`, with `D` the diagonal matrix of degrees. Its
  quadratic form is `xᵀ L x = ½ Σ_{v,w} W v w (x v - x w)²`, the total squared change along the
  edges. So `L` is positive semidefinite, and `L x = 0` exactly when `x` is constant along every
  edge of positive weight, that is, constant on each connected component.
* The **normalized Laplacian** `𝓛 = I - D^{-1/2} W D^{-1/2}` (Chung's convention). At a vertex of
  degree `0` the factor `D^{-1/2}` is `0` (Lean's `0⁻¹ = 0`), so `𝓛` acts there as the identity.
  Its eigenvalues lie in `[0, 2]`.

Away from isolated vertices the normalized Laplacian is the combinatorial one seen through
`D^{-1/2}`: `D^{-1/2} L D^{-1/2} = 𝓛 - J`, where `J` is the diagonal indicator of the vertices of
degree `0`. The two formalizations in this repository use the two sides of this identity:
Rios-Sialer's spectral distance (after Gu, Hua and Liu) uses `𝓛`, and D'Acunto, Di Lorenzo and
Barbarossa (Equation 37) use `D^{-1/2} L D^{-1/2}`.

A simple graph is a weighted graph with weights `0` and `1`. Then the combinatorial Laplacian is
Mathlib's `SimpleGraph.lapMatrix` (`laplacian_toWeightedGraph`).

Coarsening a weighted graph along a map of vertices `f : V → U` adds up the weights between the
fibres. The Laplacian of the coarsened graph is `Bᵀ L B`, where `B` is the 0/1 matrix of `f`
(`laplacian_coarsen`).

## Main declarations

* `WeightedGraph`, `WeightedGraph.degree`, `WeightedGraph.support` (the simple graph of edges of
  positive weight).
* `WeightedGraph.laplacian`, `dotProduct_laplacian_mulVec`, `posSemidef_laplacian`,
  `laplacian_mulVec_eq_zero_iff`, `laplacian_mulVec_eq_zero_iff_reachable`,
  `finrank_ker_laplacian` (the kernel has one dimension per connected component).
* `WeightedGraph.normalizedLaplacian`, `posSemidef_normalizedLaplacian`,
  `posSemidef_two_sub_normalizedLaplacian`, `eigenvalues_normalizedLaplacian_mem_Icc`.
* `WeightedGraph.invSqrtDegree_mul_laplacian_mul_invSqrtDegree`: `D^{-1/2} L D^{-1/2} = 𝓛 - J`.
* `SimpleGraph.toWeightedGraph`, `laplacian_toWeightedGraph`, `support_toWeightedGraph`.
* `WeightedGraph.coarsen`, `laplacian_coarsen`.
-/

open Matrix Finset Module

/-- A **finite weighted graph** on the vertex type `V`: a symmetric matrix of nonnegative weights.
The weight `weight v w` is the strength of the edge between `v` and `w`; `0` means no edge. A
positive diagonal entry is a loop. -/
structure WeightedGraph (V : Type*) where
  /-- The weight of the edge between two vertices. -/
  weight : Matrix V V ℝ
  /-- Edges are undirected: the weight is the same in both directions. -/
  weight_comm : ∀ v w, weight v w = weight w v
  /-- Weights are never negative. -/
  weight_nonneg : ∀ v w, 0 ≤ weight v w

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

/-- The **support graph**: the simple graph with an edge between two distinct vertices when the
weight between them is not zero. Its connected components are those of the weighted graph. -/
def support : SimpleGraph V where
  Adj v w := v ≠ w ∧ G.weight v w ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [G.weight_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in the support graph. -/
theorem support_adj {v w : V} : G.support.Adj v w ↔ v ≠ w ∧ G.weight v w ≠ 0 := Iff.rfl

section Degree

variable [Fintype V]

/-- The **degree** of a vertex: the total weight of the edges at it, `d v = Σ_w W v w`. -/
def degree (v : V) : ℝ := ∑ w, G.weight v w

/-- Degrees are never negative. -/
theorem degree_nonneg (v : V) : 0 ≤ G.degree v :=
  sum_nonneg fun w _ ↦ G.weight_nonneg v w

/-- **Swapping the ends of every edge.** A sum over ordered pairs weighted by `W` does not change
when the two ends of each pair are exchanged, because `W` is symmetric. -/
theorem sum_weight_mul_swap (f : V → V → ℝ) :
    ∑ v, ∑ w, G.weight v w * f v w = ∑ v, ∑ w, G.weight v w * f w v := by
  rw [Finset.sum_comm]
  simp only [G.weight_comm]

/-- Twice a weighted double sum is the weighted double sum of the term and its swap. -/
theorem two_mul_sum_weight_mul (f : V → V → ℝ) :
    2 * ∑ v, ∑ w, G.weight v w * f v w = ∑ v, ∑ w, G.weight v w * (f v w + f w v) := by
  rw [two_mul]
  nth_rewrite 2 [G.sum_weight_mul_swap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by ring

end Degree

/-! ## The combinatorial Laplacian -/

section Laplacian

variable [Fintype V] [DecidableEq V]

/-- The **combinatorial Laplacian** `L = D - W`, with `D` the diagonal matrix of degrees. -/
def laplacian : Matrix V V ℝ := diagonal G.degree - G.weight

/-- The entries of the Laplacian: the degree on the diagonal, minus the weight. -/
theorem laplacian_apply (v w : V) :
    G.laplacian v w = (if v = w then G.degree v else 0) - G.weight v w := by
  rw [laplacian, Matrix.sub_apply, Matrix.diagonal_apply]

/-- The Laplacian is symmetric. -/
theorem isHermitian_laplacian : G.laplacian.IsHermitian := by
  ext v w
  rw [conjTranspose_apply, star_trivial, laplacian_apply, laplacian_apply, G.weight_comm w v]
  by_cases h : w = v
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The Laplacian at a vertex: `(L x) v = Σ_w W v w (x v - x w)`. -/
theorem laplacian_mulVec_apply (x : V → ℝ) (v : V) :
    (G.laplacian *ᵥ x) v = ∑ w, G.weight v w * (x v - x w) := by
  rw [laplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, degree, Finset.sum_mul]
  simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- The Laplacian acting on vector-valued functions: `Σ_w L v w • y w = Σ_w W v w • (y v - y w)`.
This is the form a sheaf Laplacian with identity restriction maps takes. -/
theorem sum_laplacian_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (y : V → M) (v : V) :
    ∑ w, G.laplacian v w • y w = ∑ w, G.weight v w • (y v - y w) := by
  simp only [laplacian_apply, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_sub, degree, Finset.sum_smul]

/-- **The Dirichlet energy.** The quadratic form of the Laplacian is half the weighted sum of the
squared changes along all ordered pairs: `xᵀ L x = ½ Σ_{v,w} W v w (x v - x w)²`. -/
theorem dotProduct_laplacian_mulVec (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = (∑ v, ∑ w, G.weight v w * (x v - x w) ^ 2) / 2 := by
  have hform : x ⬝ᵥ (G.laplacian *ᵥ x) = ∑ v, ∑ w, G.weight v w * (x v * (x v - x w)) := by
    simp only [dotProduct, G.laplacian_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  have htwice : 2 * (x ⬝ᵥ (G.laplacian *ᵥ x)) = ∑ v, ∑ w, G.weight v w * (x v - x w) ^ 2 := by
    rw [hform, two_mul_sum_weight_mul]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  linarith

/-- The Dirichlet energy is never negative. -/
theorem dotProduct_laplacian_mulVec_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ (G.laplacian *ᵥ x) := by
  rw [dotProduct_laplacian_mulVec]
  exact div_nonneg (sum_nonneg fun v _ ↦ sum_nonneg fun w _ ↦
    mul_nonneg (G.weight_nonneg v w) (sq_nonneg _)) zero_le_two

/-- **The Laplacian is positive semidefinite.** -/
theorem posSemidef_laplacian : G.laplacian.PosSemidef :=
  .of_dotProduct_mulVec_nonneg G.isHermitian_laplacian fun x ↦ by
    simpa only [star_trivial] using G.dotProduct_laplacian_mulVec_nonneg x

/-- **The kernel of the Laplacian.** `L x = 0` exactly when `x` takes the same value at the two
ends of every edge of non-zero weight. -/
theorem laplacian_mulVec_eq_zero_iff {x : V → ℝ} :
    G.laplacian *ᵥ x = 0 ↔ ∀ v w, G.weight v w ≠ 0 → x v = x w := by
  rw [← G.posSemidef_laplacian.dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_laplacian_mulVec, div_eq_zero_iff, or_iff_left two_ne_zero]
  have hterm : ∀ v w, 0 ≤ G.weight v w * (x v - x w) ^ 2 :=
    fun v w ↦ mul_nonneg (G.weight_nonneg v w) (sq_nonneg _)
  rw [sum_eq_zero_iff_of_nonneg fun v _ ↦ sum_nonneg fun w _ ↦ hterm v w]
  simp only [mem_univ, true_imp_iff, sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm _ w,
    mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  exact forall₂_congr fun v w ↦ or_iff_not_imp_left

/-- **The kernel of the Laplacian is the locally constant functions.** `L x = 0` exactly when `x`
is constant on each connected component of the support graph. -/
theorem laplacian_mulVec_eq_zero_iff_reachable {x : V → ℝ} :
    G.laplacian *ᵥ x = 0 ↔ ∀ v w, G.support.Reachable v w → x v = x w := by
  rw [G.laplacian_mulVec_eq_zero_iff]
  constructor
  · intro h v w ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (h _ _ hadj.2).trans ih
  · intro h v w hvw
    by_cases hsame : v = w
    · rw [hsame]
    · exact h v w (SimpleGraph.Adj.reachable ⟨hsame, hvw⟩)

/-- The Laplacian of a weighted graph has the same kernel as Mathlib's Laplacian of its support
graph. -/
theorem ker_laplacian_eq_ker_lapMatrix [DecidableRel G.support.Adj] :
    LinearMap.ker G.laplacian.mulVecLin = LinearMap.ker (G.support.lapMatrix ℝ).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, G.laplacian_mulVec_eq_zero_iff_reachable,
    SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]

/-- **One kernel dimension per component.** The kernel of the Laplacian has dimension the number
of connected components of the support graph. -/
theorem finrank_ker_laplacian [DecidableRel G.support.Adj] :
    finrank ℝ (LinearMap.ker G.laplacian.mulVecLin) =
      Fintype.card G.support.ConnectedComponent := by
  rw [G.ker_laplacian_eq_ker_lapMatrix,
    SimpleGraph.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix]

end Laplacian

/-! ## Simple graphs as weighted graphs -/

section SimpleGraph

variable [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A **simple graph as a weighted graph**: weight `1` on every edge and `0` elsewhere. The
weight matrix is Mathlib's adjacency matrix. -/
def _root_.SimpleGraph.toWeightedGraph : WeightedGraph V where
  weight := H.adjMatrix ℝ
  weight_comm v w := by simp only [SimpleGraph.adjMatrix_apply, H.adj_comm]
  weight_nonneg v w := by
    by_cases h : H.Adj v w <;> simp [SimpleGraph.adjMatrix_apply, h]

/-- The degree of a simple graph as a weighted graph is its number of neighbours. -/
theorem degree_toWeightedGraph (v : V) : H.toWeightedGraph.degree v = H.degree v := by
  simp only [degree, SimpleGraph.toWeightedGraph, SimpleGraph.adjMatrix_apply,
    SimpleGraph.degree_eq_sum_if_adj]

/-- **Agreement with Mathlib.** The Laplacian of a simple graph as a weighted graph is Mathlib's
`SimpleGraph.lapMatrix`. -/
theorem laplacian_toWeightedGraph [DecidableEq V] :
    H.toWeightedGraph.laplacian = H.lapMatrix ℝ := by
  have hdeg : H.toWeightedGraph.degree = fun v ↦ (H.degree v : ℝ) :=
    funext (degree_toWeightedGraph H)
  rw [laplacian, hdeg]
  rfl

omit [Fintype V] in
/-- The support graph of a simple graph, seen as a weighted graph, is the graph itself. -/
theorem support_toWeightedGraph : H.toWeightedGraph.support = H := by
  ext v w
  simp only [support_adj, SimpleGraph.toWeightedGraph, SimpleGraph.adjMatrix_apply, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

end SimpleGraph

/-! ## The normalized Laplacian -/

section Normalized

variable [Fintype V]

/-- The factor `1/√(d v)` of `D^{-1/2}`. At a vertex of degree `0` it is `0`. -/
noncomputable def invSqrtDegree (v : V) : ℝ := (√(G.degree v))⁻¹

/-- The indicator of the **isolated vertices**, those of degree `0`. -/
noncomputable def isolatedIndicator (v : V) : ℝ := if G.degree v = 0 then 1 else 0

/-- **`d · (1/√d)² = 1 - [d = 0]`.** Scaling a degree by the square of its normalizing factor
gives `1`, except at an isolated vertex, where it gives `0`. -/
theorem degree_mul_invSqrtDegree_sq (v : V) :
    G.degree v * G.invSqrtDegree v ^ 2 = 1 - G.isolatedIndicator v := by
  unfold invSqrtDegree isolatedIndicator
  split_ifs with h
  · simp [h]
  · rw [inv_pow, Real.sq_sqrt (G.degree_nonneg v), mul_inv_cancel₀ h, sub_zero]

section Scale

variable {G} {G' : WeightedGraph V} {c : ℝ}

/-- Scaling every weight by `c` scales every degree by `c`. -/
theorem degree_eq_mul (h : ∀ v w, G'.weight v w = c * G.weight v w) (v : V) :
    G'.degree v = c * G.degree v := by
  simp only [degree, h, Finset.mul_sum]

/-- **Scaling by `c > 0` keeps the isolated vertices.** -/
theorem isolatedIndicator_eq_of_weight_eq_mul (hc : 0 < c)
    (h : ∀ v w, G'.weight v w = c * G.weight v w) :
    G'.isolatedIndicator = G.isolatedIndicator := by
  funext v
  simp only [isolatedIndicator, degree_eq_mul h, mul_eq_zero, hc.ne', false_or]

end Scale

variable [DecidableEq V]

/-- The **normalized Laplacian** `𝓛 = I - D^{-1/2} W D^{-1/2}`. At an isolated vertex it acts as
the identity. This is the matrix whose spectrum Gu, Hua and Liu compare. -/
noncomputable def normalizedLaplacian : Matrix V V ℝ :=
  1 - diagonal G.invSqrtDegree * G.weight * diagonal G.invSqrtDegree

/-- The entries of the normalized Laplacian. -/
theorem normalizedLaplacian_apply (v w : V) :
    G.normalizedLaplacian v w =
      (if v = w then 1 else 0) - G.invSqrtDegree v * G.weight v w * G.invSqrtDegree w := by
  rw [normalizedLaplacian, Matrix.sub_apply, Matrix.one_apply, mul_diagonal, diagonal_mul]

/-- **Scaling by `c > 0` keeps the normalized Laplacian.** Only relative weights matter. -/
theorem normalizedLaplacian_eq_of_weight_eq_mul {G' : WeightedGraph V} {c : ℝ} (hc : 0 < c)
    (h : ∀ v w, G'.weight v w = c * G.weight v w) :
    G'.normalizedLaplacian = G.normalizedLaplacian := by
  have hfactor : ∀ v, G'.invSqrtDegree v = (√c)⁻¹ * G.invSqrtDegree v := fun v ↦ by
    rw [invSqrtDegree, invSqrtDegree, degree_eq_mul h, Real.sqrt_mul hc.le, mul_inv]
  have hc' : (√c)⁻¹ * c * (√c)⁻¹ = 1 := by
    have hsq : √c * √c = c := Real.mul_self_sqrt hc.le
    have hpos : √c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    field_simp
    linarith
  ext v w
  rw [normalizedLaplacian_apply, normalizedLaplacian_apply, hfactor, hfactor, h]
  congr 1
  linear_combination (G.invSqrtDegree v * G.weight v w * G.invSqrtDegree w) * hc'

/-- The normalized Laplacian is symmetric. -/
theorem isHermitian_normalizedLaplacian : G.normalizedLaplacian.IsHermitian := by
  ext v w
  simp only [conjTranspose_apply, star_trivial, normalizedLaplacian_apply, G.weight_comm v w,
    eq_comm (a := v)]
  ring

/-- **Normalizing the combinatorial Laplacian.** `D^{-1/2} L D^{-1/2} = 𝓛 - J`, where `J` is the
diagonal indicator of the isolated vertices. So the two normalizations agree exactly when no vertex
is isolated. -/
theorem invSqrtDegree_mul_laplacian_mul_invSqrtDegree :
    diagonal G.invSqrtDegree * G.laplacian * diagonal G.invSqrtDegree =
      G.normalizedLaplacian - diagonal G.isolatedIndicator := by
  ext v w
  rw [mul_diagonal, diagonal_mul, Matrix.sub_apply, normalizedLaplacian_apply,
    Matrix.diagonal_apply, laplacian_apply]
  by_cases h : v = w
  · subst h
    have hsq := G.degree_mul_invSqrtDegree_sq v
    simp only [↓reduceIte]
    linear_combination hsq
  · simp only [h, ↓reduceIte]
    ring

/-- The normalized Laplacian is the normalized combinatorial Laplacian plus the isolated
indicator: `𝓛 = D^{-1/2} L D^{-1/2} + J`. -/
theorem normalizedLaplacian_eq :
    G.normalizedLaplacian =
      diagonal G.invSqrtDegree * G.laplacian * diagonal G.invSqrtDegree +
        diagonal G.isolatedIndicator := by
  rw [invSqrtDegree_mul_laplacian_mul_invSqrtDegree, sub_add_cancel]

/-- The isolated indicator is a nonnegative diagonal, hence positive semidefinite. -/
theorem posSemidef_isolatedIndicator : (diagonal G.isolatedIndicator).PosSemidef :=
  PosSemidef.diagonal fun v ↦ by unfold isolatedIndicator; split_ifs <;> norm_num

/-- **The normalized Laplacian is positive semidefinite.** -/
theorem posSemidef_normalizedLaplacian : G.normalizedLaplacian.PosSemidef := by
  rw [normalizedLaplacian_eq]
  refine PosSemidef.add ?_ G.posSemidef_isolatedIndicator
  have h := G.posSemidef_laplacian.conjTranspose_mul_mul_same (diagonal G.invSqrtDegree)
  rwa [diagonal_conjTranspose, star_trivial] at h

/-- The **signless Laplacian** `D + W`. Its quadratic form is
`½ Σ_{v,w} W v w (x v + x w)²`. -/
def signlessLaplacian : Matrix V V ℝ := diagonal G.degree + G.weight

/-- The entries of the signless Laplacian: the degree on the diagonal, plus the weight. -/
theorem signlessLaplacian_apply (v w : V) :
    G.signlessLaplacian v w = (if v = w then G.degree v else 0) + G.weight v w := by
  rw [signlessLaplacian, Matrix.add_apply, Matrix.diagonal_apply]

/-- The signless Laplacian at a vertex: `((D + W) x) v = Σ_w W v w (x v + x w)`. -/
theorem signlessLaplacian_mulVec_apply (x : V → ℝ) (v : V) :
    (G.signlessLaplacian *ᵥ x) v = ∑ w, G.weight v w * (x v + x w) := by
  rw [signlessLaplacian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, degree,
    Finset.sum_mul]
  simp only [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- The signless Laplacian is symmetric. -/
theorem isHermitian_signlessLaplacian : G.signlessLaplacian.IsHermitian := by
  ext v w
  rw [conjTranspose_apply, star_trivial, signlessLaplacian_apply, signlessLaplacian_apply,
    G.weight_comm w v]
  by_cases h : w = v
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The quadratic form of the signless Laplacian:
`xᵀ (D + W) x = ½ Σ_{v,w} W v w (x v + x w)²`. -/
theorem dotProduct_signlessLaplacian_mulVec (x : V → ℝ) :
    x ⬝ᵥ (G.signlessLaplacian *ᵥ x) = (∑ v, ∑ w, G.weight v w * (x v + x w) ^ 2) / 2 := by
  have hform : x ⬝ᵥ (G.signlessLaplacian *ᵥ x) =
      ∑ v, ∑ w, G.weight v w * (x v * (x v + x w)) := by
    simp only [dotProduct, G.signlessLaplacian_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  have htwice : 2 * (x ⬝ᵥ (G.signlessLaplacian *ᵥ x)) =
      ∑ v, ∑ w, G.weight v w * (x v + x w) ^ 2 := by
    rw [hform, two_mul_sum_weight_mul]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  linarith

/-- The signless Laplacian is positive semidefinite. -/
theorem posSemidef_signlessLaplacian : G.signlessLaplacian.PosSemidef :=
  .of_dotProduct_mulVec_nonneg G.isHermitian_signlessLaplacian fun x ↦ by
    rw [star_trivial, dotProduct_signlessLaplacian_mulVec]
    exact div_nonneg (sum_nonneg fun v _ ↦ sum_nonneg fun w _ ↦
      mul_nonneg (G.weight_nonneg v w) (sq_nonneg _)) zero_le_two

/-- `2 - 𝓛 = D^{-1/2} (D + W) D^{-1/2} + J`. -/
theorem two_sub_normalizedLaplacian :
    (2 : ℝ) • (1 : Matrix V V ℝ) - G.normalizedLaplacian =
      diagonal G.invSqrtDegree * G.signlessLaplacian * diagonal G.invSqrtDegree +
        diagonal G.isolatedIndicator := by
  ext v w
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [mul_diagonal, diagonal_mul, normalizedLaplacian_apply, Matrix.diagonal_apply,
    signlessLaplacian_apply]
  by_cases h : v = w
  · subst h
    have hsq := G.degree_mul_invSqrtDegree_sq v
    simp only [↓reduceIte]
    linear_combination -hsq
  · simp only [h, ↓reduceIte]
    ring

/-- **`2 - 𝓛` is positive semidefinite.** -/
theorem posSemidef_two_sub_normalizedLaplacian :
    ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normalizedLaplacian).PosSemidef := by
  rw [two_sub_normalizedLaplacian]
  refine PosSemidef.add ?_ G.posSemidef_isolatedIndicator
  have h := G.posSemidef_signlessLaplacian.conjTranspose_mul_mul_same (diagonal G.invSqrtDegree)
  rwa [diagonal_conjTranspose, star_trivial] at h

/-- **The spectrum of the normalized Laplacian lies in `[0, 2]`.** -/
theorem eigenvalues_normalizedLaplacian_mem_Icc (v : V) :
    G.isHermitian_normalizedLaplacian.eigenvalues v ∈ Set.Icc (0 : ℝ) 2 := by
  refine ⟨G.posSemidef_normalizedLaplacian.eigenvalues_nonneg v, ?_⟩
  set A := G.normalizedLaplacian
  have hA := G.isHermitian_normalizedLaplacian
  have hgap := G.posSemidef_two_sub_normalizedLaplacian
  set v' := hA.eigenvectorBasis v
  have hunit : (star ⇑v' ⬝ᵥ ⇑v' : ℝ) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
      hA.eigenvectorBasis.orthonormal.1 v, one_pow]
  have h := hgap.dotProduct_mulVec_nonneg (⇑v')
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hunit,
    hA.mulVec_eigenvectorBasis, dotProduct_smul, hunit] at h
  simpa using h

end Normalized

/-! ## Coarsening along a map of vertices -/

section Coarsen

variable {U : Type*} [DecidableEq U]

/-- The 0/1 matrix `B` of a map `f`: `B x a = 1` when `f x = a`, and `0` otherwise. -/
def mapMatrix (f : V → U) : Matrix V U ℝ := fun x a ↦ if f x = a then 1 else 0

variable [Fintype V]

/-- The entries of `Bᵀ M B` add up `M` over the two fibres. -/
theorem transpose_mapMatrix_mul_mul_apply (f : V → U) (M : Matrix V V ℝ) (a b : U) :
    ((mapMatrix f)ᵀ * M * mapMatrix f) a b =
      ∑ x, ∑ y, if f x = a ∧ f y = b then M x y else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mapMatrix, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : f y = b <;> simp [hy]

/-- Conjugating a diagonal matrix by the 0/1 matrix of a map adds up its entries over each
fibre. -/
theorem transpose_mapMatrix_mul_diagonal_mul [DecidableEq V] (f : V → U) (d : V → ℝ) :
    (mapMatrix f)ᵀ * diagonal d * mapMatrix f =
      diagonal fun a ↦ ∑ x, if f x = a then d x else 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mapMatrix, Matrix.diagonal_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> rfl
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.symm.trans h1) h

/-- **Coarsening** a weighted graph along `f : V → U`: the weight between `a` and `b` is the total
weight between the fibres `f⁻¹ a` and `f⁻¹ b`, that is, `W' = Bᵀ W B`. -/
def coarsen (f : V → U) : WeightedGraph U where
  weight := (mapMatrix f)ᵀ * G.weight * mapMatrix f
  weight_comm a b := by
    rw [transpose_mapMatrix_mul_mul_apply, transpose_mapMatrix_mul_mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    exact if_congr and_comm (G.weight_comm x y) rfl
  weight_nonneg a b := by
    rw [transpose_mapMatrix_mul_mul_apply]
    refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_
    split_ifs
    · exact G.weight_nonneg x y
    · exact le_rfl

/-- The weight between two coarse vertices is the total weight between their fibres. -/
theorem coarsen_weight_apply (f : V → U) (a b : U) :
    (G.coarsen f).weight a b = ∑ x, ∑ y, if f x = a ∧ f y = b then G.weight x y else 0 :=
  transpose_mapMatrix_mul_mul_apply f G.weight a b

variable [Fintype U]

/-- The degree of a coarse vertex is the total degree of its fibre. -/
theorem degree_coarsen (f : V → U) (a : U) :
    (G.coarsen f).degree a = ∑ x, if f x = a then G.degree x else 0 := by
  simp only [degree, coarsen_weight_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : f x = a
  · simp only [hx, true_and, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp
  · simp [hx]

/-- **The Laplacian of a coarsening.** Coarsening commutes with taking Laplacians:
`L(coarsen f) = Bᵀ L B`, with `B` the 0/1 matrix of `f`. -/
theorem laplacian_coarsen [DecidableEq V] (f : V → U) :
    (G.coarsen f).laplacian = (mapMatrix f)ᵀ * G.laplacian * mapMatrix f := by
  have hdeg : (G.coarsen f).degree = fun a ↦ ∑ x, if f x = a then G.degree x else 0 :=
    funext (G.degree_coarsen f)
  rw [laplacian, laplacian, Matrix.mul_sub, Matrix.sub_mul, hdeg,
    transpose_mapMatrix_mul_diagonal_mul]
  rfl

end Coarsen

end WeightedGraph
