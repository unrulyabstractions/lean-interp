import LeanInterp.AbstractionNetworks.Diffusion
import LeanInterp.AbstractionNetworks.Components
import LeanInterp.Common.GraphLaplacian

/-!
# The constant sheaf: the sheaf Laplacian of a graph

D'Acunto, Di Lorenzo and Barbarossa, Sections 6.3 and 6.6, Equation (37), compared with the
graph Laplacians of `LeanInterp/Common/GraphLaplacian.lean`.

Every network has an underlying **weighted graph**: the weight between two nodes counts the
oriented edges that join them, in either direction (`NetworkSheaf.weightedGraph`). Its degrees are
the paper's degrees (`degree_weightedGraph`), and its support is the paper's underlying simple
graph (`support_weightedGraph`).

The simplest network sheaf puts the same stalk `ℝ^d` on every node and edge, with identity
restriction maps: the **constant sheaf**. A global section is then a choice of vector that is the
same at the two ends of every edge, that is, constant on each connected component. For this sheaf
the sheaf Laplacian is the graph Laplacian `L = D - W` acting on each coordinate
(`constant_laplacian_apply`), and the paper's normalized Laplacian `D^{-1/2} L D^{-1/2}` of
Equation (37) is the shared normalized Laplacian `𝓛` minus the indicator `J` of the isolated
nodes (`constant_normalizedLaplacian_apply`). So for graphs without isolated nodes the paper's
normalized sheaf Laplacian is exactly the normalized Laplacian of Gu, Hua and Liu that
Rios-Sialer uses (see `Bridges/WanderingsNetworks`).

With stalk `ℝ`, Remark 21 gives the dimension of the space of global sections exactly: one per
connected component (`finrank_globalSections_constant`). The upper bound comes from
`finrank_globalSections_le_sum`, the lower bound from `card_components_le_finrank`.

## Main declarations

* `NetworkSheaf.edgeCount`, `NetworkSheaf.weightedGraph`, `degree_weightedGraph`,
  `support_weightedGraph`.
* `NetworkSheaf.constant`, `constant_mem_globalSections_iff`.
* `NetworkSheaf.constant_laplacian_apply`: the sheaf Laplacian is `L ⊗ I_d`.
* `NetworkSheaf.constant_normalizedLaplacian_apply`: Equation (37) is `(𝓛 - J) ⊗ I_d`.
* `NetworkSheaf.finrank_globalSections_constant`: one global section per component.
-/

namespace AbstractionNetworks

open Matrix Finset Module

namespace NetworkSheaf

variable {N E : Type*}

/-! ## The weighted graph of a network -/

section WeightedGraph

variable [Fintype E] [DecidableEq N] (F : NetworkSheaf N E)

/-- The number of oriented edges from `v` to `w` (head `v`, tail `w`), as a real number. -/
def edgeCount (v w : N) : ℝ := ∑ e, if F.head e = v ∧ F.tail e = w then 1 else 0

/-- Edge counts are never negative. -/
theorem edgeCount_nonneg (v w : N) : 0 ≤ F.edgeCount v w :=
  sum_nonneg fun e _ ↦ by split_ifs <;> norm_num

/-- No oriented edge goes from `v` to `w` exactly when the count is zero. -/
theorem edgeCount_eq_zero_iff (v w : N) :
    F.edgeCount v w = 0 ↔ ¬ ∃ e, F.head e = v ∧ F.tail e = w := by
  rw [edgeCount, sum_eq_zero_iff_of_nonneg fun e _ ↦ by split_ifs <;> norm_num]
  simp

/-- The **weighted graph of a network**: the weight between `v` and `w` is the number of oriented
edges joining them, in either direction. A loop at `v` counts twice on the diagonal. -/
def weightedGraph : WeightedGraph N where
  weight v w := F.edgeCount v w + F.edgeCount w v
  weight_comm _ _ := add_comm _ _
  weight_nonneg v w := add_nonneg (F.edgeCount_nonneg v w) (F.edgeCount_nonneg w v)

/-- **The support of the weighted graph is the paper's underlying graph** (Definition 10). -/
theorem support_weightedGraph : F.weightedGraph.support = F.graph := by
  ext v w
  rw [WeightedGraph.support_adj, graph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ?_
  change F.edgeCount v w + F.edgeCount w v ≠ 0 ↔ _
  rw [Ne, add_eq_zero_iff_of_nonneg (F.edgeCount_nonneg v w) (F.edgeCount_nonneg w v),
    F.edgeCount_eq_zero_iff, F.edgeCount_eq_zero_iff, not_and_or, not_not, not_not]

/-- **The degrees agree.** The degree of a node in the weighted graph is the paper's degree, the
number of edge ends at the node (`NetworkSheaf.degree`, Equation 37). -/
theorem degree_weightedGraph [Fintype N] (v : N) : F.weightedGraph.degree v = F.degree v := by
  simp only [WeightedGraph.degree, weightedGraph, edgeCount, NetworkSheaf.degree,
    Finset.sum_add_distrib, Finset.card_filter, Nat.cast_add, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm (s := Finset.univ (α := N)), Finset.sum_comm (s := Finset.univ (α := N))]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero]

end WeightedGraph

/-! ## The constant sheaf -/

/-- The **constant sheaf** with stalk `ℝ^d` on the network with the given heads and tails: every
node and every edge carries `ℝ^d`, and every restriction map is the identity. -/
@[reducible] def constant (head tail : E → N) (d : ℕ) : NetworkSheaf N E where
  head := head
  tail := tail
  nodeDim _ := d
  edgeDim _ := d
  headMap _ := LinearMap.id
  tailMap _ := LinearMap.id

variable {head tail : E → N} {d : ℕ}

/-- **Global sections of the constant sheaf** are the cochains that agree at the two ends of every
edge. -/
theorem constant_mem_globalSections_iff {x : (constant head tail d).Cochain0} :
    x ∈ (constant head tail d).globalSections ↔ ∀ e, x (head e) = x (tail e) :=
  (constant head tail d).mem_globalSections_iff

/-- A cochain of the constant sheaf supported at one node, read at another node. -/
theorem constant_single_apply [DecidableEq N] (i v : N) (a : Stalk d) :
    ((PiLp.single 2 i a : (constant head tail d).Cochain0) v) = if i = v then a else 0 := by
  change (Pi.single i a : N → Stalk d) v = _
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The cochain equal to `1` at every node of the constant sheaf with stalk `ℝ`. -/
noncomputable def constantOne : (constant head tail 1).Cochain0 :=
  WithLp.toLp 2 fun _ ↦ EuclideanSpace.single 0 1

/-- The cochain equal to `1` everywhere is a global section of the constant sheaf. -/
theorem constantOne_mem :
    (constantOne : (constant head tail 1).Cochain0) ∈ (constant head tail 1).globalSections :=
  constant_mem_globalSections_iff.2 fun _ ↦ rfl

/-- **One global section per component.** For the constant sheaf with stalk `ℝ`, the space of
global sections has dimension the number of connected components of the network. This is
Remark 21 with equality: every restriction map is injective, every stalk has dimension one, and
the constant section `1` is non-zero in every component. -/
theorem finrank_globalSections_constant [Finite N] [Finite E] :
    finrank ℝ (constant head tail 1).globalSections =
      Nat.card (constant head tail 1).graph.ConnectedComponent := by
  set F := constant head tail 1
  have := Fintype.ofFinite F.graph.ConnectedComponent
  have hinj : F.HasInjectiveRestrictions := fun _ ↦ ⟨Function.injective_id, Function.injective_id⟩
  have hrep : ∀ c : F.graph.ConnectedComponent, F.graph.connectedComponentMk (Quot.out c) = c :=
    fun c ↦ Quot.out_eq c
  have hupper := finrank_globalSections_le_sum hinj hrep
  have hsec : ∀ c : F.graph.ConnectedComponent, ∃ x ∈ F.globalSections, ∃ v,
      F.graph.connectedComponentMk v = c ∧ x v ≠ 0 := fun c ↦
    ⟨constantOne, constantOne_mem, Quot.out c, hrep c, by simp [constantOne]⟩
  have hlower := card_components_le_finrank hsec
  simp only [F, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hupper
  rw [Nat.card_eq_fintype_card]
  exact le_antisymm hupper hlower

variable [Fintype N] [Fintype E] [DecidableEq N]

/-- **The sheaf Laplacian of the constant sheaf is the graph Laplacian**, acting on each
coordinate: `(L x)_v = Σ_w L_{vw} x_w`, with `L = D - W` the Laplacian of the weighted graph of
the network. In matrix form the sheaf Laplacian is `L ⊗ I_d`. -/
theorem constant_laplacian_apply (x : (constant head tail d).Cochain0) (v : N) :
    (constant head tail d).laplacian x v =
      ∑ w, (constant head tail d).weightedGraph.laplacian v w • x w := by
  rw [laplacian_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, constant_single_apply,
    LinearMap.adjoint_id, LinearMap.id_apply, coboundary_apply]
  rw [WeightedGraph.sum_laplacian_smul]
  simp only [weightedGraph, edgeCount, add_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := N)), Finset.sum_comm (s := Finset.univ (α := N)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero]
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> simp [hh, ht]

/-- The paper's normalizing factor `1/√deg` is the shared `invSqrtDegree` of the weighted graph. -/
theorem invSqrtDegree_weightedGraph (F : NetworkSheaf N E) :
    F.weightedGraph.invSqrtDegree = fun v ↦ (Real.sqrt (F.degree v))⁻¹ := by
  funext v
  rw [WeightedGraph.invSqrtDegree, degree_weightedGraph]

/-- **Equation (37) for the constant sheaf.** The paper's normalized Laplacian
`L̃ = D^{-1/2} L D^{-1/2}` acts on each coordinate by the matrix `𝓛 - J`: the shared normalized
Laplacian `𝓛 = I - D^{-1/2} W D^{-1/2}` minus the indicator `J` of the isolated nodes. At an
isolated node `L̃` is `0` while `𝓛` is the identity. -/
theorem constant_normalizedLaplacian_apply (x : (constant head tail d).Cochain0) (v : N) :
    (constant head tail d).normalizedLaplacian x v =
      ∑ w, ((constant head tail d).weightedGraph.normalizedLaplacian -
        diagonal (constant head tail d).weightedGraph.isolatedIndicator) v w • x w := by
  set F := constant head tail d
  rw [← WeightedGraph.invSqrtDegree_mul_laplacian_mul_invSqrtDegree]
  simp only [mul_diagonal, diagonal_mul]
  simp only [normalizedLaplacian, LinearMap.comp_apply, nodeScale_apply,
    ← invSqrtDegree_weightedGraph]
  rw [constant_laplacian_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [nodeScale_apply, invSqrtDegree_weightedGraph, smul_smul, smul_smul, mul_assoc]

end NetworkSheaf

end AbstractionNetworks
