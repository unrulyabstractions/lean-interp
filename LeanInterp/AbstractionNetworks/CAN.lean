import LeanInterp.AbstractionNetworks.NetworkSheaf
import LeanInterp.AbstractionNetworks.CLCA

/-!
# The causal abstraction network and its network sheaf

D'Acunto, Di Lorenzo and Barbarossa, Sections 6.1 to 6.5.

A **causal abstraction network** (CAN) is a network of agents. Each agent `i` holds a causal model
with `d_i` variables. An edge joins a finer model `i` to a coarser model `j` when `j` is a
constructive linear causal abstraction of `i`. The edge carries the embedding `V_ij ∈ ℝ^{d_i×d_j}`;
its transpose is the abstraction. The paper orients each edge in the embedding direction `j → i`
(Definition 10).

The CAN is a network sheaf (Equation 18): the stalk of node `i` is `ℝ^{d_i}`; the stalk of an edge
is the stalk of its finer end; the restriction map from the finer end is the identity, and from
the coarser end it is the embedding `V_ij`. A global section is a choice of vector `x_i` at every
node with `x_i = V_ij x_j` on every edge (Equations 27 and 63): every finer agent sees exactly the
embedding of what the coarser agent sees.

The CAN is **consistent** (Section 6.4) when abstracting an embedded state gives it back on every
edge, `V_ijᵀ V_ij = I`. Theorem 16 identifies consistency with the Stiefel condition. The paper's
proof also claims that loops through longer paths commute. That claim needs the functoriality of
Definition 7 on the poset, not just Lemma 6 and the Stiefel condition (`Examples.Diamond`).

## Main declarations

* `CausalAbstractionNetwork`: Definitions 9 and 10 in matrix form.
* `CausalAbstractionNetwork.toSheaf`: the network sheaf of Equation (18).
* `CausalAbstractionNetwork.mem_globalSections_iff`: Equation (27) at the level of vectors.
* `CausalAbstractionNetwork.IsConsistent`, `isConsistent_iff`: Theorem 16, edge by edge.
* `CausalAbstractionNetwork.laplacian_apply_of_consistent`: Equation (25), `L = D - A` with
  `D = deg · I`, in operator form.
* `CausalAbstractionNetwork.finrank_globalSections_le`: the bound `dim ker L ≤ h` of Theorem 20.
* `CausalAbstractionNetwork.exists_ne_zero_globalSection_iff`: non-trivial global sections exist
  exactly when `0` is an eigenvalue of `L` (Theorem 20 at the level of vectors).
* `CausalAbstractionNetwork.CompositeEmbeddings`, `finrank_globalSections_eq_dim_iff`:
  Theorem 17, corrected.
-/

namespace AbstractionNetworks

open Matrix Module

/-- A **causal abstraction network** (Definitions 9 and 10), in matrix form. Each node is an
agent with `dim i` causal variables. Each edge joins a finer node to a coarser node and carries the
embedding `V_ij` from the coarser stalk into the finer stalk; the abstraction is `V_ijᵀ`. The
paper builds the edges from the transitive reduction of the abstraction poset; we take the edges
as given. -/
structure CausalAbstractionNetwork (N : Type*) (E : Type*) where
  /-- The number of causal variables of each agent. -/
  dim : N → ℕ
  /-- The finer (low-level) end of each edge, the node `i` with `i ⩽ j`. -/
  fine : E → N
  /-- The coarser (high-level) end of each edge, the node `j` with `i ⩽ j`. -/
  coarse : E → N
  /-- The embedding `V_ij ∈ ℝ^{d_i×d_j}` on each edge. Its transpose is the abstraction. -/
  embedding : ∀ e, Matrix (Fin (dim (fine e))) (Fin (dim (coarse e))) ℝ

namespace CausalAbstractionNetwork

variable {N E : Type*} (G : CausalAbstractionNetwork N E)

/-- **Equation (18).** The network sheaf of a CAN. The edge stalk is the stalk of the finer node,
the restriction map from the finer node is the identity, and the restriction map from the coarser
node is the embedding `V_ij`. In the paper's orientation the head of an edge is its finer end. -/
@[reducible] noncomputable def toSheaf : NetworkSheaf N E where
  head := G.fine
  tail := G.coarse
  nodeDim := G.dim
  edgeDim e := G.dim (G.fine e)
  headMap _ := LinearMap.id
  tailMap e := Matrix.toEuclideanLin (G.embedding e)

/-- **Equation (27), at the level of vectors.** A 0-cochain is a global section of the CAN sheaf
exactly when every finer agent holds the embedding of what the coarser agent holds:
`x_i = V_ij x_j` on every edge. -/
theorem mem_globalSections_iff {x : G.toSheaf.Cochain0} :
    x ∈ G.toSheaf.globalSections ↔
      ∀ e, x (G.fine e) = Matrix.toEuclideanLin (G.embedding e) (x (G.coarse e)) :=
  G.toSheaf.mem_globalSections_iff

/-- The CAN is **consistent** (Section 6.4) when, on every edge, embedding a coarse state and
abstracting it back gives the state again: `V_ijᵀ V_ij = I`. Equivalently every embedding lies on
the Stiefel manifold. -/
def IsConsistent : Prop := ∀ e, IsStiefel (G.embedding e)

/-- **Theorem 16, edge by edge.** The loop "embed, then abstract" commutes on every edge exactly
when every embedding `V_ij` is a Stiefel matrix, that is, the right inverse of a CLCA that obeys
the semantic embedding principle. Since `IsConsistent` is defined as the Stiefel condition, this is
a restatement; the partition part of a CLCA is not modelled at the network level. The paper's proof
also claims, citing Lemma 6 and SEP, that two different oriented paths between the same nodes give
mutually inverse composites. Lemma 6 and SEP do not give this
(`Examples.Diamond.composites_not_inverse`); the functoriality of Definition 7 does. -/
theorem isConsistent_iff :
    (∀ e (y : Fin (G.dim (G.coarse e)) → ℝ),
      (G.embedding e)ᵀ *ᵥ ((G.embedding e) *ᵥ y) = y) ↔ G.IsConsistent := by
  constructor
  · intro h e
    rw [IsStiefel, LeanInterp.IsStiefel, Matrix.ext_iff_mulVec]
    intro y
    rw [← Matrix.mulVec_mulVec, h e, Matrix.one_mulVec]
  · intro h e y
    exact (h e).transpose_mulVec_mulVec y

/-- **Oriented reachability** (Theorem 17): `w` is reachable from `v` along the orientation of
Definition 10, the embedding direction from coarser to finer models. -/
def OrientedReachable (v w : N) : Prop :=
  Relation.ReflTransGen (fun a b ↦ ∃ e, G.coarse e = a ∧ G.fine e = b) v w

/-- In a consistent CAN every restriction map is injective: the identity, and a Stiefel
embedding. -/
theorem hasInjectiveRestrictions (hG : G.IsConsistent) :
    G.toSheaf.HasInjectiveRestrictions := by
  intro e
  refine ⟨Function.injective_id, fun x y hxy ↦ ?_⟩
  have hxy' : (G.embedding e) *ᵥ (WithLp.ofLp x) = (G.embedding e) *ᵥ (WithLp.ofLp y) := by
    simpa [toSheaf, Matrix.ofLp_toLpLin] using congrArg WithLp.ofLp hxy
  exact WithLp.ofLp_injective 2 ((hG e).mulVec_injective hxy')

/-- The adjoint of an embedding, as a map of Euclidean spaces, is the abstraction `Vᵀ`. -/
theorem adjoint_toEuclideanLin {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.adjoint (Matrix.toEuclideanLin V) = Matrix.toEuclideanLin Vᵀ := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]

section Laplacian

variable [Fintype N] [Fintype E] [DecidableEq N]

/-- **Equation (25), `L = D - A` for a consistent CAN, in operator form.** Each edge `e : i ∼ j`
adds `x_i - V_ij x_j` at its finer end `i` and `x_j - V_ijᵀ x_i` at its coarser end `j`. Summing
over the edges at a node gives `deg(i) x_i` (the degree matrix `D = deg · I`, because
`V_ijᵀ V_ij = I`) minus the neighbours' contributions through `V_ij` and `V_ijᵀ` (the adjacency
matrix of Equation 13). -/
theorem laplacian_apply_of_consistent (hG : G.IsConsistent) (x : G.toSheaf.Cochain0) :
    G.toSheaf.laplacian x =
      ∑ e, (PiLp.single 2 (G.fine e)
          (x (G.fine e) - Matrix.toEuclideanLin (G.embedding e) (x (G.coarse e))) +
        PiLp.single 2 (G.coarse e)
          (x (G.coarse e) - Matrix.toEuclideanLin (G.embedding e)ᵀ (x (G.fine e)))) := by
  rw [NetworkSheaf.laplacian_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hstief : ∀ y, Matrix.toEuclideanLin (G.embedding e)ᵀ
      (Matrix.toEuclideanLin (G.embedding e) y) = y := by
    intro y
    apply WithLp.ofLp_injective 2
    simp [Matrix.ofLp_toLpLin, (hG e).transpose_mulVec_mulVec]
  simp only [toSheaf, LinearMap.adjoint_id, LinearMap.id_apply, adjoint_toEuclideanLin,
    NetworkSheaf.coboundary_apply, sub_eq_add_neg]
  congr 1
  refine PiLp.ext fun v ↦ ?_
  by_cases hv : v = G.coarse e
  · subst hv
    simp only [map_add, map_neg, PiLp.neg_apply, PiLp.single_eq_same, neg_add_rev, neg_neg,
      add_left_inj]
    exact hstief _
  · simp [hv]

end Laplacian

/-! ## Global sections and the spectrum of the Laplacian -/

/-- **The bound of Theorem 20, `dim ker L ≤ h`.** In a connected consistent CAN, the space of
global sections, which is the kernel of the Laplacian, has dimension at most the number of
variables of every agent, in particular of the coarsest one. -/
theorem finrank_globalSections_le (hconn : G.toSheaf.graph.Connected) (hG : G.IsConsistent)
    (v : N) : finrank ℝ G.toSheaf.globalSections ≤ G.dim v :=
  NetworkSheaf.finrank_globalSections_le hconn (G.hasInjectiveRestrictions hG) v

/-- **Theorem 20 at the level of vectors.** A CAN has a non-zero global section exactly when `0`
is an eigenvalue of its Laplacian, that is, when `dim ker L > 0`. With the bound
`finrank_globalSections_le` this is the paper's `0 < dim ker L ≤ h`. The paper states Theorem 20
for global sections of probability distributions; there the zero section always exists and the
statement fails (`Examples.Wedge.dirac_zero_isFixed`, `not_theorem20Forward`). -/
theorem exists_ne_zero_globalSection_iff [Fintype N] [Fintype E] {n : ℕ}
    (hn : finrank ℝ G.toSheaf.Cochain0 = n) :
    (∃ x ∈ G.toSheaf.globalSections, x ≠ 0) ↔
      ∃ i, G.toSheaf.laplacian_isSymmetric.eigenvalues hn i = 0 :=
  G.toSheaf.exists_ne_zero_globalSection_iff hn

/-- A family of **composite embeddings from the node `v`**: a matrix `P_w ∈ ℝ^{d_w×d_v}` for every
node, the identity at `v`, with `P_i = V_ij P_j` on every edge. This is what the paper's
Theorem 17 needs from "every node is reachable from `v` by an oriented path": when the abstraction
functor of Definition 7 is a functor on the poset, the composites along different paths agree and
`P_w = A(w ⩽ v)ᵀ` is such a family. -/
structure CompositeEmbeddings (v : N) where
  /-- The composite embedding of the stalk of `v` into the stalk of `w`. -/
  map : ∀ w, Matrix (Fin (G.dim w)) (Fin (G.dim v)) ℝ
  /-- At `v` the composite embedding is the identity. -/
  map_self : map v = 1
  /-- On every edge, embedding into the coarser end and then into the finer end is embedding into
  the finer end. -/
  map_edge : ∀ e, map (G.fine e) = G.embedding e * map (G.coarse e)

/-- Composite embeddings give a frame of the CAN sheaf. -/
noncomputable def CompositeEmbeddings.toFrame {v : N} (P : G.CompositeEmbeddings v) :
    G.toSheaf.Frame v where
  map w := Matrix.toEuclideanLin (P.map w)
  map_self y := by
    apply WithLp.ofLp_injective 2
    simp [P.map_self]
  compatible e y := by
    apply WithLp.ofLp_injective 2
    simp [toSheaf, Matrix.ofLp_toLpLin, P.map_edge, Matrix.mulVec_mulVec]

/-- A frame of the CAN sheaf gives composite embeddings. -/
noncomputable def CompositeEmbeddings.ofFrame {v : N} (P : G.toSheaf.Frame v) :
    G.CompositeEmbeddings v where
  map w := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (G.dim v)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (G.dim w)) ℝ).toBasis (P.map w)
  map_self := by
    have : P.map v = LinearMap.id := LinearMap.ext P.map_self
    rw [this, LinearMap.toMatrix_id]
  map_edge e := by
    have h : P.map (G.fine e) = Matrix.toEuclideanLin (G.embedding e) ∘ₗ P.map (G.coarse e) :=
      LinearMap.ext fun y ↦ by simpa [toSheaf] using P.compatible e y
    rw [h, LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin (G.dim (G.coarse e))) ℝ).toBasis]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct]

/-- **Theorem 17, corrected.** In a connected consistent CAN, the kernel of the Laplacian has the
largest possible dimension `d_v` exactly when there are composite embeddings from `v` into every
node, compatible with every edge. For the coarsest node `v` this is the paper's `m(µ₀) = h`. The
paper's condition, "every node is reachable from the coarsest node by an oriented path", gives such
composite embeddings when the embedding functor of Definition 8 is a functor on the poset: then the
composites along all paths agree and are compatible with every edge. For a network given only by
its edges, reachability is not sufficient (`Examples.Diamond.finrank_globalSections_eq_zero`, a
network that violates Definition 7). Nor is it necessary for such a network
(`Examples.Unreachable.finrank_globalSections_eq_one`); that network lies outside the paper's
hypotheses. Under those hypotheses the direction "`m(µ₀) = h` ⇒ reachable" holds
(`theorem17_forward` in `Theorem17.lean`). -/
theorem finrank_globalSections_eq_dim_iff [Finite N] (hconn : G.toSheaf.graph.Connected)
    (hG : G.IsConsistent) (v : N) :
    finrank ℝ G.toSheaf.globalSections = G.dim v ↔ Nonempty (G.CompositeEmbeddings v) := by
  rw [show G.dim v = G.toSheaf.nodeDim v from rfl,
    NetworkSheaf.finrank_globalSections_eq_iff_frame hconn (G.hasInjectiveRestrictions hG)]
  exact ⟨fun ⟨P⟩ ↦ ⟨CompositeEmbeddings.ofFrame G P⟩, fun ⟨P⟩ ↦ ⟨P.toFrame⟩⟩

end CausalAbstractionNetwork

end AbstractionNetworks
