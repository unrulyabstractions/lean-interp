import Mathlib

/-!
# Network sheaves, the coboundary and the sheaf Laplacian

D'Acunto, Di Lorenzo and Barbarossa, Section 6.3.

A **network sheaf** puts a vector space on every node and every edge of a network. Think of the
nodes as agents and of the node space, the **stalk**, as the agent's private language. An edge is a
shared meeting point with its own stalk. Each end of an edge has a **restriction map** that
translates the agent's data into the edge's language.

A **0-cochain** picks one vector at every node. It is a **global section** when the two
translations meet on every edge: no edge sees a disagreement. The **coboundary** `δ` measures the
disagreement on each edge, `(δx)_e = F_{head e}(x_head) - F_{tail e}(x_tail)`. Global sections are
exactly the kernel of `δ`.

The **sheaf Laplacian** is `L = δᵀ δ`. It is self-adjoint and positive semidefinite, its quadratic
form is the total disagreement `Σ_e ‖(δx)_e‖²`, and its kernel is again the space of global
sections. So the multiplicity of the eigenvalue `0` of `L` is the dimension of the space of global
sections. This is the linear-algebra core of Sections 6.2 to 6.5 of the paper.

We work with real stalks `ℝ^d` (`EuclideanSpace ℝ (Fin d)`), so stalks of different dimensions are
allowed, as in the paper. The network has a finite type of nodes `N` and a finite type of
oriented edges `E`; each edge has a `head` and a `tail`. Mathlib has no cellular sheaves on graphs,
so this file defines the minimal structure.

## Main declarations

* `NetworkSheaf`: stalks and restriction maps on an oriented network.
* `NetworkSheaf.coboundary`, `globalSections`, `mem_globalSections_iff`.
* `NetworkSheaf.laplacian`, `laplacian_isSymmetric`, `inner_laplacian_self`
  (the Dirichlet energy), `ker_laplacian` (`ker L = ker δ`).
* `NetworkSheaf.adjoint_coboundary_apply`, `laplacian_apply`: the explicit formula `L = B Bᵀ`
  (Equation 16) in operator form.
* `NetworkSheaf.finrank_globalSections_eq_card_zero_eigenvalues`: the dimension of the space of
  global sections is the multiplicity of the eigenvalue `0` of `L`.
* `NetworkSheaf.graph`: the underlying simple graph, for connectivity.
* `NetworkSheaf.eq_zero_of_connected`, `finrank_globalSections_le`: on a connected network with
  injective restriction maps, a global section is determined by its value at any one node.
* `NetworkSheaf.finrank_globalSections_eq_iff_frame`: the corrected form of Theorem 17.
-/

namespace AbstractionNetworks

open Module InnerProductSpace

/-- The stalk `ℝ^d` with its Euclidean inner product. -/
abbrev Stalk (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A **network sheaf** with real stalks (Definition 12 of the paper, linear case, following
Hansen and Ghrist). The network has nodes `N` and oriented edges `E`. Each node `v` carries a
stalk `ℝ^{nodeDim v}`, each edge `e` a stalk `ℝ^{edgeDim e}`, and each end of an edge a linear
**restriction map** from the node stalk to the edge stalk. -/
structure NetworkSheaf (N : Type*) (E : Type*) where
  /-- The node at the head of each oriented edge. -/
  head : E → N
  /-- The node at the tail of each oriented edge. -/
  tail : E → N
  /-- The dimension of the stalk at each node. -/
  nodeDim : N → ℕ
  /-- The dimension of the stalk on each edge. -/
  edgeDim : E → ℕ
  /-- The restriction map `F_{head e ⊴ e}` from the head's stalk to the edge stalk. -/
  headMap : ∀ e, Stalk (nodeDim (head e)) →ₗ[ℝ] Stalk (edgeDim e)
  /-- The restriction map `F_{tail e ⊴ e}` from the tail's stalk to the edge stalk. -/
  tailMap : ∀ e, Stalk (nodeDim (tail e)) →ₗ[ℝ] Stalk (edgeDim e)

namespace NetworkSheaf

variable {N E : Type*} (F : NetworkSheaf N E)

/-- The space of **0-cochains** `C⁰`: one vector in the stalk of every node, with the inner
product `⟪x, y⟫ = Σ_v ⟪x_v, y_v⟫`. -/
abbrev Cochain0 := PiLp 2 fun v : N ↦ Stalk (F.nodeDim v)

/-- The space of **1-cochains** `C¹`: one vector in the stalk of every edge. -/
abbrev Cochain1 := PiLp 2 fun e : E ↦ Stalk (F.edgeDim e)

/-- The disagreement of a 0-cochain on one edge: `F_{head}(x_head) - F_{tail}(x_tail)`. -/
def edgeDisagreement (x : F.Cochain0) (e : E) : Stalk (F.edgeDim e) :=
  F.headMap e (x (F.head e)) - F.tailMap e (x (F.tail e))

/-- The **coboundary** `δ : C⁰ → C¹` (Equation 19 at the level of vectors; the paper writes it
through the rows of `Bᵀ`). It records the disagreement on every edge. -/
def coboundary : F.Cochain0 →ₗ[ℝ] F.Cochain1 where
  toFun x := WithLp.toLp 2 fun e ↦ F.edgeDisagreement x e
  map_add' x y := by
    refine PiLp.ext fun e ↦ ?_
    simp only [edgeDisagreement, PiLp.add_apply, map_add]
    abel
  map_smul' c x := by
    refine PiLp.ext fun e ↦ ?_
    simp only [edgeDisagreement, PiLp.smul_apply, map_smul, RingHom.id_apply,
      smul_sub]

/-- The coboundary at an edge is the edge disagreement. -/
@[simp] theorem coboundary_apply (x : F.Cochain0) (e : E) :
    F.coboundary x e = F.headMap e (x (F.head e)) - F.tailMap e (x (F.tail e)) := rfl

/-- The **global sections** `Γ(G; F)`: the 0-cochains on which every edge sees no disagreement.
This is the kernel of the coboundary. -/
def globalSections : Submodule ℝ F.Cochain0 := LinearMap.ker F.coboundary

/-- A 0-cochain is a global section exactly when, on every edge, the two restriction maps agree
(Equation 27 at the level of vectors, Equation 63). -/
theorem mem_globalSections_iff {x : F.Cochain0} :
    x ∈ F.globalSections ↔ ∀ e, F.headMap e (x (F.head e)) = F.tailMap e (x (F.tail e)) := by
  simp only [globalSections, LinearMap.mem_ker]
  constructor
  · intro h e
    have := congrArg (fun y : F.Cochain1 ↦ y e) h
    simpa [sub_eq_zero] using this
  · intro h
    ext e i
    simp [h e]

section Laplacian

variable [Fintype N] [Fintype E]

/-- The **sheaf Laplacian** `L = δᵀ δ` on 0-cochains (Equations 16 and 21 at the level of
vectors). Here `δᵀ` is the adjoint of the coboundary for the Euclidean inner products. -/
noncomputable def laplacian : F.Cochain0 →ₗ[ℝ] F.Cochain0 :=
  LinearMap.adjoint F.coboundary ∘ₗ F.coboundary

/-- The Laplacian is self-adjoint (symmetric). -/
theorem laplacian_isSymmetric : F.laplacian.IsSymmetric := by
  intro x y
  simp only [laplacian, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

/-- **The Dirichlet energy.** The quadratic form of the Laplacian is the total squared
disagreement over all edges: `⟪x, L x⟫ = ‖δ x‖²`. -/
theorem inner_laplacian_self (x : F.Cochain0) :
    ⟪x, F.laplacian x⟫_ℝ = ‖F.coboundary x‖ ^ 2 := by
  rw [laplacian, LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- The Dirichlet energy as a sum over edges:
`⟪x, L x⟫ = Σ_e ‖F_head(x_head) - F_tail(x_tail)‖²`. -/
theorem inner_laplacian_self_eq_sum (x : F.Cochain0) :
    ⟪x, F.laplacian x⟫_ℝ =
      ∑ e, ‖F.headMap e (x (F.head e)) - F.tailMap e (x (F.tail e))‖ ^ 2 := by
  rw [inner_laplacian_self, PiLp.norm_sq_eq_of_L2]
  rfl

/-- The Laplacian is positive semidefinite: its quadratic form is never negative. -/
theorem inner_laplacian_self_nonneg (x : F.Cochain0) : 0 ≤ ⟪x, F.laplacian x⟫_ℝ := by
  rw [inner_laplacian_self]
  positivity

/-- **`ker L = ker δ`.** A 0-cochain is in the kernel of the Laplacian exactly when it is a global
section. This is the identity `ker L = ker Bᵀ` used in the proof of Theorem 17. -/
theorem ker_laplacian : LinearMap.ker F.laplacian = F.globalSections := by
  ext x
  simp only [LinearMap.mem_ker, globalSections]
  constructor
  · intro h
    have h2 := F.inner_laplacian_self x
    rw [h, inner_zero_right] at h2
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2.symm)
  · intro h
    simp [laplacian, h]

/-- Every eigenvalue of the Laplacian is nonnegative. -/
theorem eigenvalues_nonneg {n : ℕ} (hn : finrank ℝ F.Cochain0 = n) (i : Fin n) :
    0 ≤ F.laplacian_isSymmetric.eigenvalues hn i := by
  have hb := F.laplacian_isSymmetric.apply_eigenvectorBasis hn i
  set b := F.laplacian_isSymmetric.eigenvectorBasis hn i
  have hnorm : ‖b‖ = 1 := (F.laplacian_isSymmetric.eigenvectorBasis hn).orthonormal.1 i
  have h := F.inner_laplacian_self_nonneg b
  rw [hb, inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at h
  simpa using h

/-- **Global sections and the spectrum.** The dimension of the space of global sections equals the
multiplicity of the eigenvalue `0` of the Laplacian: the number of indices `i` with `λ_i = 0` in
the (sorted) list of eigenvalues. -/
theorem finrank_globalSections_eq_card_zero_eigenvalues {n : ℕ}
    (hn : finrank ℝ F.Cochain0 = n) :
    finrank ℝ F.globalSections =
      Finset.card {i | F.laplacian_isSymmetric.eigenvalues hn i = 0} := by
  have h := F.laplacian_isSymmetric.card_filter_eigenvalues_eq hn 0
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  rw [h, Module.End.eigenspace_zero, ker_laplacian]

/-- Non-trivial global sections exist exactly when `0` is an eigenvalue of the Laplacian. -/
theorem exists_ne_zero_globalSection_iff {n : ℕ} (hn : finrank ℝ F.Cochain0 = n) :
    (∃ x ∈ F.globalSections, x ≠ 0) ↔ ∃ i, F.laplacian_isSymmetric.eigenvalues hn i = 0 := by
  rw [← Submodule.ne_bot_iff, Ne, ← Submodule.finrank_eq_zero,
    F.finrank_globalSections_eq_card_zero_eigenvalues hn, ← Ne, Finset.card_ne_zero]
  simp [Finset.Nonempty]

/-! ## The explicit formula `L = B Bᵀ` (Equation 16) -/

section Explicit

variable [DecidableEq N]

omit [Fintype E] in
/-- The inner product with a cochain supported at one node reads that node. -/
theorem inner_single_right (x : F.Cochain0) (v : N) (a : Stalk (F.nodeDim v)) :
    ⟪x, PiLp.single 2 v a⟫_ℝ = ⟪x v, a⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Pi.single_eq_of_ne hw]
  · simp

/-- The adjoint of the coboundary, `δᵀ = B` (Equation 20 at the level of vectors): every edge
sends `F_headᵀ y_e` to its head and `-F_tailᵀ y_e` to its tail. -/
theorem adjoint_coboundary_apply (y : F.Cochain1) :
    LinearMap.adjoint F.coboundary y =
      ∑ e, (PiLp.single 2 (F.head e) (LinearMap.adjoint (F.headMap e) (y e)) -
        PiLp.single 2 (F.tail e) (LinearMap.adjoint (F.tailMap e) (y e))) := by
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [inner_sub_right, F.inner_single_right, F.inner_single_right,
    LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, coboundary_apply, inner_sub_left]

/-- **Equation (16), `L = B Bᵀ`, in operator form.** Each edge `e` adds
`F_headᵀ (δx)_e` at its head and subtracts `F_tailᵀ (δx)_e` at its tail. Expanding gives the
paper's `D - A`: the diagonal blocks `F_headᵀ F_head` and `F_tailᵀ F_tail` (the degree matrix,
Equation 14) and the off-diagonal blocks `-F_headᵀ F_tail` and `-F_tailᵀ F_head` (the adjacency
matrix, Equation 13). -/
theorem laplacian_apply (x : F.Cochain0) :
    F.laplacian x =
      ∑ e, (PiLp.single 2 (F.head e) (LinearMap.adjoint (F.headMap e) (F.coboundary x e)) -
        PiLp.single 2 (F.tail e) (LinearMap.adjoint (F.tailMap e) (F.coboundary x e))) := by
  rw [laplacian, LinearMap.comp_apply, adjoint_coboundary_apply]

end Explicit

end Laplacian

/-! ## Connectivity, the dimension bound and frames -/

/-- The **underlying graph** of the network: two distinct nodes are adjacent when some edge joins
them, in either orientation (Definition 10: the combinatorial graph `G` is undirected). -/
def graph : SimpleGraph N :=
  SimpleGraph.fromRel fun u w ↦ ∃ e, F.head e = u ∧ F.tail e = w

/-- The two distinct ends of an edge are adjacent in the underlying graph. -/
theorem graph_adj_of_edge (e : E) (h : F.head e ≠ F.tail e) : F.graph.Adj (F.head e) (F.tail e) :=
  by simpa [graph, SimpleGraph.fromRel_adj, h] using Or.inl ⟨e, rfl, rfl⟩

/-- Every restriction map is injective. In a causal abstraction network the restriction maps are
the identity and Stiefel embeddings, which are injective. -/
def HasInjectiveRestrictions : Prop :=
  ∀ e, Function.Injective (F.headMap e) ∧ Function.Injective (F.tailMap e)

variable {F}

/-- A global section that vanishes at one end of an edge vanishes at the other end, when the
restriction maps are injective. -/
theorem eq_zero_of_adj (hinj : F.HasInjectiveRestrictions) {x : F.Cochain0}
    (hx : x ∈ F.globalSections) {u w : N} (h : F.graph.Adj u w) (hu : x u = 0) : x w = 0 := by
  obtain ⟨-, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ := h
  · have he := F.mem_globalSections_iff.1 hx e
    rw [hu, map_zero] at he
    exact (hinj e).2 (by rw [← he, map_zero])
  · have he := F.mem_globalSections_iff.1 hx e
    rw [hu, map_zero] at he
    exact (hinj e).1 (by rw [he, map_zero])

/-- Vanishing spreads along paths of the underlying graph. -/
theorem eq_zero_of_reachable (hinj : F.HasInjectiveRestrictions) {x : F.Cochain0}
    (hx : x ∈ F.globalSections) {u w : N} (h : F.graph.Reachable u w) (hu : x u = 0) :
    x w = 0 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (F.eq_zero_of_adj hinj hx hadj hu)

/-- On a connected network with injective restriction maps, a global section that vanishes at one
node vanishes everywhere. -/
theorem eq_zero_of_connected (hconn : F.graph.Connected) (hinj : F.HasInjectiveRestrictions)
    {x : F.Cochain0} (hx : x ∈ F.globalSections) {v : N} (hv : x v = 0) : x = 0 :=
  PiLp.ext fun w ↦ by simpa using eq_zero_of_reachable hinj hx (hconn v w) hv

variable (F) in
/-- Reading a global section at the node `v`. -/
def evalAt (v : N) : F.globalSections →ₗ[ℝ] Stalk (F.nodeDim v) where
  toFun x := (x : F.Cochain0) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On a connected network with injective restriction maps, a global section is determined by its
value at any single node. -/
theorem evalAt_injective (hconn : F.graph.Connected) (hinj : F.HasInjectiveRestrictions)
    (v : N) : Function.Injective (F.evalAt v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (eq_zero_of_connected hconn hinj x.property hx)

/-- **The dimension bound.** On a connected network with injective restriction maps, the space of
global sections has dimension at most the dimension of every node stalk. In a causal abstraction
network this is the bound `dim ker L ≤ h` of Theorem 20, where `h` is the smallest stalk
dimension. -/
theorem finrank_globalSections_le (hconn : F.graph.Connected)
    (hinj : F.HasInjectiveRestrictions) (v : N) :
    finrank ℝ F.globalSections ≤ F.nodeDim v := by
  simpa using LinearMap.finrank_le_finrank_of_injective (evalAt_injective hconn hinj v)

variable (F) in
/-- A **frame based at the node `v`**: a linear map `P_w` from the stalk at `v` to the stalk at
every node `w`, equal to the identity at `v` and compatible with every edge. A frame says that
every node sees the data of `v` through one consistent family of maps. In a causal abstraction
network based at the coarsest node, `P_w` is a consistent choice of composite embeddings from the
coarsest model into model `w`. -/
structure Frame (v : N) where
  /-- The map from the stalk at `v` to the stalk at `w`. -/
  map : ∀ w, Stalk (F.nodeDim v) →ₗ[ℝ] Stalk (F.nodeDim w)
  /-- At the base node the map is the identity. -/
  map_self : ∀ y, map v y = y
  /-- The maps are compatible with every edge. -/
  compatible : ∀ e y, F.headMap e (map (F.head e) y) = F.tailMap e (map (F.tail e) y)

/-- The global section that a frame builds from a vector at its base node. -/
def Frame.section {v : N} (P : F.Frame v) : Stalk (F.nodeDim v) →ₗ[ℝ] F.globalSections where
  toFun y := ⟨WithLp.toLp 2 fun w ↦ P.map w y, F.mem_globalSections_iff.2 fun e ↦ P.compatible e y⟩
  map_add' y z := by
    apply Subtype.ext
    refine PiLp.ext fun w ↦ ?_
    simp
  map_smul' c y := by
    apply Subtype.ext
    refine PiLp.ext fun w ↦ ?_
    simp

/-- **Theorem 17, corrected.** On a connected network with injective restriction maps, the space
of global sections has the largest possible dimension `dim F(v)` exactly when there is a frame
based at `v`. The paper states the condition as "every node is reachable from the coarsest node by
an oriented path"; that condition is neither necessary nor sufficient
(`CausalAbstractionNetwork` examples), because two paths may compose to different embeddings. -/
theorem finrank_globalSections_eq_iff_frame [Finite N] (hconn : F.graph.Connected)
    (hinj : F.HasInjectiveRestrictions) (v : N) :
    finrank ℝ F.globalSections = F.nodeDim v ↔ Nonempty (F.Frame v) := by
  have := Fintype.ofFinite N
  constructor
  · intro hdim
    have hinjv := evalAt_injective hconn hinj v
    have hbij : Function.Bijective (F.evalAt v) := by
      refine ⟨hinjv, ?_⟩
      rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hdim)]
    let e := LinearEquiv.ofBijective (F.evalAt v) hbij
    refine ⟨⟨fun w ↦ F.evalAt w ∘ₗ e.symm.toLinearMap, fun y ↦ ?_, fun d y ↦ ?_⟩⟩
    · change F.evalAt v (e.symm y) = y
      exact e.apply_symm_apply y
    · exact F.mem_globalSections_iff.1 (e.symm y).property d
  · rintro ⟨P⟩
    refine le_antisymm (finrank_globalSections_le hconn hinj v) ?_
    have hP : Function.Injective P.section := by
      intro y z hyz
      have := congrArg (fun x : F.globalSections ↦ (x : F.Cochain0) v) hyz
      simpa [Frame.section, P.map_self] using this
    simpa using LinearMap.finrank_le_finrank_of_injective hP

end NetworkSheaf

end AbstractionNetworks
