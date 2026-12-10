import LeanInterp.AbstractionNetworks.CK
import LeanInterp.AbstractionNetworks.Examples

/-!
# Theorem 17, "⇒": a kernel of full dimension makes every agent reachable

D'Acunto, Di Lorenzo and Barbarossa, Section 6.4, Theorem 17, Equation (11) and Lemma 28.

Theorem 17 says: in a consistent and connected CAN whose coarsest agent `MCM_N` has `h`
variables, the Laplacian has the eigenvalue `0` with multiplicity `h` exactly when every agent is
reachable from `MCM_N` by an oriented path. Here we prove the direction "`m(µ₀) = h` ⇒ reachable"
under the paper's hypotheses on a CAN.

Those hypotheses are about where the edges come from. The agents' causal knowledge (CK) orders
them by Equation (11): `i ⩽ j` when some CLCA maps the CK of `i` onto the CK of `j`. The CLCAs
make **every low-level variable relevant**: each row of the embedding has exactly one non-zero
entry. The network's edges are the covers of this order (its transitive reduction), and the
dimensions are distinct.

The proof has three steps.

* A kernel of dimension `h` gives composite embeddings `P_w` from the top agent into every agent,
  compatible with every edge (`finrank_globalSections_eq_dim_iff`).
* Three properties pass along every edge, in both directions: `P_w` is a Stiefel matrix, each row
  of `P_w` has exactly one non-zero entry, and `P_wᵀ` maps the CK of `w` onto the CK of the top
  agent. They hold at the top agent, where `P` is the identity. So by connectivity each `P_w` is a
  CLCA from `w` to the top agent that maps CK, and Equation (11) puts `w ⩽ top`. This is the step
  the paper takes from Lemma 28 for a path of length two.
* In a finite order with distinct dimensions, `w ⩽ top` is a chain of covers, and every cover is
  an edge. So there is an oriented path from the top agent down to `w`.

The functoriality of Definition 7 is not needed for this direction.

## Main declarations

* `IsStrictlyRelevant`: every row has exactly one non-zero entry; `CLCA.ofStrict` turns such a
  Stiefel matrix into a `CLCA`.
* `CausalAbstractionNetwork.AbstractsCK`: the order of Equation (11) on agents carrying CK.
* `IsCover`: a cover of a relation, an edge of its transitive reduction.
* `CausalAbstractionNetwork.orientedReachable_of_abstractsCK`: related agents are joined by an
  oriented path of covers.
* `CausalAbstractionNetwork.theorem17_forward`: Theorem 17, "⇒".
* `Chain.theorem17_forward_sanity`: every hypothesis holds on the chain `3, 2, 1` with CK at a
  non-zero global section.
-/

namespace AbstractionNetworks

open Matrix MeasureTheory Module

/-! ## Embeddings in which every variable is relevant -/

/-- **Every low-level variable is relevant** (Section 3): each row of the embedding
`V ∈ ℝ^{ℓ×h}` has exactly one non-zero entry. The entry sits in the column of the row's cell, and
it is non-zero, so the variable counts towards its high-level variable. -/
def IsStrictlyRelevant {ℓ h : ℕ} (V : Matrix (Fin ℓ) (Fin h) ℝ) : Prop :=
  ∀ x, ∃! y, V x y ≠ 0

/-- A Stiefel matrix has a non-zero entry in every column: its columns have length one. -/
theorem IsStiefel.exists_row_ne_zero {ℓ h : ℕ} {V : Matrix (Fin ℓ) (Fin h) ℝ} (hV : IsStiefel V)
    (y : Fin h) : ∃ x, V x y ≠ 0 := by
  by_contra hcol
  push Not at hcol
  have hdiag := congrFun (congrFun hV y) y
  simp [Matrix.mul_apply, hcol] at hdiag

/-- **A Stiefel matrix in which every variable is relevant is a CLCA.** The cell of a low-level
variable is the column of its non-zero entry. Every high-level variable has a non-empty cell,
because every column of a Stiefel matrix has a non-zero entry. -/
noncomputable def CLCA.ofStrict {ℓ h : ℕ} (V : Matrix (Fin ℓ) (Fin h) ℝ)
    (hV : IsStrictlyRelevant V) (hS : IsStiefel V) : CLCA ℓ h where
  cell x := (hV x).exists.choose
  cell_surjective y := by
    obtain ⟨x, hx⟩ := hS.exists_row_ne_zero y
    exact ⟨x, (hV x).unique (hV x).exists.choose_spec hx⟩
  embedding := V
  support i _ hij := (hV i).unique (hV i).exists.choose_spec hij

/-- The identity matrix makes every variable relevant. -/
theorem isStrictlyRelevant_one {n : ℕ} : IsStrictlyRelevant (1 : Matrix (Fin n) (Fin n) ℝ) :=
  fun x ↦ ⟨x, by simp, fun y hy ↦ by_contra fun hyx ↦ hy (Matrix.one_apply_ne (Ne.symm hyx))⟩

namespace IsStrictlyRelevant

variable {ℓ m h : ℕ} {V : Matrix (Fin ℓ) (Fin m) ℝ}

/-- If row `x` of `V` has its non-zero entry in column `c`, then row `x` of `V P` is
`V x c` times row `c` of `P`. -/
theorem mul_apply (hV : IsStrictlyRelevant V) {x : Fin ℓ} {c : Fin m} (hc : V x c ≠ 0)
    (P : Matrix (Fin m) (Fin h) ℝ) (z : Fin h) : (V * P) x z = V x c * P c z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · intro y _ hyc
    have hzero : V x y = 0 := by_contra fun hne ↦ hyc ((hV x).unique hne hc)
    rw [hzero, zero_mul]
  · exact fun hc' ↦ absurd (Finset.mem_univ c) hc'

/-- With the notation of `mul_apply`, an entry of row `x` of `V P` is non-zero exactly when the
matching entry of row `c` of `P` is. -/
theorem mul_apply_ne_zero_iff (hV : IsStrictlyRelevant V) {x : Fin ℓ} {c : Fin m}
    (hc : V x c ≠ 0) (P : Matrix (Fin m) (Fin h) ℝ) (z : Fin h) :
    (V * P) x z ≠ 0 ↔ P c z ≠ 0 := by
  rw [hV.mul_apply hc]
  exact ⟨right_ne_zero_of_mul, mul_ne_zero hc⟩

/-- **Relevance composes** (Lemma 6 for relevant CLCAs): if `V` and `P` make every variable
relevant, so does `V P`. -/
theorem mul (hV : IsStrictlyRelevant V) {P : Matrix (Fin m) (Fin h) ℝ}
    (hP : IsStrictlyRelevant P) : IsStrictlyRelevant (V * P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hV x
  obtain ⟨z, hz, hunique⟩ := hP c
  have hrow := hV.mul_apply_ne_zero_iff hc P
  exact ⟨z, (hrow z).2 hz, fun w hw ↦ hunique w ((hrow w).1 hw)⟩

/-- **Relevance passes back through a relevant factor.** If `V` and `V P` make every variable
relevant and every column of `V` has a non-zero entry, then `P` makes every variable relevant:
row `y` of `P` is a non-zero multiple of the row of `V P` for any `x` in the cell of `y`. -/
theorem of_mul (hV : IsStrictlyRelevant V) (hcol : ∀ y, ∃ x, V x y ≠ 0)
    {P : Matrix (Fin m) (Fin h) ℝ} (hVP : IsStrictlyRelevant (V * P)) : IsStrictlyRelevant P := by
  intro y
  obtain ⟨x, hx⟩ := hcol y
  obtain ⟨z, hz, hunique⟩ := hVP x
  have hrow := hV.mul_apply_ne_zero_iff hx P
  exact ⟨z, (hrow z).1 hz, fun w hw ↦ hunique w ((hrow w).2 hw)⟩

end IsStrictlyRelevant

/-- Multiplying by a Stiefel matrix on the left keeps the Stiefel condition, both ways:
`(V P)ᵀ (V P) = Pᵀ P` when `Vᵀ V = I`. -/
theorem isStiefel_mul_iff {ℓ m h : ℕ} {V : Matrix (Fin ℓ) (Fin m) ℝ} (hV : IsStiefel V)
    (P : Matrix (Fin m) (Fin h) ℝ) : IsStiefel (V * P) ↔ IsStiefel P := by
  unfold IsStiefel
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]

/-- The map of a matrix product is the composite of the maps. -/
theorem toEuclideanLin_mul_eq_comp {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ⇑(Matrix.toEuclideanLin (A * B)) = Matrix.toEuclideanLin A ∘ Matrix.toEuclideanLin B := by
  funext y
  apply WithLp.ofLp_injective 2
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-! ## The order of Equation (11) and its covers -/

/-- A **cover** of a relation `R`: `R i j` with `i ≠ j` and nothing strictly in between. The
covers of the order of Equation (11) are the edges of its transitive reduction, from which the
paper builds the network. -/
def IsCover {N : Type*} (R : N → N → Prop) (i j : N) : Prop :=
  R i j ∧ i ≠ j ∧ ∀ k, R i k → R k j → k = i ∨ k = j

namespace CausalAbstractionNetwork

variable {N E : Type*} {G : CausalAbstractionNetwork N E}

/-- **Equation (11), on agents that carry CK.** The agent `j` abstracts the agent `i` when some
CLCA with the semantic embedding principle, in which every variable of `i` is relevant, maps the
CK of `i` onto the CK of `j`: `(Vᵀ)_# χ_i = χ_j`. We ask for SEP (a Stiefel `V`) because the
paper's CANs are consistent (Theorem 16). -/
def AbstractsCK (χ : G.CKCochain) (i j : N) : Prop :=
  ∃ V : Matrix (Fin (G.dim i)) (Fin (G.dim j)) ℝ,
    IsStiefel V ∧ IsStrictlyRelevant V ∧ (χ i).map (Matrix.toEuclideanLin Vᵀ) = χ j

/-- An abstraction never has more variables: `j` abstracts `i` only if `d_j ≤ d_i`. -/
theorem AbstractsCK.dim_le {χ : G.CKCochain} {i j : N} (h : G.AbstractsCK χ i j) :
    G.dim j ≤ G.dim i := by
  obtain ⟨V, hV, -, -⟩ := h
  exact hV.le

/-- With distinct dimensions, a proper abstraction has strictly fewer variables. -/
theorem AbstractsCK.dim_lt {χ : G.CKCochain} (hdim : Function.Injective G.dim) {i j : N}
    (h : G.AbstractsCK χ i j) (hij : i ≠ j) : G.dim j < G.dim i :=
  lt_of_le_of_ne h.dim_le fun heq ↦ hij (hdim heq).symm

/-- **A chain of covers.** In a network where every cover of Equation (11) is an edge and the
dimensions are distinct, the coarser agent of a related pair reaches the finer one by an oriented
path. We induct on the gap `d_i - d_j`: a pair that is not a cover splits at an agent strictly in
between, into two pairs with smaller gaps. -/
theorem orientedReachable_of_abstractsCK {χ : G.CKCochain} (hdim : Function.Injective G.dim)
    (hcover : ∀ i j, IsCover (G.AbstractsCK χ) i j → ∃ e, G.fine e = i ∧ G.coarse e = j) :
    ∀ n i j, G.dim i - G.dim j ≤ n → G.AbstractsCK χ i j → G.OrientedReachable j i := by
  intro n
  induction n with
  | zero =>
    intro i j hgap hij
    have hle := hij.dim_le
    have heq : i = j := hdim (by omega)
    rw [heq]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro i j hgap hij
    by_cases hne : i = j
    · rw [hne]
      exact Relation.ReflTransGen.refl
    by_cases hcov : IsCover (G.AbstractsCK χ) i j
    · obtain ⟨e, hfine, hcoarse⟩ := hcover i j hcov
      exact Relation.ReflTransGen.single ⟨e, hcoarse, hfine⟩
    have hbetween : ∃ k, G.AbstractsCK χ i k ∧ G.AbstractsCK χ k j ∧ k ≠ i ∧ k ≠ j := by
      by_contra hnone
      push Not at hnone
      exact hcov ⟨hij, hne, fun k hik hkj ↦ by
        by_contra hk
        push Not at hk
        exact hk.2 (hnone k hik hkj hk.1)⟩
    obtain ⟨k, hik, hkj, hki, hkj'⟩ := hbetween
    have hlt1 := hik.dim_lt hdim (Ne.symm hki)
    have hlt2 := hkj.dim_lt hdim hkj'
    exact (ih k j (by omega) hkj).trans (ih i k (by omega) hik)

/-- A property that passes along every edge, in both directions, holds at every node of a
connected network once it holds at one node. -/
theorem forall_of_edge_iff (hconn : G.toSheaf.graph.Connected) {Q : N → Prop}
    (hQ : ∀ e, Q (G.fine e) ↔ Q (G.coarse e)) {v : N} (hv : Q v) (w : N) : Q w := by
  obtain ⟨p⟩ := hconn v w
  induction p with
  | nil => exact hv
  | cons hadj _ ih =>
    apply ih
    obtain ⟨-, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ := hadj
    · exact (hQ e).1 hv
    · exact (hQ e).2 hv

/-! ## Composite embeddings that are CLCAs -/

/-- The composite embedding `P_v` from the base agent into `v` is a CLCA from `v` to the base
agent that maps CK (Equation 11): it is Stiefel, every variable of `v` is relevant, and `P_vᵀ`
maps the CK of `v` onto the CK of the base agent. -/
def IsCLCAFrame (χ : G.CKCochain) {top : N} (P : G.CompositeEmbeddings top) (v : N) : Prop :=
  IsStiefel (P.map v) ∧ IsStrictlyRelevant (P.map v) ∧
    (χ v).map (Matrix.toEuclideanLin (P.map v)ᵀ) = χ top

/-- At the base agent the composite embedding is the identity, a CLCA that maps CK. -/
theorem isCLCAFrame_self (χ : G.CKCochain) {top : N} (P : G.CompositeEmbeddings top) :
    IsCLCAFrame χ P top := by
  unfold IsCLCAFrame
  rw [P.map_self, Matrix.transpose_one]
  refine ⟨IsStiefel.one, isStrictlyRelevant_one, ?_⟩
  have hid : ⇑(Matrix.toEuclideanLin (1 : Matrix (Fin (G.dim top)) (Fin (G.dim top)) ℝ)) = id := by
    funext y
    apply WithLp.ofLp_injective 2
    simp
  rw [hid, Measure.map_id]

/-- Along an edge whose abstraction maps CK, the composite embeddings of both ends send their CK
to the same place: `(P_iᵀ)_# χ_i = (P_jᵀ)_# χ_j`, because `P_iᵀ = P_jᵀ V_ijᵀ`. -/
theorem map_compositeEmbedding_edge {χ : G.CKCochain}
    (hχ : ∀ e, G.abstractPush e (χ (G.fine e)) = χ (G.coarse e)) {top : N}
    (P : G.CompositeEmbeddings top) (e : E) :
    (χ (G.fine e)).map (Matrix.toEuclideanLin (P.map (G.fine e))ᵀ) =
      (χ (G.coarse e)).map (Matrix.toEuclideanLin (P.map (G.coarse e))ᵀ) := by
  rw [← hχ e, P.map_edge e, Matrix.transpose_mul, toEuclideanLin_mul_eq_comp, abstractPush,
    Measure.map_map (CausalAbstractionNetwork.measurable_toEuclideanLin _)
      (CausalAbstractionNetwork.measurable_toEuclideanLin _)]

/-- **The CLCA property passes along every edge, both ways.** On an edge whose embedding is a
relevant Stiefel matrix and whose abstraction maps CK, the composite embedding of the fine end is
a CLCA that maps CK exactly when the composite embedding of the coarse end is one. -/
theorem isCLCAFrame_fine_iff (hG : G.IsConsistent) (hrel : ∀ e, IsStrictlyRelevant (G.embedding e))
    {χ : G.CKCochain} (hχ : ∀ e, G.abstractPush e (χ (G.fine e)) = χ (G.coarse e)) {top : N}
    (P : G.CompositeEmbeddings top) (e : E) :
    IsCLCAFrame χ P (G.fine e) ↔ IsCLCAFrame χ P (G.coarse e) := by
  unfold IsCLCAFrame
  rw [map_compositeEmbedding_edge hχ P e, P.map_edge e, isStiefel_mul_iff (hG e)]
  constructor
  · rintro ⟨hS, hR, hCK⟩
    exact ⟨hS, (hrel e).of_mul (hG e).exists_row_ne_zero hR, hCK⟩
  · rintro ⟨hS, hR, hCK⟩
    exact ⟨hS, (hrel e).mul hR, hCK⟩

/-- **Theorem 17, "⇒" (`m(µ₀) = h` ⇒ every agent is reachable from `MCM_N`).** Take a consistent
and connected CAN whose agents carry CK, with the paper's hypotheses: every edge embedding is a
CLCA in which every variable is relevant and its abstraction maps the CK of the fine agent onto
the CK of the coarse agent (Equation 11); the dimensions are distinct; and every cover of the order
of Equation (11) is an edge (the network is the transitive reduction). If the kernel of the
Laplacian has dimension `d_top`, then every agent is reachable from `top` by an oriented path.
The paper's proof treats a path of length two with Lemma 28; here the composite embeddings carry
the argument along any path. Definition 7's functoriality is not used. -/
theorem theorem17_forward [Finite N] [Finite E] (hconn : G.toSheaf.graph.Connected)
    (hG : G.IsConsistent)
    (hrel : ∀ e, IsStrictlyRelevant (G.embedding e)) {χ : G.CKCochain}
    (hχ : ∀ e, G.abstractPush e (χ (G.fine e)) = χ (G.coarse e))
    (hdim : Function.Injective G.dim)
    (hcover : ∀ i j, IsCover (G.AbstractsCK χ) i j → ∃ e, G.fine e = i ∧ G.coarse e = j)
    {top : N} (hker : finrank ℝ G.toSheaf.globalSections = G.dim top) (i : N) :
    G.OrientedReachable top i := by
  classical
  have := Fintype.ofFinite N
  have := Fintype.ofFinite E
  obtain ⟨P⟩ := (G.finrank_globalSections_eq_dim_iff hconn hG top).1 hker
  have hframe : ∀ v, IsCLCAFrame χ P v :=
    forall_of_edge_iff hconn (isCLCAFrame_fine_iff hG hrel hχ P) (isCLCAFrame_self χ P)
  obtain ⟨hS, hR, hCK⟩ := hframe i
  exact orientedReachable_of_abstractsCK hdim hcover _ i top le_rfl ⟨P.map i, hS, hR, hCK⟩

end CausalAbstractionNetwork

/-! ## Sanity: the chain `3, 2, 1` meets every hypothesis -/

namespace Chain

open CausalAbstractionNetwork

/-- A matrix makes every variable relevant once each row has a non-zero entry in a chosen column
and zeros elsewhere. -/
theorem isStrictlyRelevant_of_cell {ℓ h : ℕ} {V : Matrix (Fin ℓ) (Fin h) ℝ} (cell : Fin ℓ → Fin h)
    (hcell : ∀ x, V x (cell x) ≠ 0) (hzero : ∀ x y, y ≠ cell x → V x y = 0) :
    IsStrictlyRelevant V :=
  fun x ↦ ⟨cell x, hcell x, fun y hy ↦ by_contra fun hne ↦ hy (hzero x y hne)⟩

/-- Every variable of `a` is relevant for `V_ab`, with cells `{1}` and `{2, 3}`. -/
theorem vab_relevant : IsStrictlyRelevant vab := by
  refine isStrictlyRelevant_of_cell ![0, 1, 1] (fun x ↦ ?_) (fun x y hy ↦ ?_)
  · fin_cases x <;> norm_num [vab]
  · fin_cases x <;> fin_cases y <;> simp_all [vab]

/-- Every variable of `b` is relevant for `V_bc`, with the single cell `{1, 2}`. -/
theorem vbc_relevant : IsStrictlyRelevant vbc := by
  refine isStrictlyRelevant_of_cell ![0, 0] (fun x ↦ ?_) (fun x y hy ↦ ?_)
  · fin_cases x <;> norm_num [vbc]
  · fin_cases x <;> fin_cases y <;> simp_all

/-- The CK of the chain: each agent holds the Dirac measure at its value of the non-zero global
section `sec`. -/
noncomputable def sectionCK : network.CKCochain
  | .a => Measure.dirac secA
  | .b => Measure.dirac secB
  | .c => Measure.dirac secC

/-- `V_abᵀ` sends `secA` to `secB`. -/
theorem vab_transpose_secA : Matrix.toEuclideanLin vabᵀ secA = secB := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;>
    norm_num [secA, secB, vab, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `V_bcᵀ` sends `secB` to `secC`. -/
theorem vbc_transpose_secB : Matrix.toEuclideanLin vbcᵀ secB = secC := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  norm_num [secB, secC, vbc, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- On both edges, abstracting the fine CK gives the coarse CK. -/
theorem sectionCK_edge (e : Edge) :
    network.abstractPush e (sectionCK (network.fine e)) = sectionCK (network.coarse e) := by
  cases e
  · exact (abstractPush_dirac (G := network) .ab secA).trans
      (congrArg Measure.dirac vab_transpose_secA)
  · exact (abstractPush_dirac (G := network) .bc secB).trans
      (congrArg Measure.dirac vbc_transpose_secB)

/-- Every edge embedding of the chain makes every variable relevant. -/
theorem relevant (e : Edge) : IsStrictlyRelevant (network.embedding e) := by
  cases e
  · exact vab_relevant
  · exact vbc_relevant

/-- An edge of the chain relates its ends in the order of Equation (11). -/
theorem abstractsCK_edge (e : Edge) :
    network.AbstractsCK sectionCK (network.fine e) (network.coarse e) :=
  ⟨network.embedding e, consistent e, relevant e, sectionCK_edge e⟩

/-- The dimensions `3, 2, 1` are distinct. -/
theorem dim_injective : Function.Injective network.dim := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- **The chain is the transitive reduction of its order.** Every cover of Equation (11) is an
edge. Abstraction cannot add variables, so the only proper pairs are `a ⩽ b`, `b ⩽ c` and
`a ⩽ c`, and `b` lies strictly between `a` and `c`. -/
theorem covers_are_edges (i j : Node) (hcov : IsCover (network.AbstractsCK sectionCK) i j) :
    ∃ e, network.fine e = i ∧ network.coarse e = j := by
  obtain ⟨hij, hne, hbetween⟩ := hcov
  have hle := hij.dim_le
  cases i <;> cases j
  · exact absurd rfl hne
  · exact ⟨.ab, rfl, rfl⟩
  · rcases hbetween .b (abstractsCK_edge .ab) (abstractsCK_edge .bc) with h | h <;> cases h
  · exact absurd hle (by decide)
  · exact absurd rfl hne
  · exact ⟨.bc, rfl, rfl⟩
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd rfl hne

/-- The composite embeddings from the coarsest agent `c`: `V_ab V_bc` at `a`, `V_bc` at `b`. -/
noncomputable def compositeFromC : network.CompositeEmbeddings .c where
  map
    | .a => vab * vbc
    | .b => vbc
    | .c => 1
  map_self := rfl
  map_edge := by
    rintro (_ | _)
    · rfl
    · exact (Matrix.mul_one vbc).symm

/-- The global sections of the chain form a line: `m(µ₀) = h = 1`. -/
theorem finrank_globalSections_eq_one : finrank ℝ network.toSheaf.globalSections = 1 :=
  (network.finrank_globalSections_eq_dim_iff connected consistent .c).2 ⟨compositeFromC⟩

/-- **Sanity for `theorem17_forward`.** On the chain, with CK at the non-zero global section,
every hypothesis holds: connected, consistent, relevant embeddings, edges that map CK, distinct
dimensions, every cover an edge, and a kernel of dimension `d_c = 1`. -/
theorem theorem17_forward_sanity :
    network.toSheaf.graph.Connected ∧ network.IsConsistent ∧
      (∀ e, IsStrictlyRelevant (network.embedding e)) ∧
      (∀ e, network.abstractPush e (sectionCK (network.fine e)) = sectionCK (network.coarse e)) ∧
      Function.Injective network.dim ∧
      (∀ i j, IsCover (network.AbstractsCK sectionCK) i j →
        ∃ e, network.fine e = i ∧ network.coarse e = j) ∧
      finrank ℝ network.toSheaf.globalSections = network.dim .c :=
  ⟨connected, consistent, relevant, sectionCK_edge, dim_injective, covers_are_edges,
    finrank_globalSections_eq_one⟩

/-- Theorem 17, "⇒", applied to the chain: every agent is reachable from the coarsest agent `c`. -/
theorem reachable_from_c (i : Node) : network.OrientedReachable .c i :=
  theorem17_forward (top := .c) connected consistent relevant sectionCK_edge dim_injective
    covers_are_edges finrank_globalSections_eq_one i

end Chain

end AbstractionNetworks
