import LeanInterp.AbstractionNetworks.CAN

/-!
# Small causal abstraction networks with explicit matrices

These examples show what global sections are, on networks small enough to compute by hand. They
also show where the proofs of Theorems 16, 17 and 20 need more than their stated hypotheses.

* `TwoNodes`: one fine agent with two variables and one coarse agent with one variable. Every
  coarse state embeds, so the global sections form a line (`finrank_globalSections_eq_one`).
* `Example5`: the network of the paper's Example 5 with exact Stiefel matrices of the same sparsity
  pattern. The paper's printed columns are not unit vectors, and ours point in different
  directions. The global sections form a line, as the paper says (`finrank_globalSections`).
* `Diamond`: four agents, every one reachable from the coarsest by an oriented path, every edge
  Stiefel. The two paths from top to bottom compose to different embeddings
  (`composites_not_inverse`), and the only global section is zero
  (`finrank_globalSections_eq_zero`). The paper's Definition 7 excludes this network: the
  abstraction functor on a poset must give both paths the same composite. So the diamond shows
  that the loop step of Theorem 16's proof and the direction "reachable ⇒ `m(µ₀) = h`" of
  Theorem 17 rest on that functoriality, not on Lemma 6 and the Stiefel condition alone.
* `Wedge`: one fine agent with three variables and two incomparable coarse agents with two and one
  variables. Every oriented path has length one, so the functoriality of Definition 7 holds; every
  embedding is a CLCA in which every fine variable is relevant; and the dimensions are distinct. It
  is consistent and connected, yet its only vector global section is zero
  (`finrank_globalSections_eq_zero`).
* `Unreachable`: three agents, one not reachable from the coarsest, yet the global sections have
  the largest possible dimension (`finrank_globalSections_eq_one`). So for networks given by their
  edges, the direction "`m(µ₀) = h` ⇒ reachable" of Theorem 17 needs more. The network lies
  outside the paper's hypotheses: its embeddings have zero rows, and the poset of Eq. (11) would
  contain the relation `side ⩽ coarsest`.
-/

namespace AbstractionNetworks.Examples

open Matrix Module CausalAbstractionNetwork

/-- Two orthonormal-column checks reduce to arithmetic on the entries. -/
macro "stiefel_tac" : tactic =>
  `(tactic| (unfold IsStiefel; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num))

/-- Read one coordinate of a vector equation in a Euclidean space. -/
theorem coord {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (h : x = y) (i : Fin n) : x i = y i := by
  rw [h]

/-! ## Two nodes -/

namespace TwoNodes

/-- The agents: a fine agent and a coarse agent. -/
inductive Node
  /-- The fine agent, with two variables. -/
  | fine
  /-- The coarse agent, with one variable. -/
  | coarse
  deriving DecidableEq, Fintype

/-- The number of variables: two for the fine agent, one for the coarse agent. -/
def dim : Node → ℕ
  | .fine => 2
  | .coarse => 1

/-- One edge, from the fine agent to the coarse agent, with embedding `V = (3/5, 4/5)ᵀ`. Both
entries are non-zero, so both fine variables are relevant, as a CLCA requires (Section 3): the
single coarse variable abstracts the block of both fine variables. -/
noncomputable def network : CausalAbstractionNetwork Node Unit where
  dim := dim
  fine _ := .fine
  coarse _ := .coarse
  embedding _ := !![3/5; 4/5]

/-- The embedding is Stiefel, so the network is consistent. -/
theorem consistent : network.IsConsistent := fun _ ↦ by
  change IsStiefel (!![3/5; 4/5] : Matrix (Fin 2) (Fin 1) ℝ)
  stiefel_tac

/-- The network is connected. -/
theorem connected : network.toSheaf.graph.Connected := by
  have hadj := network.toSheaf.graph_adj_of_edge () (by simp [network])
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v ↦ ?_, ⟨.fine⟩⟩
  have h : ∀ w, network.toSheaf.graph.Reachable .coarse w := by
    rintro (_ | _)
    · exact hadj.reachable.symm
    · rfl
  exact (h u).symm.trans (h v)

/-- The composite embeddings from the coarse agent: the identity at the coarse agent and `V` at
the fine agent. -/
noncomputable def frame : network.CompositeEmbeddings .coarse where
  map
    | .fine => !![3/5; 4/5]
    | .coarse => 1
  map_self := rfl
  map_edge := by
    rintro ⟨⟩
    exact (Matrix.mul_one (!![3/5; 4/5] : Matrix (Fin 2) (Fin 1) ℝ)).symm

/-- **A network with non-trivial global sections.** The global sections form a line: every coarse
value `t` gives the section "fine agent holds `(3t/5, 4t/5)`, coarse agent holds `t`". -/
theorem finrank_globalSections_eq_one : finrank ℝ network.toSheaf.globalSections = 1 :=
  (network.finrank_globalSections_eq_dim_iff connected consistent .coarse).2 ⟨frame⟩

end TwoNodes

/-! ## The diamond -/

namespace Diamond

/-- Four agents: `top` is the coarsest, `bottom` the finest. -/
inductive Node
  /-- The coarsest agent, with one variable. -/
  | top
  /-- The left middle agent. -/
  | left
  /-- The right middle agent. -/
  | right
  /-- The finest agent. -/
  | bottom
  deriving DecidableEq, Fintype

/-- Four edges: `left ⩽ top`, `right ⩽ top`, `bottom ⩽ left`, `bottom ⩽ right`. -/
inductive Edge
  /-- The edge `left ⩽ top`. -/
  | leftTop
  /-- The edge `right ⩽ top`. -/
  | rightTop
  /-- The edge `bottom ⩽ left`. -/
  | bottomLeft
  /-- The edge `bottom ⩽ right`. -/
  | bottomRight
  deriving DecidableEq, Fintype

/-- The numbers of variables, all different as the paper assumes: `1, 2, 3, 4`. -/
def dim : Node → ℕ
  | .top => 1
  | .left => 2
  | .right => 3
  | .bottom => 4

/-- The finer end of each edge. -/
def fine : Edge → Node
  | .leftTop => .left
  | .rightTop => .right
  | .bottomLeft => .bottom
  | .bottomRight => .bottom

/-- The coarser end of each edge. -/
def coarse : Edge → Node
  | .leftTop => .top
  | .rightTop => .top
  | .bottomLeft => .left
  | .bottomRight => .right

/-- The embedding `top → left`: the first unit vector `e₁ ∈ ℝ²`. -/
def vLeftTop : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
/-- The embedding `top → right`: the first unit vector `e₁ ∈ ℝ³`. -/
def vRightTop : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
/-- The embedding `left → bottom`: `ℝ²` onto the first two coordinates of `ℝ⁴`. -/
def vBottomLeft : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0; 0, 0]
/-- The embedding `right → bottom`: `ℝ³` onto the last three coordinates of `ℝ⁴`. -/
def vBottomRight : Matrix (Fin 4) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The diamond network. -/
def network : CausalAbstractionNetwork Node Edge where
  dim := dim
  fine := fine
  coarse := coarse
  embedding
    | .leftTop => vLeftTop
    | .rightTop => vRightTop
    | .bottomLeft => vBottomLeft
    | .bottomRight => vBottomRight

/-- Every embedding of the diamond is Stiefel: the diamond is consistent edge by edge
(Theorem 16's right-hand side holds). -/
theorem consistent : network.IsConsistent := by
  rintro (_ | _ | _ | _)
  · change IsStiefel vLeftTop; unfold vLeftTop; stiefel_tac
  · change IsStiefel vRightTop; unfold vRightTop; stiefel_tac
  · change IsStiefel vBottomLeft; unfold vBottomLeft; stiefel_tac
  · change IsStiefel vBottomRight; unfold vBottomRight; stiefel_tac

/-- Every agent is reachable from the coarsest agent `top` by an oriented path. -/
theorem reachable_from_top (w : Node) : network.OrientedReachable .top w := by
  have hl : network.OrientedReachable .top .left :=
    Relation.ReflTransGen.single ⟨.leftTop, rfl, rfl⟩
  have hr : network.OrientedReachable .top .right :=
    Relation.ReflTransGen.single ⟨.rightTop, rfl, rfl⟩
  cases w
  · exact Relation.ReflTransGen.refl
  · exact hl
  · exact hr
  · exact hl.tail ⟨.bottomLeft, rfl, rfl⟩

/-- The composite embedding of `top` into `bottom` through `left` is `e₁`. -/
theorem composite_left : vBottomLeft * vLeftTop = !![1; 0; 0; 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vBottomLeft, vLeftTop, Matrix.mul_apply,
    Fin.sum_univ_succ]

/-- The composite embedding of `top` into `bottom` through `right` is `e₂`. -/
theorem composite_right : vBottomRight * vRightTop = !![0; 1; 0; 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vBottomRight, vRightTop, Matrix.mul_apply,
    Fin.sum_univ_succ]

/-- **Lemma 6 and SEP do not give the loop step of Theorem 16's proof.** The proof says that for two
composite embeddings `V'`, `V''` along different paths, `V'ᵀ = V''ᵀ` "by Lem. 6" and so
`V'ᵀ V'' = I` (Equation 61). In the diamond every edge is Stiefel and both composites are Stiefel,
but going down one path and back up the other gives `e₁ᵀ e₂ = 0`, not the identity. The diamond
violates Definition 7, whose functor must give both paths the same composite; that functoriality,
not Lemma 6, is what the step needs. -/
theorem composites_not_inverse :
    (vBottomLeft * vLeftTop)ᵀ * (vBottomRight * vRightTop) ≠ 1 := by
  rw [composite_left, composite_right]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at this

/-- **Reachability alone does not give `m(µ₀) = h`.** The diamond is consistent, every agent is
reachable from `top` (`reachable_from_top`), and `top` has one variable, yet the only global
section is zero: the bottom agent would have to hold both `(t, 0, 0, 0)` and `(0, t, 0, 0)`. The
diamond violates Definition 7 (its two paths compose differently). Under Definition 7 the embedding
functor supplies compatible composite embeddings from the coarsest node into every node below it,
and `finrank_globalSections_eq_dim_iff` then gives `m(µ₀) = h`. That last step is our prose
argument; the functor itself is not formalized. -/
theorem finrank_globalSections_eq_zero : finrank ℝ network.toSheaf.globalSections = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro x hx
  have h := network.mem_globalSections_iff.1 hx
  -- Name the four stalk values with their concrete types.
  obtain ⟨t, ht⟩ : ∃ t : EuclideanSpace ℝ (Fin 1), t = x .top := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : EuclideanSpace ℝ (Fin 2), l = x .left := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 3), r = x .right := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin 4), b = x .bottom := ⟨_, rfl⟩
  have e1 : l = toEuclideanLin vLeftTop t := by rw [ht, hl]; exact h .leftTop
  have e2 : r = toEuclideanLin vRightTop t := by rw [ht, hr]; exact h .rightTop
  have e3 : b = toEuclideanLin vBottomLeft l := by rw [hl, hb]; exact h .bottomLeft
  have e4 : b = toEuclideanLin vBottomRight r := by rw [hr, hb]; exact h .bottomRight
  have c := fun i ↦ coord e1 i
  have d := fun i ↦ coord e2 i
  have f := fun i ↦ coord e3 i
  have g := fun i ↦ coord e4 i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, vLeftTop, vRightTop, vBottomLeft,
    vBottomRight, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.forall_fin_succ,
    IsEmpty.forall_iff] at c d f g
  simp at c d f g
  have t0 : t = 0 := by ext i; fin_cases i; simp; linarith
  have l0 : l = 0 := by ext i; fin_cases i <;> simp <;> linarith
  have r0 : r = 0 := by ext i; fin_cases i <;> simp <;> linarith
  have b0 : b = 0 := by ext i; fin_cases i <;> simp <;> linarith
  refine PiLp.ext ?_
  rintro (_ | _ | _ | _)
  · rw [← ht, t0]; rfl
  · rw [← hl, l0]; rfl
  · rw [← hr, r0]; rfl
  · rw [← hb, b0]; rfl

end Diamond

/-! ## A node not reachable from the coarsest one -/

namespace Unreachable

/-- Three agents: the finest with three variables, a side agent with two, the coarsest with one. -/
inductive Node
  /-- The finest agent, with three variables. -/
  | finest
  /-- The side agent, with two variables. -/
  | side
  /-- The coarsest agent, with one variable. -/
  | coarsest
  deriving DecidableEq, Fintype

/-- Two edges, both from the finest agent: to the side agent and to the coarsest agent. -/
inductive Edge
  /-- The edge from the finest agent to the side agent. -/
  | toSide
  /-- The edge from the finest agent to the coarsest agent. -/
  | toCoarsest
  deriving DecidableEq, Fintype

/-- The numbers of variables `3, 2, 1`. -/
def dim : Node → ℕ
  | .finest => 3
  | .side => 2
  | .coarsest => 1

/-- The coarser end of each edge. -/
def coarse : Edge → Node
  | .toSide => .side
  | .toCoarsest => .coarsest

/-- The embedding of the side agent: `ℝ²` onto the first two coordinates of `ℝ³`. -/
def vSide : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
/-- The embedding of the coarsest agent: the first unit vector of `ℝ³`. -/
def vCoarsest : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]

/-- The network: the coarsest and the side agent are both abstractions of the finest agent, and
there is no edge between them. -/
def network : CausalAbstractionNetwork Node Edge where
  dim := dim
  fine _ := .finest
  coarse := coarse
  embedding
    | .toSide => vSide
    | .toCoarsest => vCoarsest

/-- Both embeddings are Stiefel. -/
theorem consistent : network.IsConsistent := by
  rintro (_ | _)
  · change IsStiefel vSide; unfold vSide; stiefel_tac
  · change IsStiefel vCoarsest; unfold vCoarsest; stiefel_tac

/-- The network is connected through the finest agent. -/
theorem connected : network.toSheaf.graph.Connected := by
  have h1 := network.toSheaf.graph_adj_of_edge .toSide (by simp [network, coarse])
  have h2 := network.toSheaf.graph_adj_of_edge .toCoarsest (by simp [network, coarse])
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v ↦ ?_, ⟨.finest⟩⟩
  have h : ∀ w, network.toSheaf.graph.Reachable .finest w := by
    rintro (_ | _ | _)
    · rfl
    · exact h1.reachable
    · exact h2.reachable
  exact (h u).symm.trans (h v)

/-- The side agent is **not** reachable from the coarsest agent along the orientation: every
oriented step ends at the finest agent. -/
theorem not_reachable : ¬ network.OrientedReachable .coarsest .side := by
  intro h
  have key : ∀ w, network.OrientedReachable .coarsest w → w ≠ .side := by
    intro w hw
    induction hw with
    | refl => simp
    | tail _ hstep _ =>
      obtain ⟨e, -, rfl⟩ := hstep
      simp [network]
  exact key _ h rfl

/-- The coarsest embedding factors through the side embedding: `vSide e₁ = e₁`. -/
theorem vSide_mul : vSide * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = !![1; 0; 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vSide, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Composite embeddings from the coarsest agent: the first unit vector in every stalk. They are
compatible with both edges because the coarsest embedding factors through the side embedding. -/
def composite : network.CompositeEmbeddings .coarsest where
  map
    | .finest => !![1; 0; 0]
    | .side => !![1; 0]
    | .coarsest => 1
  map_self := rfl
  map_edge := by
    rintro (_ | _)
    · exact vSide_mul.symm
    · exact (Matrix.mul_one (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ)).symm

/-- **For a network given by its edges, "`m(µ₀) = h` ⇒ reachable" fails.** The global sections
have the largest possible dimension, the dimension `1` of the coarsest agent, although the side
agent is not reachable from it (`not_reachable`). This does not refute Theorem 17 for the paper's
CANs. The coarsest embedding factors through the side embedding (`vSide_mul`), so the CK of the
coarsest agent is an abstraction of the side agent's CK. If that map counts as a CLCA, Eq. (11)
puts `side ⩽ coarsest` in the poset and the side agent is reachable; this is the step of the
paper's proof through Lemma 28. If CLCAs must make every variable relevant, `vSide` and
`vCoarsest` have zero rows and the network is not a CAN at all. -/
theorem finrank_globalSections_eq_one : finrank ℝ network.toSheaf.globalSections = 1 :=
  (network.finrank_globalSections_eq_dim_iff connected consistent .coarsest).2 ⟨composite⟩

end Unreachable

/-! ## Example 5 of the paper, with exact numbers -/

namespace Example5

/-- The three agents `M₁, M₂, M₃` of Example 5. -/
inductive Node
  /-- The agent `M₁`, with three variables. -/
  | m1
  /-- The agent `M₂`, with two variables. -/
  | m2
  /-- The agent `M₃`, with two variables. -/
  | m3
  deriving DecidableEq, Fintype

/-- The two abstraction relations `1 ⩽ 2` and `1 ⩽ 3`. -/
inductive Edge
  /-- The relation `1 ⩽ 2`. -/
  | e12
  /-- The relation `1 ⩽ 3`. -/
  | e13
  deriving DecidableEq, Fintype

/-- The dimensions `d₁ = 3`, `d₂ = 2`, `d₃ = 2`. -/
def dim : Node → ℕ
  | .m1 => 3
  | .m2 => 2
  | .m3 => 2

/-- The coarser end of each edge. -/
def coarse : Edge → Node
  | .e12 => .m2
  | .e13 => .m3

/-- The embedding `V₁₂`. The paper prints `V₁₂ᵀ = [[0, 1, 0], [0.83, 0, 0.56]]`, whose second row
has squared norm `1.0025`, so it is not exactly Stiefel. We keep the sparsity pattern and use the
unit vector `(3/5, 0, 4/5)` as second column. This is a different direction, not a rounding. -/
noncomputable def v12 : Matrix (Fin 3) (Fin 2) ℝ := !![0, 3/5; 1, 0; 0, 4/5]

/-- The embedding `V₁₃`. The paper prints `V₁₃ᵀ = [[1, 0, 0], [0, 0.29, 0.96]]` (squared norm
`1.0057`). We keep the sparsity pattern and use the unit vector `(0, 3/5, 4/5)`. -/
noncomputable def v13 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 3/5; 0, 4/5]

/-- The network of Example 5. -/
noncomputable def network : CausalAbstractionNetwork Node Edge where
  dim := dim
  fine _ := .m1
  coarse := coarse
  embedding
    | .e12 => v12
    | .e13 => v13

/-- Both embeddings are Stiefel: the network is consistent. -/
theorem consistent : network.IsConsistent := by
  rintro (_ | _)
  · change IsStiefel v12; unfold v12; stiefel_tac
  · change IsStiefel v13; unfold v13; stiefel_tac

/-- A non-zero global section: `M₂` and `M₃` both hold `(3/5, 1)`, and `M₁` holds
`(3/5, 3/5, 4/5)`, which is both `V₁₂ (3/5, 1)` and `V₁₃ (3/5, 1)`. -/
noncomputable def section0 : network.toSheaf.Cochain0 :=
  WithLp.toLp 2 fun w ↦ match w with
    | .m1 => (WithLp.toLp 2 ![3/5, 3/5, 4/5] : EuclideanSpace ℝ (Fin 3))
    | .m2 => (WithLp.toLp 2 ![3/5, 1] : EuclideanSpace ℝ (Fin 2))
    | .m3 => (WithLp.toLp 2 ![3/5, 1] : EuclideanSpace ℝ (Fin 2))

/-- `V₁₂ (3/5, 1) = (3/5, 3/5, 4/5)`. -/
theorem v12_apply : toEuclideanLin v12 (WithLp.toLp 2 ![3/5, 1]) =
    (WithLp.toLp 2 ![3/5, 3/5, 4/5] : EuclideanSpace ℝ (Fin 3)) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [v12]

/-- `V₁₃ (3/5, 1) = (3/5, 3/5, 4/5)`. -/
theorem v13_apply : toEuclideanLin v13 (WithLp.toLp 2 ![3/5, 1]) =
    (WithLp.toLp 2 ![3/5, 3/5, 4/5] : EuclideanSpace ℝ (Fin 3)) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [v13]

/-- `section0` is a global section. -/
theorem section0_mem : section0 ∈ network.toSheaf.globalSections := by
  rw [network.mem_globalSections_iff]
  rintro (_ | _)
  · exact v12_apply.symm
  · exact v13_apply.symm

/-- The second coordinate of the value that `M₃` holds. -/
noncomputable def readM3 (x : network.toSheaf.Cochain0) : ℝ :=
  (show EuclideanSpace ℝ (Fin 2) from x .m3) 1

/-- Every global section is a multiple of `section0`: the value `M₃` holds in its second
coordinate fixes everything else. -/
theorem eq_smul_section0 {x : network.toSheaf.Cochain0} (hx : x ∈ network.toSheaf.globalSections) :
    x = readM3 x • section0 := by
  have h := network.mem_globalSections_iff.1 hx
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin 3), a = x .m1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin 2), b = x .m2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin 2), c = x .m3 := ⟨_, rfl⟩
  have e1 : a = toEuclideanLin v12 b := by rw [ha, hb]; exact h .e12
  have e2 : a = toEuclideanLin v13 c := by rw [ha, hc]; exact h .e13
  have f := fun i ↦ coord e1 i
  have g := fun i ↦ coord e2 i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, v12, v13, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.forall_fin_succ, IsEmpty.forall_iff] at f g
  simp at f g
  obtain ⟨f0, f1, f2⟩ := f
  obtain ⟨g0, g1, g2⟩ := g
  have hc1 : readM3 x = c 1 := by rw [hc]; rfl
  rw [hc1]
  refine PiLp.ext ?_
  rintro (_ | _ | _)
  · rw [← ha]
    change a = c 1 • (WithLp.toLp 2 ![3/5, 3/5, 4/5] : EuclideanSpace ℝ (Fin 3))
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp <;> linarith
  · rw [← hb]
    change b = c 1 • (WithLp.toLp 2 ![3/5, 1] : EuclideanSpace ℝ (Fin 2))
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp <;> linarith
  · rw [← hc]
    change c = c 1 • (WithLp.toLp 2 ![3/5, 1] : EuclideanSpace ℝ (Fin 2))
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp; linarith

/-- **Example 5: the global sections form a line**, `dim ker L = 1`, as the paper states
("the multiplicity of the null eigenvalue of L is m(µ₀) = 1"). It is smaller than the smallest
stalk dimension `2`, because `M₂` and `M₃` are not joined by an edge. -/
theorem finrank_globalSections : finrank ℝ network.toSheaf.globalSections = 1 := by
  have hne : section0 ≠ 0 := by
    intro h0
    have := congrArg (fun x : network.toSheaf.Cochain0 ↦
      (show EuclideanSpace ℝ (Fin 2) from x .m2) 1) h0
    simp only [section0] at this
    change (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) 1 at this
    simp at this
  have hle : network.toSheaf.globalSections ≤ Submodule.span ℝ {section0} := by
    intro x hx
    rw [eq_smul_section0 hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hge : Submodule.span ℝ {section0} ≤ network.toSheaf.globalSections := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact section0_mem
  rw [le_antisymm hle hge, finrank_span_singleton hne]

end Example5

/-! ## A wedge: two incomparable coarse agents -/

namespace Wedge

/-- One fine agent with three variables, a coarse agent with two and a coarser agent with one. -/
inductive Node
  /-- The fine agent, with three variables. -/
  | fine
  /-- The coarse agent, with two variables. -/
  | left
  /-- The coarsest agent, with one variable. -/
  | right
  deriving DecidableEq, Fintype

/-- Two edges from the fine agent, one to each coarse agent. -/
inductive Edge
  /-- The edge from `fine` to `left`. -/
  | toLeft
  /-- The edge from `fine` to `right`. -/
  | toRight
  deriving DecidableEq, Fintype

/-- The dimensions `3, 2, 1`. They are distinct, as the paper assumes "w.l.o.g." (Section 6.2). -/
def dim : Node → ℕ
  | .fine => 3
  | .left => 2
  | .right => 1

/-- The coarser end of each edge. -/
def coarse : Edge → Node
  | .toLeft => .left
  | .toRight => .right

/-- The embedding of the left agent, with columns `e₁` and `(0, 3/5, 4/5)`. It is the CLCA with
cells `{1}` and `{2, 3}`: every row has exactly one non-zero entry, so every fine variable is
relevant (Section 3). -/
noncomputable def vLeft : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 3/5; 0, 4/5]
/-- The embedding of the right agent, the unit vector `(2/3, 2/3, 1/3)`. It is the CLCA with the
single cell `{1, 2, 3}`, and every entry is non-zero. -/
noncomputable def vRight : Matrix (Fin 3) (Fin 1) ℝ := !![2/3; 2/3; 1/3]

/-- The wedge. Its abstraction poset is `fine ⩽ left`, `fine ⩽ right`, with `left` and `right`
incomparable (`not_factor`). Every oriented path has length one, so the functoriality of
Definition 7 asks nothing beyond the two edges. -/
noncomputable def network : CausalAbstractionNetwork Node Edge where
  dim := dim
  fine _ := .fine
  coarse := coarse
  embedding
    | .toLeft => vLeft
    | .toRight => vRight

/-- Both embeddings are Stiefel. -/
theorem consistent : network.IsConsistent := by
  rintro (_ | _)
  · change IsStiefel vLeft; unfold vLeft; stiefel_tac
  · change IsStiefel vRight; unfold vRight; stiefel_tac

/-- The wedge is connected through the fine agent. -/
theorem connected : network.toSheaf.graph.Connected := by
  have h1 := network.toSheaf.graph_adj_of_edge .toLeft (by simp [network, coarse])
  have h2 := network.toSheaf.graph_adj_of_edge .toRight (by simp [network, coarse])
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v ↦ ?_, ⟨.fine⟩⟩
  have h : ∀ w, network.toSheaf.graph.Reachable .fine w := by
    rintro (_ | _ | _)
    · rfl
    · exact h1.reachable
    · exact h2.reachable
  exact (h u).symm.trans (h v)

/-- **`vRight` does not factor through `vLeft`.** No `2 × 1` matrix `W` gives `vLeft W = vRight`.
So the right agent is not a CLCA of the left agent whenever the fine agent's mixture means span
`ℝ³`: the two coarse agents are incomparable in the poset of Eq. (11). That last step is a prose
argument; the networks here do not carry the agents' causal knowledge. -/
theorem not_factor : ¬ ∃ W : Matrix (Fin 2) (Fin 1) ℝ, vLeft * W = vRight := by
  rintro ⟨W, hW⟩
  have h1 := congrFun (congrFun hW 1) 0
  have h2 := congrFun (congrFun hW 2) 0
  simp [vLeft, vRight, Matrix.mul_apply, Fin.sum_univ_succ] at h1 h2
  linarith

/-- **The wedge has only the zero vector global section.** The fine agent would have to hold both
`vLeft l` and `t (2/3, 2/3, 1/3)`. The second vector is not in the span of `vLeft`, so `t = 0`
and then `l = 0`. -/
theorem finrank_globalSections_eq_zero : finrank ℝ network.toSheaf.globalSections = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro x hx
  have h := network.mem_globalSections_iff.1 hx
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin 3), a = x .fine := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : EuclideanSpace ℝ (Fin 2), l = x .left := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 1), r = x .right := ⟨_, rfl⟩
  have e1 : a = toEuclideanLin vLeft l := by rw [ha, hl]; exact h .toLeft
  have e2 : a = toEuclideanLin vRight r := by rw [ha, hr]; exact h .toRight
  have f := fun i ↦ coord e1 i
  have g := fun i ↦ coord e2 i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, vLeft, vRight, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.forall_fin_succ, IsEmpty.forall_iff] at f g
  simp at f g
  obtain ⟨f0, f1, f2⟩ := f
  obtain ⟨g0, g1, g2⟩ := g
  have a0 : a = 0 := by ext i; fin_cases i <;> simp <;> linarith
  have l0 : l = 0 := by ext i; fin_cases i <;> simp <;> linarith
  have r0 : r = 0 := by ext i; fin_cases i; simp; linarith
  refine PiLp.ext ?_
  rintro (_ | _ | _)
  · rw [← ha, a0]; rfl
  · rw [← hl, l0]; rfl
  · rw [← hr, r0]; rfl

end Wedge

end AbstractionNetworks.Examples
