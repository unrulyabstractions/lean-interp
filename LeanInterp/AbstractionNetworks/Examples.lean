import LeanInterp.AbstractionNetworks.CAN

/-!
# Small causal abstraction networks with explicit matrices

These examples show what global sections are, on networks small enough to compute by hand.

* `TwoNodes`: one fine agent with two variables and one coarse agent with one variable. Every
  coarse state embeds, so the global sections form a line (`finrank_globalSections_eq_one`).
* `Example5`: the network of the paper's Example 5 with exact Stiefel matrices of the same sparsity
  pattern. The paper's printed columns are not unit vectors, and ours point in different
  directions. The global sections form a line, as the paper says (`finrank_globalSections`).
* `Chain`: agents with three, two and one variables on a chain `a ⩽ b ⩽ c`. It meets every
  hypothesis the paper puts on a CAN, and its global sections form a line (`Chain.sec_mem`,
  `Chain.finrank_globalSections_eq_one`). It is the network behind the findings on Theorems 17,
  19 and 25.

The networks behind the gaps and errors in Theorems 16, 17 and 20 are in `Counterexamples.lean`.
This file also provides two small tools for them: `stiefel_tac` checks orthonormal columns entry
by entry, and `coord` reads one coordinate of a vector equation.
-/

namespace AbstractionNetworks.Examples

open Matrix Module CausalAbstractionNetwork

/-- Two orthonormal-column checks reduce to arithmetic on the entries. -/
macro "stiefel_tac" : tactic =>
  `(tactic| (unfold IsStiefel LeanInterp.IsStiefel; ext i j; fin_cases i <;> fin_cases j <;>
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
theorem finrank_globalSections_eq_one : Module.finrank ℝ network.toSheaf.globalSections = 1 :=
  (network.finrank_globalSections_eq_dim_iff connected consistent .coarse).2 ⟨frame⟩

end TwoNodes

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
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, zero_mul,
    Fin.succ_zero_eq_one, cons_val_one, Finset.univ_eq_empty, cons_val_succ, Finset.sum_empty,
    add_zero, zero_add, one_mul, Finset.sum_const_zero, Fin.succ_one_eq_two, cons_val,
    and_true] at f g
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

end AbstractionNetworks.Examples

/-! ## A chain of three agents with dimensions `3, 2, 1` -/

namespace AbstractionNetworks.Chain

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

/-- The chain has exactly the two edges `ab` and `bc`. -/
theorem univ_edge : (Finset.univ : Finset Edge) = {.ab, .bc} := by decide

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

/-- The composite embeddings from the coarsest agent `c`: `V_ab V_bc` at `a`, `V_bc` at `b`. -/
noncomputable def frame : network.CompositeEmbeddings .c where
  map
    | .a => vab * vbc
    | .b => vbc
    | .c => 1
  map_self := rfl
  map_edge
    | .ab => rfl
    | .bc => (Matrix.mul_one vbc).symm

/-- The global sections of the chain form a line: `dim ker L = h = 1`. -/
theorem finrank_globalSections_eq_one : Module.finrank ℝ network.toSheaf.globalSections = 1 :=
  (network.finrank_globalSections_eq_dim_iff connected consistent .c).2 ⟨frame⟩

end AbstractionNetworks.Chain
