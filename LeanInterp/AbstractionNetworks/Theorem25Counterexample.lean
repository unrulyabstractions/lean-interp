import LeanInterp.AbstractionNetworks.Diffusion
import LeanInterp.AbstractionNetworks.Examples

/-!
# Theorem 25 places the limit means in the wrong kernel

D'Acunto, Di Lorenzo and Barbarossa, Section 6.6, Theorem 25, Equations (36), (37) and (91).

The proof of Theorem 25 takes a global section `v` and rescales it by the square roots of the
node degrees, `u = D^{1/2} v`. Such a `u` lies in the kernel of the normalized Laplacian
`L̃ = D^{-1/2} L D^{-1/2}` (Equation 37). The paper then claims that `u` is fixed by the mean
dynamics (Equation 91) and that the limit means are built from such vectors (Equation 36).

Rescaling breaks the section condition whenever two neighbours have different degrees. Two
small networks show it.

* `PathOfThree`: three agents with one variable each and identity edges. The identity edges make
  the poset of Equation (11) fail antisymmetry, so this network is outside the paper's hypotheses.
* `Chain`: agents with three, two and one variables on a chain. Its embeddings are CLCAs in which
  every variable is relevant, its dimensions are distinct and its poset is antisymmetric. So it
  meets the paper's hypotheses.

On both, `u` lies in the kernel of `L̃` but is neither a global section nor a fixed point
(`PathOfThree.u_not_fixed`, `Chain.u_not_fixed`).

## Main declarations

* `PathOfThree.network`, `PathOfThree.normalizedLaplacian_u`, `PathOfThree.u_not_fixed`.
* `Chain.network`, `Chain.sec_mem`, `Chain.normalizedLaplacian_u`, `Chain.u_not_mem`,
  `Chain.u_not_fixed`, `Chain.heatWeights_keep_pos`.
-/

namespace AbstractionNetworks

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
