import LeanInterp.AbstractionNetworks.Examples

/-!
# Networks with several connected components (Remark 21)

D'Acunto, Di Lorenzo and Barbarossa, Section 6.5, Remark 21.

Remark 21 applies Theorem 20 to each connected component of the network. If the network has `k`
components and component `c` has a coarsest agent of dimension `h_c`, the paper says that "the
existence of a global section implies that `k ≤ dim ker L ≤ Σ_c h_c`".

At the level of vectors both bounds hold, under precise hypotheses.

* **Upper bound.** Pick one node `rep c` in each component. A global section is determined by
  its values at the chosen nodes, when the restriction maps are injective: inside a component,
  a section that vanishes at one node vanishes everywhere. So `dim ker L ≤ Σ_c d_{rep c}`
  (`finrank_globalSections_le_sum`). Choosing the coarsest node of each component gives the
  paper's `Σ_c h_c`.
* **Lower bound.** If every component carries a global section that is non-zero somewhere in it,
  cutting each of them down to its own component gives `k` sections with disjoint supports. They
  are linearly independent, so `k ≤ dim ker L` (`card_components_le_finrank`).

At the level of causal knowledge the lower bound fails, for the reason Theorem 20 fails: the Dirac
cochain at the origin is a global section of every network (`isGlobalSection_dirac_zero`), also
when `dim ker L = 0` (`not_theorem20Forward`). So "a global section exists" must mean a non-zero
vector global section in every component, as in the hypothesis of `card_components_le_finrank`.

## Main declarations

* `NetworkSheaf.evalAtReps`, `NetworkSheaf.evalAtReps_injective`.
* `NetworkSheaf.finrank_globalSections_le_sum`: `dim ker L ≤ Σ_c d_{rep c}`.
* `NetworkSheaf.restrictToComponent`, `NetworkSheaf.restrictToComponent_mem`.
* `NetworkSheaf.card_components_le_finrank`: `k ≤ dim ker L`.
* `CausalAbstractionNetwork.remark21`: both bounds for a consistent CAN.
* `TwoComponents`: a CAN with two components where the hypotheses hold.
-/

namespace AbstractionNetworks

open Module

namespace NetworkSheaf

variable {N E : Type*} {F : NetworkSheaf N E}

/-- The two ends of an edge lie in the same connected component of the underlying graph. -/
theorem connectedComponentMk_head_eq (e : E) :
    F.graph.connectedComponentMk (F.head e) = F.graph.connectedComponentMk (F.tail e) := by
  by_cases h : F.head e = F.tail e
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.eq.2 (F.graph_adj_of_edge e h).reachable

variable (F) in
/-- Reading a global section at one chosen node `rep c` of every connected component `c`. -/
def evalAtReps (rep : F.graph.ConnectedComponent → N) :
    F.globalSections →ₗ[ℝ] ∀ c, Stalk (F.nodeDim (rep c)) where
  toFun x c := (x : F.Cochain0) (rep c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **A global section is determined by its values at one node per component**, when the
restriction maps are injective and each chosen node lies in its component. -/
theorem evalAtReps_injective [Finite N] [Finite E] (hinj : F.HasInjectiveRestrictions)
    {rep : F.graph.ConnectedComponent → N}
    (hrep : ∀ c, F.graph.connectedComponentMk (rep c) = c) :
    Function.Injective (F.evalAtReps rep) := by
  have := Fintype.ofFinite N
  have := Fintype.ofFinite E
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine Subtype.ext (PiLp.ext fun w ↦ ?_)
  let c := F.graph.connectedComponentMk w
  have hreach : F.graph.Reachable (rep c) w := SimpleGraph.ConnectedComponent.exact (hrep c)
  have hzero : (x : F.Cochain0) (rep c) = 0 := congrFun hx c
  simpa using eq_zero_of_reachable hinj x.property hreach hzero

/-- **Remark 21, the upper bound.** With injective restriction maps and one chosen node in each
connected component, the space of global sections has dimension at most the sum of the stalk
dimensions at the chosen nodes. -/
theorem finrank_globalSections_le_sum [Finite N] [Finite E] [Fintype F.graph.ConnectedComponent]
    (hinj : F.HasInjectiveRestrictions) {rep : F.graph.ConnectedComponent → N}
    (hrep : ∀ c, F.graph.connectedComponentMk (rep c) = c) :
    finrank ℝ F.globalSections ≤ ∑ c, F.nodeDim (rep c) := by
  have h := LinearMap.finrank_le_finrank_of_injective (evalAtReps_injective hinj hrep)
  simpa [Module.finrank_pi_fintype] using h

variable (F) in
/-- Cutting a 0-cochain down to one connected component: keep the values on the component and put
zero elsewhere. -/
noncomputable def restrictToComponent (c : F.graph.ConnectedComponent) (x : F.Cochain0) :
    F.Cochain0 :=
  WithLp.toLp 2 fun v ↦ by
    classical
    exact if F.graph.connectedComponentMk v = c then x v else 0

/-- The cut-down cochain agrees with the original on its component. -/
theorem restrictToComponent_of_mem {c : F.graph.ConnectedComponent} (x : F.Cochain0) {v : N}
    (hv : F.graph.connectedComponentMk v = c) : F.restrictToComponent c x v = x v := by
  simp [restrictToComponent, hv]

/-- The cut-down cochain vanishes off its component. -/
theorem restrictToComponent_of_not_mem {c : F.graph.ConnectedComponent} (x : F.Cochain0) {v : N}
    (hv : F.graph.connectedComponentMk v ≠ c) : F.restrictToComponent c x v = 0 := by
  simp [restrictToComponent, hv]

/-- **Cutting a global section down to a component gives a global section.** Both ends of an edge
lie in the same component, so each edge sees either the original values or zero at both ends. -/
theorem restrictToComponent_mem [Finite N] [Finite E] (c : F.graph.ConnectedComponent)
    {x : F.Cochain0} (hx : x ∈ F.globalSections) :
    F.restrictToComponent c x ∈ F.globalSections := by
  have := Fintype.ofFinite N
  have := Fintype.ofFinite E
  rw [mem_globalSections_iff] at hx ⊢
  intro e
  by_cases hc : F.graph.connectedComponentMk (F.tail e) = c
  · have hh : F.graph.connectedComponentMk (F.head e) = c :=
      (connectedComponentMk_head_eq e).trans hc
    rw [restrictToComponent_of_mem x hh, restrictToComponent_of_mem x hc]
    exact hx e
  · have hh : F.graph.connectedComponentMk (F.head e) ≠ c := by
      rwa [connectedComponentMk_head_eq e]
    rw [restrictToComponent_of_not_mem x hh, restrictToComponent_of_not_mem x hc, map_zero,
      map_zero]

/-- **Remark 21, the lower bound.** If every connected component carries a global section that is
non-zero at some node of the component, then the number of components is at most the dimension of
the space of global sections. -/
theorem card_components_le_finrank [Finite N] [Finite E] [Fintype F.graph.ConnectedComponent]
    (h : ∀ c : F.graph.ConnectedComponent, ∃ x ∈ F.globalSections, ∃ v,
      F.graph.connectedComponentMk v = c ∧ x v ≠ 0) :
    Fintype.card F.graph.ConnectedComponent ≤ finrank ℝ F.globalSections := by
  have := Fintype.ofFinite N
  choose x hx v hv hxv using h
  let y : F.graph.ConnectedComponent → F.globalSections :=
    fun c ↦ ⟨F.restrictToComponent c (x c), restrictToComponent_mem c (hx c)⟩
  have hy_self : ∀ c, (y c : F.Cochain0) (v c) = x c (v c) :=
    fun c ↦ restrictToComponent_of_mem (x c) (hv c)
  have hy_other : ∀ c c', c' ≠ c → (y c' : F.Cochain0) (v c) = 0 :=
    fun c c' hne ↦ restrictToComponent_of_not_mem (x c') (by rw [hv c]; exact Ne.symm hne)
  have hli : LinearIndependent ℝ y := by
    rw [linearIndependent_iff']
    intro s g hsum c hc
    have heval := congrArg (F.evalAt (v c)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single c (fun c' _ hne ↦ by
      simp only [map_smul]; exact smul_eq_zero_of_right _ (hy_other c c' hne))
      (fun hnot ↦ absurd hc hnot), map_smul] at heval
    exact (smul_eq_zero.1 heval).resolve_right (by
      change (y c : F.Cochain0) (v c) ≠ 0
      rw [hy_self]; exact hxv c)
  exact hli.fintype_card_le_finrank

end NetworkSheaf

namespace CausalAbstractionNetwork

variable {N E : Type*} [Finite N] [Finite E] (G : CausalAbstractionNetwork N E)

/-- **Remark 21 for a consistent CAN, at the level of vectors.** Choose one agent `rep c` in each
connected component, for instance the coarsest one with `h_c` variables. Then
`dim ker L ≤ Σ_c d_{rep c}`. If moreover every component carries a vector global section that is
non-zero somewhere in it, then `k ≤ dim ker L`, where `k` is the number of components. -/
theorem remark21 [Fintype G.toSheaf.graph.ConnectedComponent] (hG : G.IsConsistent)
    {rep : G.toSheaf.graph.ConnectedComponent → N}
    (hrep : ∀ c, G.toSheaf.graph.connectedComponentMk (rep c) = c)
    (hsec : ∀ c : G.toSheaf.graph.ConnectedComponent, ∃ x ∈ G.toSheaf.globalSections, ∃ v,
      G.toSheaf.graph.connectedComponentMk v = c ∧ x v ≠ 0) :
    Fintype.card G.toSheaf.graph.ConnectedComponent ≤ finrank ℝ G.toSheaf.globalSections ∧
      finrank ℝ G.toSheaf.globalSections ≤ ∑ c, G.dim (rep c) := by
  have := Fintype.ofFinite N
  have := Fintype.ofFinite E
  exact ⟨NetworkSheaf.card_components_le_finrank hsec,
    NetworkSheaf.finrank_globalSections_le_sum (G.hasInjectiveRestrictions hG) hrep⟩

end CausalAbstractionNetwork

/-! ## Two components -/

namespace TwoComponents

open CausalAbstractionNetwork

/-- The agents: the fine and coarse agents of `Examples.TwoNodes`, and an isolated agent. -/
inductive Node
  /-- The fine agent, with two variables. -/
  | fine
  /-- The coarse agent, with one variable. -/
  | coarse
  /-- An agent with one variable and no edge. -/
  | alone
  deriving DecidableEq, Fintype

/-- The number of variables of each agent. -/
def dim : Node → ℕ
  | .fine => 2
  | .coarse => 1
  | .alone => 1

/-- One edge, from the fine to the coarse agent, with embedding `(3/5, 4/5)ᵀ`. The isolated agent
forms a second component. -/
noncomputable def network : CausalAbstractionNetwork Node Unit where
  dim := dim
  fine _ := .fine
  coarse _ := .coarse
  embedding _ := !![3/5; 4/5]

/-- The embedding is Stiefel, so the network is consistent. -/
theorem consistent : network.IsConsistent := fun _ ↦ Examples.TwoNodes.consistent ()

/-- The global section of the first component: `1` at the coarse agent, its embedding at the fine
agent, and `0` at the isolated agent. -/
noncomputable def edgeSection : network.toSheaf.Cochain0 :=
  WithLp.toLp 2 fun v ↦ match v with
    | .fine => Matrix.toEuclideanLin (!![3/5; 4/5] : Matrix (Fin 2) (Fin 1) ℝ) (WithLp.toLp 2 ![1])
    | .coarse => WithLp.toLp 2 ![1]
    | .alone => 0

/-- The global section of the second component: `1` at the isolated agent and `0` elsewhere. -/
noncomputable def aloneSection : network.toSheaf.Cochain0 :=
  WithLp.toLp 2 fun v ↦ match v with
    | .fine => 0
    | .coarse => 0
    | .alone => WithLp.toLp 2 ![1]

/-- Both cochains are global sections. -/
theorem sections_mem :
    edgeSection ∈ network.toSheaf.globalSections ∧
      aloneSection ∈ network.toSheaf.globalSections := by
  refine ⟨network.mem_globalSections_iff.2 fun _ ↦ rfl, network.mem_globalSections_iff.2 fun _ ↦ ?_⟩
  change (0 : EuclideanSpace ℝ (Fin 2)) = Matrix.toEuclideanLin _ 0
  rw [map_zero]

/-- The value `1` is not zero in the line. -/
theorem toLp_one_ne_zero : (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  intro h
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) h
  simp at this

/-- **Sanity for `remark21`.** The network is consistent, one node can be chosen in every
connected component, and every component carries a global section that is non-zero at some node
of the component. -/
theorem remark21_sanity :
    network.IsConsistent ∧
      (∃ rep : network.toSheaf.graph.ConnectedComponent → Node,
        ∀ c, network.toSheaf.graph.connectedComponentMk (rep c) = c) ∧
      ∀ c : network.toSheaf.graph.ConnectedComponent,
        ∃ x ∈ network.toSheaf.globalSections, ∃ v,
          network.toSheaf.graph.connectedComponentMk v = c ∧ x v ≠ 0 := by
  refine ⟨consistent, ⟨fun c ↦ Quot.out c, fun c ↦ Quot.out_eq c⟩, fun c ↦ ?_⟩
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h w =>
    cases w
    · refine ⟨edgeSection, sections_mem.1, .coarse, ?_, toLp_one_ne_zero⟩
      exact SimpleGraph.ConnectedComponent.eq.2
        (network.toSheaf.graph_adj_of_edge () (by simp [network])).reachable.symm
    · exact ⟨edgeSection, sections_mem.1, .coarse, rfl, toLp_one_ne_zero⟩
    · exact ⟨aloneSection, sections_mem.2, .alone, rfl, toLp_one_ne_zero⟩

end TwoComponents

end AbstractionNetworks
