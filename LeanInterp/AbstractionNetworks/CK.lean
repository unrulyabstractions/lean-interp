import LeanInterp.AbstractionNetworks.Examples

/-!
# Diffusion of causal knowledge as probability measures

D'Acunto, Di Lorenzo and Barbarossa, Sections 6.4 and 6.5.

Each agent holds its **causal knowledge** (CK), a probability measure on its own value space
`ℝ^{d_i}`. The paper moves CK along a consistent network in three steps.

* **Coboundary (Equation 19).** On the edge `e` with fine end `i` and coarse end `j`, the edge mixes
  the fine CK with the embedded coarse CK: `δ(χ)_e = α_e χ_i + (1 - α_e) (V_e)_# χ_j`.
* **Dual coboundary (Equation 20).** Node `i` mixes what its star sends back: edges where `i` is
  fine send `δ(χ)_e`, edges where `i` is coarse send `(V_eᵀ)_# δ(χ)_e`, with assimilation weights
  `β_{i,e}` that sum to one over the star.
* **Laplacian and update (Equations 21, 22 and 28).** `L = δ⋆ ∘ δ` and
  `χ(t + 1) = λ χ(t) + (1 - λ) L(χ(t))` node by node.

A **global section** (Equation 27) is a CK cochain with `χ_i = (V_e)_# χ_j` on every edge.

## What we prove

* `laplacian_univ`: `L` maps probability cochains to probability cochains.
* `lemma18`: a fixed point of the update with `λ_i < 1` satisfies `χ_i = L(χ)_i`. With `λ_i = 1`
  every cochain is fixed and Lemma 18 fails (`TwoNodesCK.lemma18_fails_at_one`).
* `ckLaplacian_of_smooth`: with `α_e = 1`, every smooth cochain (Section 6.8) is fixed by `L`.
* `isFixed_of_isGlobalSection`: in a consistent network every global section is fixed, for all
  parameters. This is the direction `Γ ⊆ Fix` of Theorem 19.
* The direction `Fix ⊆ Γ` fails at `α_e = 1` (`TwoNodesCK.fixed_not_section`). We state the
  converse with `α_e < 1` as an open problem (`Theorem19Converse`).
* `isGlobalSection_dirac_zero`: the Dirac measures at the origin always form a global section, so
  `Fix ≠ ∅` in every consistent network. On the wedge, which respects the functoriality of
  Definition 7, the vector global sections are zero, so Theorem 20's direction
  `Fix ≠ ∅ ⇒ 0 < dim ker L` fails
  (`Examples.Wedge.dirac_zero_isFixed`, `not_theorem20Forward`).

We work with measures rather than probability measures so that the operations are sums and scalar
multiples. The weights are in `ℝ≥0` and bounded by one.
-/

namespace AbstractionNetworks

set_option linter.unusedSectionVars false

open MeasureTheory Module
open scoped NNReal ENNReal

namespace CausalAbstractionNetwork

variable {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N]
  (G : CausalAbstractionNetwork N E)

/-- A **CK cochain**: a measure on the value space of every agent. -/
abbrev CKCochain := ∀ v, Measure (Stalk (G.dim v))

/-- The pushforward along the embedding `V_e : ℝ^{d_j} → ℝ^{d_i}` (restriction map, Eq. 18). -/
noncomputable def embedPush (e : E) (μ : Measure (Stalk (G.dim (G.coarse e)))) :
    Measure (Stalk (G.dim (G.fine e))) :=
  μ.map (Matrix.toEuclideanLin (G.embedding e))

/-- The pushforward along the abstraction `V_eᵀ : ℝ^{d_i} → ℝ^{d_j}` (extension map). -/
noncomputable def abstractPush (e : E) (μ : Measure (Stalk (G.dim (G.fine e)))) :
    Measure (Stalk (G.dim (G.coarse e))) :=
  μ.map (Matrix.toEuclideanLin (G.embedding e).transpose)

/-- Matrix maps between Euclidean spaces are measurable. -/
theorem measurable_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (Matrix.toEuclideanLin M) :=
  (Matrix.toEuclideanLin M).continuous_of_finiteDimensional.measurable

/-- **Equation 27.** A CK cochain is a **global section** when on every edge the fine CK is the
pushforward of the coarse CK along the embedding. -/
def IsGlobalSection (χ : G.CKCochain) : Prop := ∀ e, χ (G.fine e) = G.embedPush e (χ (G.coarse e))

/-- The hyper-parameters of CK diffusion: aggregation `α_e`, assimilation `β_{i,e}` split by the
role of `i` on `e`, and update `λ_i`. -/
structure CKParams where
  /-- The aggregation parameter `α_e ∈ [0, 1]` of each edge (Equation 19). -/
  aggregation : E → ℝ≥0
  /-- Every aggregation parameter is at most one. -/
  aggregation_le : ∀ e, aggregation e ≤ 1
  /-- The assimilation weight the fine end of `e` gives to `e`. -/
  assimFine : E → ℝ≥0
  /-- The assimilation weight the coarse end of `e` gives to `e`. -/
  assimCoarse : E → ℝ≥0
  /-- The assimilation weights of each node sum to one over its star (`β_i ∈ Δ^{|⋆(i)|}`). -/
  assim_sum : ∀ v, ∑ e ∈ Finset.univ.filter (fun e ↦ G.fine e = v), assimFine e +
    ∑ e ∈ Finset.univ.filter (fun e ↦ G.coarse e = v), assimCoarse e = 1
  /-- The update parameter `λ_i ∈ [0, 1]` of each node (Equation 28). -/
  update : N → ℝ≥0
  /-- Every update parameter is at most one. -/
  update_le : ∀ v, update v ≤ 1

variable {G}

/-- **Equation 19, the coboundary.** The edge `e` mixes the fine CK and the embedded coarse CK. -/
noncomputable def ckCoboundary (P : CKParams G) (χ : G.CKCochain) (e : E) :
    Measure (Stalk (G.dim (G.fine e))) :=
  P.aggregation e • χ (G.fine e) + (1 - P.aggregation e) • G.embedPush e (χ (G.coarse e))

/-- Move a measure from node `v` to node `i`: itself when `v = i`, zero otherwise. -/
noncomputable def atNode (i v : N) (μ : Measure (Stalk (G.dim v))) : Measure (Stalk (G.dim i)) :=
  if h : v = i then h ▸ μ else 0

/-- Moving a measure from a node to itself does nothing. -/
@[simp] theorem atNode_self (i : N) (μ : Measure (Stalk (G.dim i))) :
    atNode (G := G) i i μ = μ := by simp [atNode]

/-- Moving a measure to a different node gives zero. -/
theorem atNode_ne {i v : N} (h : v ≠ i) (μ : Measure (Stalk (G.dim v))) :
    atNode (G := G) i v μ = 0 := by simp [atNode, h]

/-- **Equations 20 to 22, the CK Laplacian.** Node `i` assimilates the edge CK of its star: as the
fine end of `e` it receives `δ(χ)_e`, as the coarse end it receives `(V_eᵀ)_# δ(χ)_e`. -/
noncomputable def ckLaplacian (P : CKParams G) (χ : G.CKCochain) : G.CKCochain := fun i ↦
  ∑ e, P.assimFine e • atNode i (G.fine e) (ckCoboundary P χ e) +
    ∑ e, P.assimCoarse e • atNode i (G.coarse e) (G.abstractPush e (ckCoboundary P χ e))

/-- **Equation 28, one update step:** `χ_i(t + 1) = λ_i χ_i(t) + (1 - λ_i) L(χ(t))_i`. -/
noncomputable def ckStep (P : CKParams G) (χ : G.CKCochain) : G.CKCochain := fun i ↦
  P.update i • χ i + (1 - P.update i) • ckLaplacian P χ i

/-- The fixed points `Fix(cc_λ(id, L))` of the update. -/
def IsFixed (P : CKParams G) (χ : G.CKCochain) : Prop := ckStep P χ = χ

/-- A **probability cochain**: every agent's CK has total mass one. -/
def IsProbability (χ : G.CKCochain) : Prop := ∀ v, χ v Set.univ = 1

/-- Gathering the terms of a star: summing `c_e • atNode i (f e) (μ (f e))` over the edges gives
the total weight of the edges with `f e = i`, times `μ i`. -/
theorem sum_atNode (f : E → N) (c : E → ℝ≥0) (μ : G.CKCochain) (i : N) :
    ∑ e, c e • atNode (G := G) i (f e) (μ (f e)) =
      (∑ e ∈ Finset.univ.filter (fun e ↦ f e = i), c e) • μ i := by
  rw [Finset.sum_filter, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : f e = i
  · subst h; simp
  · simp [atNode_ne h, h]

/-- Total mass of a gathered sum at a node: at most the sum of the weights of the edges at the
node, when every term has mass at most one. -/
theorem atNode_univ (i v : N) (μ : Measure (Stalk (G.dim v))) :
    atNode (G := G) i v μ Set.univ = if v = i then μ Set.univ else 0 := by
  by_cases h : v = i
  · subst h; simp
  · simp [atNode_ne h, h]

/-- The coboundary of a probability cochain is a probability measure on every edge. -/
theorem ckCoboundary_univ (P : CKParams G) {χ : G.CKCochain} (hχ : IsProbability χ) (e : E) :
    ckCoboundary P χ e Set.univ = 1 := by
  simp only [ckCoboundary, add_apply, smul_apply, embedPush,
    Measure.map_apply (measurable_toEuclideanLin _) MeasurableSet.univ, Set.preimage_univ,
    hχ (G.fine e), hχ (G.coarse e), smul_eq_mul, ENNReal.smul_def, mul_one]
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le (P.aggregation_le e), ENNReal.coe_one]

/-- **The CK Laplacian maps probability cochains to probability cochains.** -/
theorem laplacian_univ (P : CKParams G) {χ : G.CKCochain} (hχ : IsProbability χ) :
    IsProbability (ckLaplacian P χ) := by
  intro i
  have hab : ∀ e, G.abstractPush e (ckCoboundary P χ e) Set.univ = 1 := fun e ↦ by
    rw [abstractPush, Measure.map_apply (measurable_toEuclideanLin _) MeasurableSet.univ,
      Set.preimage_univ, ckCoboundary_univ P hχ]
  simp only [ckLaplacian, add_apply, _root_.sum_apply,
    smul_apply, atNode_univ, smul_eq_mul, ENNReal.smul_def]
  have h1 : ∀ e, (if G.fine e = i then ckCoboundary P χ e Set.univ else 0) =
      if G.fine e = i then 1 else 0 := fun e ↦ by split_ifs <;> simp [ckCoboundary_univ P hχ]
  have h2 : ∀ e, (if G.coarse e = i then G.abstractPush e (ckCoboundary P χ e) Set.univ else 0) =
      if G.coarse e = i then 1 else 0 := fun e ↦ by split_ifs <;> simp [hab]
  simp only [h1, h2, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have := P.assim_sum i
  exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) this

/-- **Lemma 18.** If `χ` is a fixed point of the update, `λ_i < 1`, and the CK at `i` is a
finite measure, then `χ_i = L(χ)_i`. The finiteness holds for probability cochains
(`lemma18_of_isProbability`). -/
theorem lemma18 (P : CKParams G) {χ : G.CKCochain} (hfix : IsFixed P χ) {i : N}
    (hlam : P.update i < 1) (hfin : ∀ s, χ i s ≠ ∞) :
    ckLaplacian P χ i = χ i := by
  have h := congrFun hfix i
  ext s _
  have hs := congrArg (fun μ : Measure _ ↦ μ s) h
  simp only [ckStep, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul] at hs
  have hsplit : χ i s = (P.update i : ℝ≥0∞) * χ i s + ((1 - P.update i : ℝ≥0) : ℝ≥0∞) * χ i s := by
    rw [← add_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le (P.update_le i), ENNReal.coe_one,
      one_mul]
  have hne : ((1 - P.update i : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simpa [tsub_eq_zero_iff_le, not_le] using hlam
  have h1 : ((1 - P.update i : ℝ≥0) : ℝ≥0∞) * ckLaplacian P χ i s =
      ((1 - P.update i : ℝ≥0) : ℝ≥0∞) * χ i s := by
    have := hs.trans hsplit
    exact (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin s))).1 this
  exact (ENNReal.mul_right_inj hne ENNReal.coe_ne_top).1 h1

/-- **Lemma 18 for probability cochains.** -/
theorem lemma18_of_isProbability (P : CKParams G) {χ : G.CKCochain} (hχ : IsProbability χ)
    (hfix : IsFixed P χ) {i : N} (hlam : P.update i < 1) : ckLaplacian P χ i = χ i := by
  refine lemma18 P hfix hlam (fun s ↦ ?_)
  exact ne_top_of_le_ne_top (by rw [hχ i]; exact ENNReal.one_ne_top)
    (measure_mono (Set.subset_univ s))

/-- In a consistent network, abstracting an embedded measure gives it back:
`(V_eᵀ)_# (V_e)_# μ = μ`. -/
theorem abstractPush_embedPush (hG : G.IsConsistent) (e : E)
    (μ : Measure (Stalk (G.dim (G.coarse e)))) : G.abstractPush e (G.embedPush e μ) = μ := by
  rw [abstractPush, embedPush, Measure.map_map (measurable_toEuclideanLin _)
    (measurable_toEuclideanLin _)]
  have : (Matrix.toEuclideanLin (G.embedding e).transpose ∘
      Matrix.toEuclideanLin (G.embedding e)) = id := by
    funext y
    apply WithLp.ofLp_injective 2
    simp [Matrix.ofLp_toLpLin, (hG e).transpose_mulVec_mulVec]
  rw [this, Measure.map_id]

/-- On a global section of a consistent network, the CK Laplacian is the identity. -/
theorem ckLaplacian_of_isGlobalSection (hG : G.IsConsistent) (P : CKParams G) {χ : G.CKCochain}
    (hχ : G.IsGlobalSection χ) : ckLaplacian P χ = χ := by
  have hδ : ∀ e, ckCoboundary P χ e = χ (G.fine e) := by
    intro e
    rw [ckCoboundary, ← hχ e, ← add_smul, add_tsub_cancel_of_le (P.aggregation_le e), one_smul]
  have hδ' : ∀ e, G.abstractPush e (ckCoboundary P χ e) = χ (G.coarse e) := by
    intro e
    rw [hδ e, hχ e, abstractPush_embedPush hG]
  funext i
  simp only [ckLaplacian]
  simp only [hδ']
  simp only [hδ]
  rw [sum_atNode G.fine P.assimFine χ i, sum_atNode G.coarse P.assimCoarse χ i, ← add_smul,
    P.assim_sum i, one_smul]

/-- **Theorem 19, the direction `Γ ⊆ Fix`.** In a consistent network every global section is a
fixed point of the update, for all parameters `α, β, λ`. -/
theorem isFixed_of_isGlobalSection (hG : G.IsConsistent) (P : CKParams G) {χ : G.CKCochain}
    (hχ : G.IsGlobalSection χ) : IsFixed P χ := by
  funext i
  rw [ckStep, ckLaplacian_of_isGlobalSection hG P hχ, ← add_smul,
    add_tsub_cancel_of_le (P.update_le i), one_smul]

/-- **The Dirac cochain at the origin is a global section** of every network: every embedding maps
the origin to the origin. -/
theorem isGlobalSection_dirac_zero : G.IsGlobalSection (fun _ ↦ Measure.dirac 0) := by
  intro e
  rw [embedPush, Measure.map_dirac' (measurable_toEuclideanLin _), map_zero]

/-- The Dirac cochain at the origin is a probability cochain. -/
theorem isProbability_dirac_zero : IsProbability (G := G) (fun _ ↦ Measure.dirac 0) :=
  fun _ ↦ measure_univ

/-- Pushing a Dirac measure along the embedding moves its atom. -/
theorem embedPush_dirac (e : E) (a : Stalk (G.dim (G.coarse e))) :
    G.embedPush e (Measure.dirac a) = Measure.dirac (Matrix.toEuclideanLin (G.embedding e) a) :=
  Measure.map_dirac' (measurable_toEuclideanLin _) a

/-- Pushing a Dirac measure along the abstraction moves its atom. -/
theorem abstractPush_dirac (e : E) (a : Stalk (G.dim (G.fine e))) :
    G.abstractPush e (Measure.dirac a) =
      Measure.dirac (Matrix.toEuclideanLin (G.embedding e).transpose a) :=
  Measure.map_dirac' (measurable_toEuclideanLin _) a

/-- With aggregation `α_e = 1` the edge keeps only the fine CK. -/
theorem ckCoboundary_of_aggregation_one (P : CKParams G) (h1 : ∀ e, P.aggregation e = 1)
    (χ : G.CKCochain) (e : E) : ckCoboundary P χ e = χ (G.fine e) := by
  ext s _
  simp [ckCoboundary, h1 e]

/-- **The CK Laplacian at `α = 1`.** Node `i` keeps its own CK with the weight of the edges where
it is fine, and receives the abstracted fine CK along the edges where it is coarse. -/
theorem ckLaplacian_of_aggregation_one (P : CKParams G) (h1 : ∀ e, P.aggregation e = 1)
    (χ : G.CKCochain) (i : N) :
    ckLaplacian P χ i = (∑ e ∈ Finset.univ.filter (fun e ↦ G.fine e = i), P.assimFine e) • χ i +
      ∑ e, P.assimCoarse e • atNode i (G.coarse e) (G.abstractPush e (χ (G.fine e))) := by
  simp only [ckLaplacian, ckCoboundary_of_aggregation_one P h1]
  rw [sum_atNode G.fine P.assimFine χ i]

/-- **At `α = 1`, smooth cochains are fixed by the CK Laplacian.** If every coarse CK is the
abstraction of the fine CK on its edge (the smoothness functional of Equation 41 vanishes), then
`L(χ) = χ`. Such cochains need not be global sections (`TwoNodesCK.fixed_not_section`). -/
theorem ckLaplacian_of_smooth (P : CKParams G) (h1 : ∀ e, P.aggregation e = 1)
    {χ : G.CKCochain} (hs : ∀ e, G.abstractPush e (χ (G.fine e)) = χ (G.coarse e)) :
    ckLaplacian P χ = χ := by
  funext i
  rw [ckLaplacian_of_aggregation_one P h1]
  simp only [hs]
  rw [sum_atNode G.coarse P.assimCoarse χ i, ← add_smul, P.assim_sum i, one_smul]

/-- With update `λ_i = 1` at every node, every cochain is fixed. -/
theorem isFixed_of_update_one (P : CKParams G) (h1 : ∀ v, P.update v = 1) (χ : G.CKCochain) :
    IsFixed P χ := by
  funext i
  ext s _
  simp [ckStep, h1 i]

/-- **The converse direction of Theorem 19, `Fix ⊆ Γ`, with aggregation `α_e < 1`.** The paper
claims it for all parameters. It fails at `α_e = 1` (`TwoNodesCK.fixed_not_section`). We do not
know whether it holds when every `α_e < 1` and every `λ_i < 1`, and leave it open. -/
def Theorem19Converse : Prop :=
  ∀ (N E : Type) [Fintype N] [Fintype E] [DecidableEq N] (G : CausalAbstractionNetwork N E)
    (P : CKParams G) (χ : G.CKCochain), G.IsConsistent → IsProbability χ →
    (∀ e, P.aggregation e < 1) → (∀ v, P.update v < 1) → IsFixed P χ → G.IsGlobalSection χ

end CausalAbstractionNetwork

/-- **Theorem 20, the direction `Fix ≠ ∅ ⇒ 0 < dim ker L`**, as stated in the paper for every
consistent and connected network. It is false (`not_theorem20Forward`). -/
def Theorem20Forward : Prop :=
  ∀ (N E : Type) [Fintype N] [Fintype E] [DecidableEq N] (G : CausalAbstractionNetwork N E)
    (P : G.CKParams), G.IsConsistent → G.toSheaf.graph.Connected →
    (∃ χ : G.CKCochain, CausalAbstractionNetwork.IsProbability χ ∧
      CausalAbstractionNetwork.IsFixed P χ) → 0 < finrank ℝ G.toSheaf.globalSections

namespace Examples.Diamond

open CausalAbstractionNetwork

/-- The diamond is connected. -/
theorem connected : network.toSheaf.graph.Connected := by
  have h1 := network.toSheaf.graph_adj_of_edge .leftTop (by simp [network]; decide)
  have h2 := network.toSheaf.graph_adj_of_edge .rightTop (by simp [network]; decide)
  have h3 := network.toSheaf.graph_adj_of_edge .bottomLeft (by simp [network]; decide)
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v ↦ ?_, ⟨.top⟩⟩
  have h : ∀ w, network.toSheaf.graph.Reachable .top w := by
    rintro (_ | _ | _ | _)
    · rfl
    · exact h1.reachable.symm
    · exact h2.reachable.symm
    · exact h1.reachable.symm.trans h3.reachable.symm
  exact (h u).symm.trans (h v)

/-- Every node of the diamond lies on exactly two edges. -/
theorem star_card (v : Node) :
    (Finset.univ.filter fun e ↦ network.fine e = v).card +
      (Finset.univ.filter fun e ↦ network.coarse e = v).card = 2 := by
  cases v <;> decide

/-- Parameters for the diamond: `α_e = 1/2`, `β_{i,e} = 1/2`, `λ_i = 1/2`. -/
noncomputable def params : network.CKParams where
  aggregation _ := 1 / 2
  aggregation_le _ := by norm_num
  assimFine _ := 1 / 2
  assimCoarse _ := 1 / 2
  assim_sum v := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← add_mul, ← Nat.cast_add, star_card]
    norm_num
  update _ := 1 / 2
  update_le _ := by norm_num

/-- **The Dirac cochain at the origin is a fixed point on the diamond,** although the diamond has
no non-zero vector global section (`finrank_globalSections_eq_zero`). -/
theorem dirac_zero_isFixed : IsFixed params (fun _ ↦ Measure.dirac 0) :=
  isFixed_of_isGlobalSection consistent params isGlobalSection_dirac_zero

end Examples.Diamond

namespace Examples.Wedge

open CausalAbstractionNetwork

/-- Parameters for the wedge: `α_e = 1/2`, the fine agent splits its assimilation weight `1/2`,
`1/2` over its two edges, each coarse agent gives weight `1` to its edge, and `λ_i = 1/2`. -/
noncomputable def params : network.CKParams where
  aggregation _ := 1 / 2
  aggregation_le _ := by norm_num
  assimFine _ := 1 / 2
  assimCoarse _ := 1
  assim_sum v := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    cases v
    · have h1 : (Finset.univ.filter fun e ↦ network.fine e = Node.fine).card = 2 := by decide
      have h2 : (Finset.univ.filter fun e ↦ network.coarse e = Node.fine).card = 0 := by decide
      rw [h1, h2]; norm_num
    · have h1 : (Finset.univ.filter fun e ↦ network.fine e = Node.left).card = 0 := by decide
      have h2 : (Finset.univ.filter fun e ↦ network.coarse e = Node.left).card = 1 := by decide
      rw [h1, h2]; norm_num
    · have h1 : (Finset.univ.filter fun e ↦ network.fine e = Node.right).card = 0 := by decide
      have h2 : (Finset.univ.filter fun e ↦ network.coarse e = Node.right).card = 1 := by decide
      rw [h1, h2]; norm_num
  update _ := 1 / 2
  update_le _ := by norm_num

/-- **The Dirac cochain at the origin is a fixed point on the wedge,** although the wedge has no
non-zero vector global section (`finrank_globalSections_eq_zero`). -/
theorem dirac_zero_isFixed : IsFixed params (fun _ ↦ Measure.dirac 0) :=
  isFixed_of_isGlobalSection consistent params isGlobalSection_dirac_zero

end Examples.Wedge

/-- **Theorem 20 fails as stated.** The wedge is consistent and connected. It respects the
functoriality of Definition 7, its embeddings are CLCAs in which every fine variable is relevant,
and its dimensions are distinct. Its update has a probability fixed point (the Dirac cochain at the
origin), but its space of vector global sections is zero. The wedge has two maximal nodes. If one
node lay above every other, Definition 7 would give `dim ker L ≥ h > 0` and the direction would
hold trivially. -/
theorem not_theorem20Forward : ¬ Theorem20Forward := by
  intro h
  have := h _ _ Examples.Wedge.network Examples.Wedge.params Examples.Wedge.consistent
    Examples.Wedge.connected ⟨_, CausalAbstractionNetwork.isProbability_dirac_zero,
      Examples.Wedge.dirac_zero_isFixed⟩
  rw [Examples.Wedge.finrank_globalSections_eq_zero] at this
  exact lt_irrefl 0 this

/-! ## Two nodes: Lemma 18 at `λ = 1` and Theorem 19 at `α = 1` -/

namespace TwoNodesCK

open CausalAbstractionNetwork Examples.TwoNodes

/-- The point `(4/5, -3/5)` of the fine agent's value space, orthogonal to the embedding. -/
noncomputable def finePoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4/5, -3/5]

/-- The cochain with fine CK `δ_{(4/5,-3/5)}` and coarse CK `δ_0`. -/
noncomputable def chi : network.CKCochain
  | .fine => Measure.dirac finePoint
  | .coarse => Measure.dirac 0

/-- Parameters with aggregation `α`, all assimilation weights `1` and update `λ`. -/
noncomputable def params (α lam : ℝ≥0) (hα : α ≤ 1) (hlam : lam ≤ 1) : network.CKParams where
  aggregation _ := α
  aggregation_le _ := hα
  assimFine _ := 1
  assimCoarse _ := 1
  assim_sum v := by
    cases v <;> simp [network, Finset.filter_true_of_mem, Finset.filter_false_of_mem]
  update _ := lam
  update_le _ := hlam

/-- The embedding sends the origin to the origin and abstracts `(4/5, -3/5)` to `0`. -/
theorem abstract_finePoint :
    Matrix.toEuclideanLin (!![3/5; 4/5] : Matrix (Fin 2) (Fin 1) ℝ).transpose finePoint = 0 := by
  apply WithLp.ofLp_injective 2
  simp only [Matrix.ofLp_toLpLin, WithLp.ofLp_zero]
  ext i
  fin_cases i
  simp [finePoint, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  norm_num

/-- `δ_{(4/5,-3/5)} ≠ δ_{(0,0)}`. -/
theorem finePoint_dirac_ne :
    Measure.dirac finePoint ≠ Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {finePoint}) h
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ({finePoint} : Set _) := by
    intro h0
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (Set.mem_singleton_iff.1 h0)
    simp [finePoint] at this
    norm_num at this
  simp [Measure.dirac_apply_of_mem (Set.mem_singleton finePoint), hne] at this

/-- `chi` is not a global section: `δ_{(4/5,-3/5)}` is not the pushforward of `δ_0`. -/
theorem chi_not_isGlobalSection : ¬ network.IsGlobalSection chi := by
  intro h
  have := h ()
  change Measure.dirac finePoint = network.embedPush () (Measure.dirac 0) at this
  rw [embedPush_dirac, map_zero] at this
  exact finePoint_dirac_ne this

/-- `chi` is smooth: the abstraction of `δ_{(4/5,-3/5)}` is `δ_0`. -/
theorem chi_smooth :
    ∀ e, network.abstractPush e (chi (network.fine e)) = chi (network.coarse e) := by
  intro e
  exact (abstractPush_dirac (G := network) () finePoint).trans
    (congrArg Measure.dirac abstract_finePoint)

/-- **Theorem 19, direction `Fix ⊆ Γ`, fails at `α = 1`.** For every update parameter `λ`, the
probability cochain `chi` is a fixed point but not a global section. The network is consistent. -/
theorem fixed_not_section (lam : ℝ≥0) (hlam : lam ≤ 1) :
    IsFixed (params 1 lam le_rfl hlam) chi ∧ ¬ network.IsGlobalSection chi := by
  refine ⟨?_, chi_not_isGlobalSection⟩
  have hL := ckLaplacian_of_smooth (params 1 lam le_rfl hlam) (fun _ ↦ rfl) chi_smooth
  funext v
  rw [ckStep, hL, ← add_smul, add_tsub_cancel_of_le ((params 1 lam le_rfl hlam).update_le v),
    one_smul]

/-- `chi` is a probability cochain. -/
theorem isProbability_chi : IsProbability chi := by
  rintro (_ | _) <;> exact Measure.dirac_apply_of_mem (Set.mem_univ _)

/-- The cochain with fine CK `δ_{(4/5,-3/5)}` and coarse CK `δ_1`: it is not smooth. -/
noncomputable def chi' : network.CKCochain
  | .fine => Measure.dirac finePoint
  | .coarse => Measure.dirac (WithLp.toLp 2 ![1])

/-- At `α = 1`, the CK Laplacian replaces the coarse CK of `chi'` by `δ_0`. -/
theorem ckLaplacian_chi'_coarse (lam : ℝ≥0) (hlam : lam ≤ 1) :
    ckLaplacian (params 1 lam le_rfl hlam) chi' .coarse = Measure.dirac 0 := by
  rw [ckLaplacian_of_aggregation_one _ (fun _ ↦ rfl)]
  have hX : network.abstractPush () (chi' (network.fine ())) = Measure.dirac 0 := by
    exact (abstractPush_dirac (G := network) () finePoint).trans
      (congrArg Measure.dirac abstract_finePoint)
  have hfilter : (Finset.univ.filter fun e : Unit ↦ network.fine e = Node.coarse) = ∅ := by
    ext e; simp [network]
  rw [hfilter, Finset.sum_empty, zero_smul, zero_add]
  simp only [Fintype.univ_unit, Finset.sum_singleton, hX]
  exact one_smul ℝ≥0 (Measure.dirac (0 : Stalk 1))

/-- `δ_1 ≠ δ_0` on the line. -/
theorem dirac_one_ne :
    Measure.dirac (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ≠ Measure.dirac 0 := by
  intro h
  have := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ {0}) h
  have hne : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∉ ({0} : Set _) := by
    intro h0
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (Set.mem_singleton_iff.1 h0)
    simp at this
  simp [Measure.dirac_apply_of_mem (Set.mem_singleton (0 : EuclideanSpace ℝ (Fin 1))), hne] at this

/-- **Lemma 18 fails at `λ = 1`.** With `λ = 1` every cochain is fixed
(`isFixed_of_update_one`). With `α = 1` the cochain `chi'` is fixed, yet `L(chi')` differs from
`chi'` at the coarse node. -/
theorem lemma18_fails_at_one :
    IsFixed (params 1 1 le_rfl le_rfl) chi' ∧
      ckLaplacian (params 1 1 le_rfl le_rfl) chi' .coarse ≠ chi' .coarse := by
  refine ⟨isFixed_of_update_one _ (fun _ ↦ rfl) _, ?_⟩
  rw [ckLaplacian_chi'_coarse]
  exact fun h ↦ dirac_one_ne h.symm

end TwoNodesCK

end AbstractionNetworks
