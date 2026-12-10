import LeanInterp.AbstractionNetworks.CK
import LeanInterp.AbstractionNetworks.Counterexamples

/-!
# Causal knowledge on small networks: where Lemma 18 and Theorems 19 and 20 fail

D'Acunto, Di Lorenzo and Barbarossa, Section 6.5.

We run the CK diffusion of `CK.lean` on small networks.

* `Examples.Diamond.dirac_zero_isFixed`, `Examples.Wedge.dirac_zero_isFixed`: the Dirac cochain at
  the origin is a fixed point of the update on networks whose only vector global section is zero.
* `not_theorem20Forward`: so Theorem 20's direction `Fix ≠ ∅ ⇒ 0 < dim ker L` fails, on the wedge,
  which meets the paper's hypotheses.
* `TwoNodesCK.fixed_not_section`: with aggregation `α = 1`, a fixed point need not be a global
  section, against Theorem 19.
* `TwoNodesCK.lemma18_fails_at_one`: with update `λ = 1`, Lemma 18 fails.
* `ChainCK.fixed_not_section`, `not_theorem19Converse`: on the chain `3, 2, 1`, for every `α` and
  `λ`, a fixed probability cochain need not be a global section, against Theorem 19.

The diamond violates Definition 7; the wedge and the chain respect it.
-/

namespace AbstractionNetworks

open MeasureTheory Module
open scoped NNReal ENNReal

namespace Examples.Diamond

open CausalAbstractionNetwork

/-- The diamond is connected. -/
theorem connected : network.toSheaf.graph.Connected := by
  have h1 := network.toSheaf.graph_adj_of_edge .leftTop (by decide)
  have h2 := network.toSheaf.graph_adj_of_edge .rightTop (by decide)
  have h3 := network.toSheaf.graph_adj_of_edge .bottomLeft (by decide)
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

/-- **Theorem 20 fails as stated.** The wedge is consistent and connected. Its embeddings also
make every fine variable relevant, its dimensions are distinct, and every oriented path has length
one, so Definition 7 holds; we check these three by hand, not in Lean. Its update has a
probability fixed point (the Dirac cochain at the origin), but its space of vector global sections
is zero. The wedge has two maximal nodes. If one node lay above every other, Definition 7 would
give `dim ker L ≥ h > 0` and the direction would hold trivially. -/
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

/-- The abstraction `Vᵀ` sends `(4/5, -3/5)` to `0`. -/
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
probability cochain `chi` is a fixed point but not a global section. The network is consistent
(`Examples.TwoNodes.consistent`). -/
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

/-- The cochain with fine CK `δ_{(4/5,-3/5)}` and coarse CK `δ_1`. -/
noncomputable def chi' : network.CKCochain
  | .fine => Measure.dirac finePoint
  | .coarse => Measure.dirac (WithLp.toLp 2 ![1])

/-- At `α = 1`, the CK Laplacian replaces the coarse CK of `chi'` by `δ_0`. -/
theorem ckLaplacian_chi'_coarse (lam : ℝ≥0) (hlam : lam ≤ 1) :
    ckLaplacian (params 1 lam le_rfl hlam) chi' .coarse = Measure.dirac 0 := by
  rw [ckLaplacian_of_aggregation_one _ (fun _ ↦ rfl)]
  have hX : network.abstractPush () (chi' (network.fine ())) = Measure.dirac 0 := chi_smooth ()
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
(`isFixed_of_update_one`), so `chi'` is fixed. With `α = 1` as well, `L(chi')` differs from
`chi'` at the coarse node. -/
theorem lemma18_fails_at_one :
    IsFixed (params 1 1 le_rfl le_rfl) chi' ∧
      ckLaplacian (params 1 1 le_rfl le_rfl) chi' .coarse ≠ chi' .coarse := by
  refine ⟨isFixed_of_update_one _ (fun _ ↦ rfl) _, ?_⟩
  rw [ckLaplacian_chi'_coarse]
  exact fun h ↦ dirac_one_ne h.symm

end TwoNodesCK

/-! ## The chain: Theorem 19 fails with `α < 1` and `λ < 1` -/

namespace ChainCK

open CausalAbstractionNetwork Chain TwoNodesCK

/-- Parameters on the chain `a ⩽ b ⩽ c` with any aggregation `α` and update `λ`. The middle agent
`b` puts its whole assimilation weight on its edge to `a` and weight zero on its edge to `c`. The
weights of `b` form the point `(1, 0)` of the simplex `Δ²`, which the paper allows. -/
noncomputable def params (α lam : ℝ≥0) (hα : α ≤ 1) (hlam : lam ≤ 1) : network.CKParams where
  aggregation _ := α
  aggregation_le _ := hα
  assimFine
    | .ab => 1
    | .bc => 0
  assimCoarse _ := 1
  assim_sum v := by
    rw [Finset.sum_filter, Finset.sum_filter, univ_edge, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    cases v <;> simp [network, Chain.fine, Chain.coarse]
  update _ := lam
  update_le _ := hlam

/-- The cochain with `δ_y` at `b`, its embedding at `a`, and `δ_0` at `c`, for the point
`y = (4/5, -3/5)` orthogonal to the column `(3/5, 4/5)` of `V_bc`. -/
noncomputable def chi : network.CKCochain
  | .a => network.embedPush .ab (Measure.dirac finePoint)
  | .b => Measure.dirac finePoint
  | .c => Measure.dirac 0

/-- Abstracting `δ_y` along `V_bc` gives `δ_0`. -/
theorem abstractPush_bc_finePoint :
    network.abstractPush .bc (Measure.dirac finePoint) = Measure.dirac 0 :=
  (abstractPush_dirac (G := network) .bc finePoint).trans
    (congrArg Measure.dirac abstract_finePoint)

/-- A mixture of a measure with itself is that measure. -/
theorem mix_self {α : ℝ≥0} (hα : α ≤ 1) {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    α • μ + (1 - α) • μ = μ := by
  rw [← add_smul, add_tsub_cancel_of_le hα, one_smul]

/-- On the edge `ab` the mixture is the CK of `a`: both parts are the embedding of `δ_y`. -/
theorem ckCoboundary_ab {α lam : ℝ≥0} (hα : α ≤ 1) (hlam : lam ≤ 1) :
    ckCoboundary (params α lam hα hlam) chi .ab = chi .a :=
  mix_self hα _

/-- On the edge `bc` the coarse agent `c` hears `δ_0`: the abstraction of `δ_y` and of the
embedded `δ_0` are both `δ_0`. -/
theorem abstractPush_ckCoboundary_bc {α lam : ℝ≥0} (hα : α ≤ 1) (hlam : lam ≤ 1) :
    network.abstractPush .bc (ckCoboundary (params α lam hα hlam) chi .bc) = chi .c := by
  have hmap : network.abstractPush .bc (ckCoboundary (params α lam hα hlam) chi .bc) =
      α • network.abstractPush .bc (Measure.dirac finePoint) +
        (1 - α) • network.abstractPush .bc (network.embedPush .bc (Measure.dirac 0)) := by
    have hmeas := measurable_toEuclideanLin (network.embedding .bc).transpose
    rw [abstractPush, ckCoboundary, Measure.map_add _ _ hmeas,
      Measure.map_smul _ hmeas.aemeasurable, Measure.map_smul _ hmeas.aemeasurable]
    rfl
  rw [hmap, abstractPush_bc_finePoint, abstractPush_embedPush Chain.consistent]
  exact mix_self hα _

/-- **The CK Laplacian fixes `chi`.** An edge end listens when its assimilation weight is
non-zero. Every edge end that listens agrees with `chi`. The fine end
`b` of the edge `bc` does not listen, so the disagreement on that edge goes unnoticed. -/
theorem ckLaplacian_chi {α lam : ℝ≥0} (hα : α ≤ 1) (hlam : lam ≤ 1) :
    ckLaplacian (params α lam hα hlam) chi = chi := by
  refine ckLaplacian_eq_self_of_agree _ (fun e he ↦ ?_) (fun e _ ↦ ?_)
  · cases e
    · exact ckCoboundary_ab hα hlam
    · exact absurd rfl he
  · cases e
    · rw [ckCoboundary_ab hα hlam]
      exact abstractPush_embedPush Chain.consistent .ab _
    · exact abstractPush_ckCoboundary_bc hα hlam

/-- `chi` is a probability cochain. -/
theorem isProbability_chi : IsProbability chi := by
  rintro (_ | _ | _)
  · change network.embedPush .ab (Measure.dirac finePoint) Set.univ = 1
    rw [embedPush, Measure.map_apply (measurable_toEuclideanLin _) MeasurableSet.univ,
      Set.preimage_univ]
    exact Measure.dirac_apply_of_mem (Set.mem_univ _)
  · exact Measure.dirac_apply_of_mem (Set.mem_univ _)
  · exact Measure.dirac_apply_of_mem (Set.mem_univ _)

/-- `chi` is not a global section: on the edge `bc`, `δ_y` is not the embedding of `δ_0`. -/
theorem chi_not_isGlobalSection : ¬ network.IsGlobalSection chi := by
  intro h
  have hbc : Measure.dirac finePoint = network.embedPush .bc (Measure.dirac 0) := h .bc
  rw [embedPush_dirac, map_zero] at hbc
  exact finePoint_dirac_ne hbc

/-- **Theorem 19, direction `Fix ⊆ Γ`, fails for every `α` and `λ`.** On the chain, for every
aggregation `α ∈ [0, 1]` and update `λ ∈ [0, 1]`, the probability cochain `chi` is fixed by the
update but is not a global section. -/
theorem fixed_not_section (α lam : ℝ≥0) (hα : α ≤ 1) (hlam : lam ≤ 1) :
    IsFixed (params α lam hα hlam) chi ∧ ¬ network.IsGlobalSection chi :=
  ⟨isFixed_of_ckLaplacian_eq_self _ (ckLaplacian_chi hα hlam), chi_not_isGlobalSection⟩

end ChainCK

/-- **Theorem 19 fails with `α < 1` and `λ < 1`.** The chain is consistent. Its embeddings make
every variable relevant (`Chain.relevant`) and its dimensions are distinct (`Chain.dim_injective`),
both in `Theorem17.lean`. Its poset `a ⩽ b ⩽ c` has one oriented path between any two agents, so
Definition 7 asks nothing beyond the edges; this last point is a hand check. With `α = λ = 1/2`
and the middle agent's assimilation weights `(1, 0)`, the cochain `ChainCK.chi` is a fixed
probability cochain that is not a global section. -/
theorem not_theorem19Converse : ¬ CausalAbstractionNetwork.Theorem19Converse := by
  intro h
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨hfix, hnot⟩ := ChainCK.fixed_not_section (1 / 2) (1 / 2) hhalf.le hhalf.le
  exact hnot (h _ _ Chain.network _ _ Chain.consistent ChainCK.isProbability_chi (fun _ ↦ hhalf)
    (fun _ ↦ hhalf) hfix)

end AbstractionNetworks
