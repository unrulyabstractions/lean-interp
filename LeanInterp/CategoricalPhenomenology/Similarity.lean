import Mathlib

/-!
# Similarity graphs and the count of components (Prentner, Section 3.2)

The toy model of Section 3.2 embeds `n` states into a real inner product space by a map `φ`.
It compares two states by the cosine of the angle between their embeddings (Eq. 3.1). For a
threshold `τ`, the **similarity graph** `G_sim(τ)` joins two different states when their cosine
similarity is at least `τ`.

Lowering the threshold only adds edges. So the number `β₀` of connected components can only
fall as `τ` falls (`betti0_simGraph_antitone`). At `τ ≤ -1` every pair is joined and `β₀ = 1`.
Relabeling the states, that is permuting the rows and columns of the similarity matrix together,
gives an isomorphic graph with the same `β₀` (`betti0_simGraph_relabel`). This is check (i) of
the paper's robustness checks, for `β₀`.

The embedding of a state may be the zero vector. Eq. 3.1 then divides by zero. Lean's convention
`x / 0 = 0` gives cosine similarity `0` there. The paper does not discuss this case.

## Main declarations

* `cosineSim`, `cosineSim_mem_Icc`: Eq. 3.1, with values in `[-1, 1]`.
* `simGraph`, `simGraph_anti`: the similarity graph, which grows as `τ` falls.
* `simGraph_eq_top`, `simGraph_eq_bot`: complete for `τ ≤ -1`, empty for `τ > 1`.
* `betti0`, `betti0_anti`, `betti0_simGraph_antitone`: the number of components.
* `betti0_simGraph_relabel`: `β₀` does not depend on the labels of the states.
-/

namespace LeanInterp.CategoricalPhenomenology

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **cosine similarity** of Eq. 3.1: the inner product divided by the product of the norms.
It is the cosine of the angle between `u` and `v`. -/
noncomputable def cosineSim (u v : E) : ℝ := ⟪u, v⟫ / (‖u‖ * ‖v‖)

/-- Cosine similarity is symmetric. -/
theorem cosineSim_comm (u v : E) : cosineSim u v = cosineSim v u := by
  rw [cosineSim, cosineSim, real_inner_comm, mul_comm]

/-- Cosine similarity lies in `[-1, 1]`, by the Cauchy-Schwarz inequality. -/
theorem cosineSim_mem_Icc (u v : E) : cosineSim u v ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one u v)

/-- A nonzero vector has cosine similarity `1` with itself. -/
theorem cosineSim_self {u : E} (hu : u ≠ 0) : cosineSim u u = 1 := by
  have h : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [cosineSim, real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero h h)]

variable {S : Type*}

/-- The **similarity graph** `G_sim(τ)` of Section 3.2.2: two different states are joined when
the cosine similarity of their embeddings is at least `τ`. -/
def simGraph (φ : S → E) (τ : ℝ) : SimpleGraph S where
  Adj i j := i ≠ j ∧ τ ≤ cosineSim (φ i) (φ j)
  symm := ⟨fun i j h => ⟨h.1.symm, (cosineSim_comm (φ j) (φ i)).symm ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two states are joined exactly when they differ and their similarity reaches `τ`. -/
theorem simGraph_adj (φ : S → E) (τ : ℝ) (i j : S) :
    (simGraph φ τ).Adj i j ↔ i ≠ j ∧ τ ≤ cosineSim (φ i) (φ j) :=
  Iff.rfl

/-- **Lowering the threshold adds edges.** If `τ' ≤ τ`, every edge of `G_sim(τ)` is an edge of
`G_sim(τ')`. This is the filtration of Appendix A. -/
theorem simGraph_anti (φ : S → E) {τ τ' : ℝ} (h : τ' ≤ τ) : simGraph φ τ ≤ simGraph φ τ' :=
  fun _ _ hij => ⟨hij.1, h.trans hij.2⟩

/-- At a threshold `τ ≤ -1` every two states are joined: the graph is complete. -/
theorem simGraph_eq_top (φ : S → E) {τ : ℝ} (h : τ ≤ -1) : simGraph φ τ = ⊤ := by
  ext i j
  simp only [simGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  exact fun _ => h.trans (cosineSim_mem_Icc _ _).1

/-- At a threshold `τ > 1` no two states are joined: the graph is empty. -/
theorem simGraph_eq_bot (φ : S → E) {τ : ℝ} (h : 1 < τ) : simGraph φ τ = ⊥ := by
  ext i j
  simp only [simGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_le]
  exact fun _ => (cosineSim_mem_Icc _ _).2.trans_lt h

/-- **Relabeling the states.** Permuting the states by `σ` permutes the similarity matrix by rows
and columns together. The new graph is the old one read through `σ`. -/
theorem simGraph_comp_equiv (φ : S → E) (τ : ℝ) (σ : S ≃ S) :
    simGraph (φ ∘ σ) τ = (simGraph φ τ).comap σ := by
  ext i j
  simp only [simGraph_adj, SimpleGraph.comap_adj, Function.comp_apply, σ.injective.ne_iff]

/-- The number `β₀` of connected components of a graph. For the clique complex of a graph, this
is its zeroth Betti number. -/
noncomputable def betti0 (G : SimpleGraph S) : ℕ := Nat.card G.ConnectedComponent

/-- **More edges, fewer components.** If `G ≤ H` on a finite vertex set, then `H` has at most as
many components as `G`: each component of `G` lies inside one of `H`, and every component of `H`
arises this way. -/
theorem betti0_anti [Finite S] {G H : SimpleGraph S} (h : G ≤ H) : betti0 H ≤ betti0 G := by
  apply Nat.card_le_card_of_surjective (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE h))
  intro C
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨G.connectedComponentMk v, rfl⟩

/-- **`β₀` falls as the threshold falls** (Section 3.2.3: "as the threshold decreases, `β₀`
declines"). The decline is weak: `β₀` never rises. -/
theorem betti0_simGraph_antitone [Finite S] (φ : S → E) {τ τ' : ℝ} (h : τ' ≤ τ) :
    betti0 (simGraph φ τ') ≤ betti0 (simGraph φ τ) :=
  betti0_anti (simGraph_anti φ h)

/-- At `τ ≤ -1` the similarity graph is connected, so `β₀ = 1`. -/
theorem betti0_simGraph_eq_one [Nonempty S] (φ : S → E) {τ : ℝ} (h : τ ≤ -1) :
    betti0 (simGraph φ τ) = 1 := by
  rw [betti0, SimpleGraph.card_connectedComponent_eq_one_iff, simGraph_eq_top φ h]
  exact SimpleGraph.connected_top

/-- **`β₀` does not depend on the labels** (Section 3.2.3, robustness check (i), for `β₀`).
Permuting the states gives an isomorphic similarity graph, with the same number of
components. -/
theorem betti0_simGraph_relabel (φ : S → E) (τ : ℝ) (σ : S ≃ S) :
    betti0 (simGraph (φ ∘ σ) τ) = betti0 (simGraph φ τ) := by
  rw [simGraph_comp_equiv, betti0, betti0]
  exact Nat.card_congr (SimpleGraph.Iso.comap σ _).connectedComponentEquiv

end LeanInterp.CategoricalPhenomenology
