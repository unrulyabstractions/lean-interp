import LeanInterp.CategoricalPhenomenology.CliqueCategory
import LeanInterp.CategoricalPhenomenology.Similarity

/-!
# The inclusion category has the components of the graph (Prentner, Section 3.2.3)

The paper computes `β₀` of the clique complex and reads it on the inclusion category. We prove
that the two counts agree. Two cliques lie in one connected component of the inclusion category,
joined by a zigzag of inclusions, exactly when their vertices lie in one component of the graph.
So the inclusion category has `β₀` connected components.

The idea is short. A clique sits inside one graph component, since its vertices are pairwise
joined. An inclusion keeps that component. Conversely, an edge `{u, v}` gives the zigzag
`{u} ⊆ {u, v} ⊇ {v}`, and a path of edges gives a longer zigzag.

## Main declarations

* `Clique.component`, `Clique.component_eq_of_le`: the graph component of a clique.
* `componentsEquiv`: connected components of the inclusion category correspond to those of the
  graph.
* `card_components_eq_betti0`: the inclusion category has `β₀` components.
* `isConnected_iff_connected`: the inclusion category is connected exactly when `β₀ = 1`.
* `Clique.relabel`: relabeling the vertices gives an isomorphic inclusion category.
-/

namespace LeanInterp.CategoricalPhenomenology

open CategoryTheory

variable {V : Type*} {G : SimpleGraph V}

namespace Clique

/-- The graph component that contains a clique, read off any of its vertices. -/
noncomputable def component (s : Clique G) : G.ConnectedComponent :=
  G.connectedComponentMk s.property.1.choose

/-- Every vertex of a clique lies in the clique's component. Two vertices of a clique are equal
or joined. -/
theorem component_eq_of_mem (s : Clique G) {v : V} (hv : v ∈ s.verts) :
    G.connectedComponentMk v = s.component := by
  rw [component, SimpleGraph.ConnectedComponent.eq]
  by_cases h : v = s.property.1.choose
  · rw [h]
  · exact (s.adj_of_mem hv s.property.1.choose_spec h).reachable

/-- An inclusion of cliques keeps the component. -/
theorem component_eq_of_le {s t : Clique G} (hst : s ≤ t) : s.component = t.component := by
  rw [← t.component_eq_of_mem (hst s.property.1.choose_spec), component]

/-- Cliques joined by a zigzag of inclusions lie in one component. -/
theorem component_eq_of_zigzag {s t : Clique G} (h : Zigzag s t) :
    s.component = t.component := by
  induction h with
  | refl => rfl
  | tail _ hzag ih =>
    rcases hzag with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ih.trans (component_eq_of_le (leOfHom f))
    · exact ih.trans (component_eq_of_le (leOfHom f)).symm

/-- Joined vertices give singletons joined by a zigzag through their edge:
`{u} ⊆ {u, v} ⊇ {v}`. -/
theorem zigzag_singleton_of_adj {u v : V} (h : G.Adj u v) :
    Zigzag (singleton G u) (singleton G v) := by
  classical
  refine Zigzag.of_hom_inv (j₂ := pair h) (homOfLE ?_) (homOfLE ?_)
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v})
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))

/-- Reachable vertices give singletons joined by a zigzag. -/
theorem zigzag_singleton_of_reachable {u v : V} (h : G.Reachable u v) :
    Zigzag (singleton G u) (singleton G v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  exact Relation.ReflTransGen.lift' (singleton G) (fun _ _ hab => zigzag_singleton_of_adj hab)
    u v h

/-- A clique is joined by an inclusion to the singleton of each of its vertices. -/
theorem zigzag_singleton_of_mem (s : Clique G) {v : V} (hv : v ∈ s.verts) :
    Zigzag s (singleton G v) :=
  Zigzag.of_inv (homOfLE (Finset.singleton_subset_iff.mpr hv))

/-- **Cliques are zigzag-joined exactly when they share a graph component.** -/
theorem zigzag_iff_component_eq {s t : Clique G} : Zigzag s t ↔ s.component = t.component := by
  refine ⟨component_eq_of_zigzag, fun h => ?_⟩
  have hreach : G.Reachable s.property.1.choose t.property.1.choose :=
    SimpleGraph.ConnectedComponent.exact h
  exact ((zigzag_singleton_of_mem s s.property.1.choose_spec).trans
    (zigzag_singleton_of_reachable hreach)).trans
    (zigzag_singleton_of_mem t t.property.1.choose_spec).symm

end Clique

/-- **The connected components of the inclusion category are the components of the graph.** -/
noncomputable def componentsEquiv : ConnectedComponents (Clique G) ≃ G.ConnectedComponent :=
  Equiv.ofBijective
    (Quotient.lift Clique.component fun _ _ h => Clique.component_eq_of_zigzag h)
    ⟨fun x y hxy => by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (Clique.zigzag_iff_component_eq.mpr hxy),
    fun C => by
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        exact ⟨Quotient.mk _ (Clique.singleton G v),
          (Clique.component_eq_of_mem _ (Finset.mem_singleton_self v)).symm⟩⟩

/-- **The inclusion category has `β₀` connected components** (Section 3.2.3). Reading `β₀` on
the inclusion category or on the graph gives the same number. -/
theorem card_components_eq_betti0 : Nat.card (ConnectedComponents (Clique G)) = betti0 G :=
  Nat.card_congr componentsEquiv

/-- **The inclusion category is connected exactly when the graph is** (Sections 3.2.3 and
3.2.4). So `β₀ = 1` says that every two cliques are joined by a zigzag of inclusions. Read as a
diagram of simplices in a cocomplete category such as topological spaces, the cliques then glue
to one connected object, the clique complex. That last step is standard and not formalized. -/
theorem isConnected_iff_connected : IsConnected (Clique G) ↔ G.Connected := by
  constructor
  · intro hC
    obtain ⟨s⟩ := hC.is_nonempty
    have : Nonempty V := ⟨s.property.1.choose⟩
    refine { preconnected := fun u v => SimpleGraph.ConnectedComponent.exact ?_ }
    rw [(Clique.singleton G u).component_eq_of_mem (Finset.mem_singleton_self u),
      (Clique.singleton G v).component_eq_of_mem (Finset.mem_singleton_self v)]
    exact Clique.zigzag_iff_component_eq.mp (isPreconnected_zigzag _ _)
  · intro hG
    have : Nonempty V := hG.nonempty
    have : Nonempty (Clique G) := ⟨Clique.singleton G (Classical.arbitrary V)⟩
    refine zigzag_isConnected fun s t => Clique.zigzag_iff_component_eq.mpr ?_
    rw [← s.component_eq_of_mem s.property.1.choose_spec,
      ← t.component_eq_of_mem t.property.1.choose_spec]
    exact SimpleGraph.ConnectedComponent.sound (hG.preconnected _ _)

/-- **Relabeling the vertices gives an isomorphic inclusion category** (Section 3.2.3, robustness
check (i)). A bijection `σ : V ≃ W` carries the cliques of the relabeled graph `G.comap σ` onto the
cliques of `G`, keeping inclusions. Isomorphic categories have isomorphic nerves, so every Betti
number computed from the inclusion category is unchanged by relabeling. -/
def Clique.relabel {W : Type*} (σ : V ≃ W) (G : SimpleGraph W) :
    Clique (G.comap σ) ≃o Clique G where
  toFun s := ⟨s.val.map σ.toEmbedding, s.property.1.map, by
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact s.property.2 ha' hb' fun h => hab (h ▸ rfl)⟩
  invFun t := ⟨t.val.map σ.symm.toEmbedding, t.property.1.map, by
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    simpa [SimpleGraph.comap_adj] using t.property.2 ha' hb' fun h => hab (h ▸ rfl)⟩
  left_inv s := Subtype.ext (by simp [Finset.map_map])
  right_inv t := Subtype.ext (by simp [Finset.map_map])
  map_rel_iff' := Finset.map_subset_map

end LeanInterp.CategoricalPhenomenology
