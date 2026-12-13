import LeanInterp.CategoricalPhenomenology.CliqueCategory

/-!
# The nerve of the inclusion category (Prentner, Appendix A)

Appendix A says that "the nerve of the inclusion-category is (isomorphic to) the clique complex".
The nerve of a category has one vertex for each object. The inclusion category has one object for
each nonempty clique. The clique complex has one vertex for each vertex of the graph. As soon as
the graph has an edge, there are more cliques than vertices, so the nerve has more vertices than
the clique complex, and the two cannot be isomorphic (`nerve_vertices_gt`).

The nerve of the inclusion category is the **barycentric subdivision** of the clique complex. For a
single edge it has three vertices and two edges, where the clique complex has two vertices and one
edge. The two spaces are homeomorphic, so the Betti numbers that the paper computes agree. We do
not formalize the homeomorphism. For `β₀` the agreement is proved in `Components.lean`.

## Main declarations

* `nerve_vertices_eq`: the nerve has one vertex per nonempty clique.
* `card_vertices_lt_card_cliques`: a graph with an edge has more cliques than vertices.
* `nerve_vertices_gt`: so the nerve has more vertices than the clique complex.
* `cliqueFaces`, `cliqueChains`, `single_edge_faces_chains`: `3` faces against `5` simplices.
* `EulerCharacteristicSubdivision`: open, the two Euler characteristics agree.
-/

namespace LeanInterp.CategoricalPhenomenology

open CategoryTheory Opposite

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices of the nerve of the inclusion category are its objects, the nonempty
cliques. -/
theorem nerve_vertices_eq :
    Nat.card ((nerve (Clique G)).obj (op (SimplexCategory.mk 0))) = Nat.card (Clique G) :=
  Nat.card_congr nerveEquiv

/-- A vertex is its own clique, and different vertices give different singletons. -/
theorem singleton_injective : Function.Injective (Clique.singleton G) := fun _ _ h =>
  Finset.singleton_injective (congrArg Clique.verts h)

/-- **A graph with an edge has more nonempty cliques than vertices.** The singletons give one
clique per vertex, and the edge gives one more. -/
theorem card_vertices_lt_card_cliques [Finite V] {a b : V} (hab : G.Adj a b) :
    Nat.card V < Nat.card (Clique G) := by
  classical
  cases nonempty_fintype V
  have : Finite (Clique G) := Subtype.finite
  cases nonempty_fintype (Clique G)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective _ singleton_injective fun hs => ?_
  obtain ⟨v, hv⟩ := hs (Clique.pair hab)
  have hcard := congrArg (fun s : Clique G => s.verts.card) hv
  simp only [Clique.singleton, Clique.pair, Clique.verts, Finset.card_singleton,
    Finset.card_pair hab.ne] at hcard
  exact absurd hcard (by decide)

/-- **Finding: the nerve is not the clique complex** (Appendix A). If the graph has an edge, the
nerve of the inclusion category has more vertices than the clique complex, whose vertices are the
vertices of the graph. A simplicial isomorphism would match the vertices one to one. -/
theorem nerve_vertices_gt [Finite V] {a b : V} (hab : G.Adj a b) :
    Nat.card V < Nat.card ((nerve (Clique G)).obj (op (SimplexCategory.mk 0))) := by
  rw [nerve_vertices_eq]
  exact card_vertices_lt_card_cliques hab

/-- For the single edge on two vertices, the nerve has `3` vertices and the clique complex `2`. -/
theorem nerve_vertices_single_edge :
    Nat.card ((nerve (Clique (⊤ : SimpleGraph (Fin 2)))).obj (op (SimplexCategory.mk 0))) = 3 := by
  classical
  rw [nerve_vertices_eq]
  have e : Clique (⊤ : SimpleGraph (Fin 2)) ≃ {s : Finset (Fin 2) // s.Nonempty} :=
    { toFun := fun s => ⟨s.val, s.property.1⟩
      invFun := fun s => ⟨s.val, s.property, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

section Euler

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The faces of the clique complex: the nonempty cliques, as a finite set. -/
def cliqueFaces : Finset (Finset V) :=
  Finset.univ.filter fun s => s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b

/-- The nondegenerate simplices of the nerve of the inclusion category: the nonempty chains of
cliques, where every two cliques of the chain are nested. -/
def cliqueChains : Finset (Finset (Finset V)) :=
  (cliqueFaces G).powerset.filter fun c => c.Nonempty ∧ ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s

/-- The Euler characteristic of the clique complex: faces with `k` vertices count `(-1)^(k-1)`. -/
def eulerClique : ℤ := ∑ s ∈ cliqueFaces G, (-1) ^ (s.card - 1)

/-- The Euler characteristic of the nerve: chains of `k` cliques count `(-1)^(k-1)`. -/
def eulerNerve : ℤ := ∑ c ∈ cliqueChains G, (-1) ^ (c.card - 1)

/-- **Open: the nerve and the clique complex have the same Euler characteristic.** The nerve is
the barycentric subdivision of the clique complex, so the alternating sums of their Betti numbers
agree. We state the combinatorial form for every finite graph and prove it only on examples. -/
def EulerCharacteristicSubdivision : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], eulerClique G = eulerNerve G

end Euler

/-- For a single edge, the clique complex has `3` faces (two vertices and the edge) and the nerve
has `5` simplices (three vertices and two edges). Both Euler characteristics are `1`. -/
theorem single_edge_faces_chains :
    (cliqueFaces (⊤ : SimpleGraph (Fin 2))).card = 3 ∧
      (cliqueChains (⊤ : SimpleGraph (Fin 2))).card = 5 ∧
      eulerClique (⊤ : SimpleGraph (Fin 2)) = 1 ∧ eulerNerve (⊤ : SimpleGraph (Fin 2)) = 1 := by
  decide

/-- For a filled triangle, both Euler characteristics are `1`, so the open statement holds
there. -/
theorem triangle_euler :
    eulerClique (⊤ : SimpleGraph (Fin 3)) = 1 ∧ eulerNerve (⊤ : SimpleGraph (Fin 3)) = 1 := by
  decide

end LeanInterp.CategoricalPhenomenology
