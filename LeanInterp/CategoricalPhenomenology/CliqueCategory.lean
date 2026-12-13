import Mathlib

/-!
# The inclusion category of cliques (Prentner, Sections 3.2.3 and 3.2.4)

A **clique** of a graph is a set of vertices that are pairwise joined. The paper's
**inclusion-category** has the nonempty cliques as objects and the inclusions as morphisms. It is
a partial order, so it is a category with at most one morphism between two objects. Every subset
of a clique is a clique, so the nonempty cliques form a simplicial complex, the **clique
complex**.

If `G ≤ H`, every clique of `G` is a clique of `H`. This gives the paper's inclusion functor
`F_inc : C_high → C_low` of Eq. 3.2. The inclusions compose, so the thresholds give a
filtration.

We test three further claims against these definitions.

* Eq. 3.2 also names a functor `F_res : C_low → C_high`, "restricting to the subcategory". No
  functor `C_low → C_high` fixes the cliques of `C_high` once the lower threshold joins two
  vertices that the higher one keeps apart (`no_restriction_functor`).
* The colimit of the whole inclusion category, the "minimal unifying object through which all
  clique-inclusions factor", exists exactly when the graph is complete
  (`hasColimit_id_iff_eq_top`). Inside the category, connectedness (`β₀ = 1`) is not enough.
* The category at one threshold is **filtered** in the sense of the nLab page the paper cites
  only when the graph is complete (`isFiltered_iff_eq_top`).

Both statements are about one category per threshold. `TotalCategory.lean` treats the other
readings: the total category of all thresholds, and a colimit taken outside the category.

## Main declarations

* `Clique`, `Clique.singleton`, `Clique.pair`: the objects of the inclusion category.
* `isClique_of_subset`: faces of cliques are cliques.
* `inclusionFunctor`, `inclusionFunctor_id`, `inclusionFunctor_comp`: Eq. 3.2's `F_inc`.
* `no_restriction_functor`: no retraction `F_res` exists.
* `exists_top_iff_eq_top`, `hasColimit_id_iff_eq_top`, `isFiltered_iff_eq_top`.
* `isMax_singleton`, `not_isMax_singleton`: maximal cliques need not stay maximal.
-/

namespace LeanInterp.CategoricalPhenomenology

open CategoryTheory Limits

variable {V : Type*}

/-- Every subset of a clique is a clique: the cliques form a simplicial complex. -/
theorem isClique_of_subset {G : SimpleGraph V} {s t : Finset V} (hts : t ⊆ s)
    (hs : G.IsClique (s : Set V)) : G.IsClique (t : Set V) :=
  hs.subset (Finset.coe_subset.mpr hts)

/-- The objects of the **inclusion-category** of a graph (Section 3.2.3): its nonempty finite
cliques, ordered by inclusion. -/
def Clique (G : SimpleGraph V) : Type _ :=
  {s : Finset V // s.Nonempty ∧ G.IsClique (s : Set V)}

namespace Clique

variable {G H : SimpleGraph V}

/-- Cliques are ordered by inclusion of their vertex sets. This order is the inclusion category:
a morphism `s ⟶ t` exists, and is unique, exactly when `s ⊆ t`. -/
instance : PartialOrder (Clique G) :=
  inferInstanceAs (PartialOrder {s : Finset V // s.Nonempty ∧ G.IsClique (s : Set V)})

/-- The vertex set of a clique. -/
def verts (s : Clique G) : Finset V := s.val

/-- One clique lies below another exactly when its vertex set is contained in the other's. -/
theorem le_iff {s t : Clique G} : s ≤ t ↔ s.verts ⊆ t.verts :=
  Iff.rfl

/-- The vertices of a clique are pairwise joined. -/
theorem adj_of_mem (s : Clique G) {a b : V} (ha : a ∈ s.verts) (hb : b ∈ s.verts) (hab : a ≠ b) :
    G.Adj a b :=
  s.property.2 ha hb hab

/-- A single vertex is a clique. -/
def singleton (G : SimpleGraph V) (a : V) : Clique G :=
  ⟨{a}, Finset.singleton_nonempty a, by simp⟩

/-- Two joined vertices form a clique. -/
def pair [DecidableEq V] {a b : V} (h : G.Adj a b) : Clique G :=
  ⟨{a, b}, Finset.insert_nonempty a {b}, by
    rw [Finset.coe_pair]
    exact SimpleGraph.isClique_pair.mpr fun _ => h⟩

/-- A clique of `G` is a clique of every larger graph `H`. -/
def map (h : G ≤ H) (s : Clique G) : Clique H :=
  ⟨s.val, s.property.1, s.property.2.mono h⟩

end Clique

section Inclusion

variable {G H K : SimpleGraph V}

/-- The **inclusion functor** `F_inc` of Eq. 3.2. When `G ≤ H`, as for a high and a lower
threshold, every clique of `G` is a clique of `H`, and inclusions stay inclusions. -/
def inclusionFunctor (h : G ≤ H) : Clique G ⥤ Clique H :=
  Monotone.functor (f := Clique.map h) fun _ _ hst => hst

/-- The inclusion functor keeps the vertex set of each clique. -/
theorem inclusionFunctor_obj_verts (h : G ≤ H) (s : Clique G) :
    ((inclusionFunctor h).obj s).verts = s.verts :=
  rfl

/-- The inclusion functor reflects inclusions: it is full. -/
instance (h : G ≤ H) : (inclusionFunctor h).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩

/-- The inclusion functor is faithful, as every functor between partial orders is. -/
instance (h : G ≤ H) : (inclusionFunctor h).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The inclusion functor is injective on objects. -/
theorem inclusionFunctor_obj_injective (h : G ≤ H) :
    Function.Injective (inclusionFunctor h).obj :=
  fun _ _ hst => Subtype.ext (congrArg Subtype.val hst :)

/-- **Functoriality in the threshold, identities.** Including a graph's cliques into its own
cliques is the identity functor. -/
theorem inclusionFunctor_id : inclusionFunctor (le_refl G) = 𝟭 (Clique G) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- **Functoriality in the threshold, composites.** Including along `G ≤ H` and then `H ≤ K` is
including along `G ≤ K`. So the thresholds give a filtration of categories. -/
theorem inclusionFunctor_comp (h₁ : G ≤ H) (h₂ : H ≤ K) :
    inclusionFunctor h₁ ⋙ inclusionFunctor h₂ = inclusionFunctor (h₁.trans h₂) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- **No restriction functor `F_res : C_low → C_high`** (Eq. 3.2). Suppose the lower threshold
`H` joins two vertices `a` and `b` that the higher threshold `G` keeps apart. Then no functor from
the cliques of `H` to the cliques of `G` sends each clique of `G` to itself. Such a functor `R`
would send `{a, b}` to a clique of `G` above `R {a} = {a}` and `R {b} = {b}`, so `a` and `b` would
be joined in `G`. -/
theorem no_restriction_functor (h : G ≤ H) {a b : V} (hH : H.Adj a b) (hG : ¬ G.Adj a b) :
    ¬ ∃ R : Clique H ⥤ Clique G, ∀ s, R.obj ((inclusionFunctor h).obj s) = s := by
  classical
  rintro ⟨R, hR⟩
  let ab := Clique.pair hH
  have hmem (v : V) (hv : v ∈ ab.verts) : v ∈ (R.obj ab).verts := by
    have hle : (inclusionFunctor h).obj (Clique.singleton G v) ≤ ab :=
      Finset.singleton_subset_iff.mpr hv
    have hR' := leOfHom (R.map (homOfLE hle))
    rw [hR] at hR'
    exact Finset.singleton_subset_iff.mp hR'
  exact hG ((R.obj ab).adj_of_mem (hmem a (by simp [ab, Clique.pair, Clique.verts]))
    (hmem b (by simp [ab, Clique.pair, Clique.verts])) hH.ne)

end Inclusion

section Unification

variable {G : SimpleGraph V}

/-- **A clique containing every clique exists exactly when the graph is complete.** On a
nonempty finite vertex set, the whole vertex set is then such a clique. Conversely, if a clique
`t` contains every clique, it contains every vertex, so every two vertices are joined. -/
theorem exists_top_iff_eq_top [Finite V] [Nonempty V] :
    (∃ t : Clique G, ∀ s, s ≤ t) ↔ G = ⊤ := by
  cases nonempty_fintype V
  constructor
  · rintro ⟨t, ht⟩
    ext a b
    simp only [SimpleGraph.top_adj]
    refine ⟨SimpleGraph.Adj.ne, fun hab => t.adj_of_mem ?_ ?_ hab⟩ <;>
      exact Finset.singleton_subset_iff.mp (ht (Clique.singleton G _))
  · rintro rfl
    exact ⟨⟨Finset.univ, Finset.univ_nonempty, by simp⟩,
      fun s => Finset.subset_univ s.verts⟩

/-- In a partial order, the identity diagram has a colimit exactly when there is a top element.
The colimit is that element, and every object maps to it. -/
theorem hasColimit_id_iff_exists_top :
    HasColimit (𝟭 (Clique G)) ↔ ∃ t : Clique G, ∀ s, s ≤ t := by
  constructor
  · intro _
    exact ⟨colimit (𝟭 (Clique G)), fun s => leOfHom (colimit.ι (𝟭 (Clique G)) s)⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨{ cocone := { pt := t, ι := { app := fun s => homOfLE (ht s) } }
              isColimit := { desc := fun c => c.ι.app t } }⟩⟩

/-- **The colimit of the inclusion category exists exactly when the graph is complete**
(Section 3.2.4). The paper calls this colimit the "minimal unifying object through which all
clique-inclusions factor". Taken inside the inclusion category, it exists only when one clique
contains all vertices. The paper marks it by `β₀` reaching `1`, which says that the category is
connected (`isConnected_iff_connected`). -/
theorem hasColimit_id_iff_eq_top [Finite V] [Nonempty V] :
    HasColimit (𝟭 (Clique G)) ↔ G = ⊤ :=
  hasColimit_id_iff_exists_top.trans exists_top_iff_eq_top

/-- **The inclusion category at one threshold is filtered exactly when the graph is complete.**
The paper says the threshold-parameterized cliques form "a filtered category" and cites the nLab
page of that name. There, filtered means that every two objects map to a common object. The
singletons `{a}` and `{b}` have a common clique above them only when `a` and `b` are joined. The
total category of all thresholds is filtered for every embedding (`ThresholdClique.isFiltered`). -/
theorem isFiltered_iff_eq_top [Finite V] [Nonempty V] :
    IsFiltered (Clique G) ↔ G = ⊤ := by
  constructor
  · intro _
    ext a b
    simp only [SimpleGraph.top_adj]
    refine ⟨SimpleGraph.Adj.ne, fun hab => ?_⟩
    obtain ⟨c, fa, fb, -⟩ :=
      IsFilteredOrEmpty.cocone_objs (Clique.singleton G a) (Clique.singleton G b)
    exact c.adj_of_mem (Finset.singleton_subset_iff.mp (leOfHom fa))
      (Finset.singleton_subset_iff.mp (leOfHom fb)) hab
  · intro hG
    obtain ⟨t, ht⟩ := exists_top_iff_eq_top.mpr hG
    exact IsFiltered.of_isTerminal _
      (IsTerminal.ofUniqueHom (fun s => homOfLE (ht s)) fun _ _ => Subsingleton.elim _ _)

/-- A vertex with no neighbours is a maximal clique on its own. -/
theorem isMax_singleton {a : V} (ha : ∀ b, ¬ G.Adj a b) : IsMax (Clique.singleton G a) := by
  intro t hle b hb
  have hat : a ∈ t.verts := Finset.singleton_subset_iff.mp hle
  by_contra hba
  exact ha b (t.adj_of_mem hat hb (Ne.symm (by simpa [Clique.singleton, Clique.verts] using hba)))

/-- A vertex with a neighbour is not a maximal clique on its own. So the inclusion functor need
not send maximal cliques to maximal cliques: a vertex isolated at the higher threshold may gain a
neighbour at the lower one. -/
theorem not_isMax_singleton {a b : V} (hab : G.Adj a b) :
    ¬ IsMax (Clique.singleton G a) := by
  classical
  intro hmax
  have hle : Clique.singleton G a ≤ Clique.pair hab :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})
  have hb : b ∈ (Clique.singleton G a).verts :=
    hmax hle (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  exact hab.ne (Finset.mem_singleton.mp hb).symm

end Unification

end LeanInterp.CategoricalPhenomenology
