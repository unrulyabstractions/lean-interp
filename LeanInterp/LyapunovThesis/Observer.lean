import LeanInterp.LyapunovThesis.PathComplete

/-!
# The observer graph of a path-complete graph

Mattenet, Chapter 9, Theorem 9.0.1, third bullet (after Philippe et al., 2019, Definition III.5).

A path-complete graph need not be complete. Its **observer graph** repairs this by the subset
construction of automata theory. A node of the observer graph is the set `reach w` of nodes that
the word `w` can reach. An edge `q —i→ q'` says that `q'` is exactly the set of nodes one `i`-edge
away from `q`. The observer graph is complete, and the pointwise maximum of a PCLF over a node
`q` is again a PCLF.

Main declarations: `LGraph.observer`, `observer_complete`, `RespectsEdges.observer`.
-/

namespace LyapunovThesis

variable {L : Type*} {N : Type*} {X : Type*}

/-- The set of nodes reached by some path labelled `w`. -/
def LGraph.reach (G : LGraph L N) (w : List L) : Set N := {c | ∃ a, G.Path a w c}

/-- The set of nodes one `i`-edge away from some node of `q`. -/
def LGraph.post (G : LGraph L N) (i : L) (q : Set N) : Set N := {b | ∃ a ∈ q, G.edge a i b}

/-- Appending one edge to a path. -/
theorem LGraph.Path.snoc {G : LGraph L N} {a b c : N} {w : List L} {i : L}
    (hp : G.Path a w b) (he : G.edge b i c) : G.Path a (w ++ [i]) c := by
  induction hp with
  | nil a => exact .cons he (.nil c)
  | cons h _ ih => exact .cons h (ih he)

/-- A path labelled `w ++ [i]` is a path labelled `w` followed by one `i`-edge. -/
theorem LGraph.Path.unsnoc {G : LGraph L N} {a c : N} {w : List L} {i : L}
    (hp : G.Path a (w ++ [i]) c) : ∃ b, G.Path a w b ∧ G.edge b i c := by
  induction w generalizing a with
  | nil =>
    cases hp with
    | cons h hrest => cases hrest; exact ⟨a, .nil a, h⟩
  | cons j w ih =>
    cases hp with
    | cons h hrest =>
      obtain ⟨b, hb, hbc⟩ := ih hrest
      exact ⟨b, .cons h hb, hbc⟩

/-- The nodes reached by `w ++ [i]` are the nodes one `i`-edge away from those reached by `w`. -/
theorem LGraph.reach_snoc (G : LGraph L N) (w : List L) (i : L) :
    G.reach (w ++ [i]) = G.post i (G.reach w) := by
  ext c
  constructor
  · rintro ⟨a, hp⟩
    obtain ⟨b, hb, hbc⟩ := hp.unsnoc
    exact ⟨b, ⟨a, hb⟩, hbc⟩
  · rintro ⟨b, ⟨a, hab⟩, hbc⟩
    exact ⟨a, hab.snoc hbc⟩

/-- In a path-complete graph every set `reach w` is nonempty. -/
theorem PathComplete.reach_nonempty {G : LGraph L N} (hG : PathComplete G) (w : List L) :
    (G.reach w).Nonempty := by
  obtain ⟨a, c, hp⟩ := hG w
  exact ⟨c, a, hp⟩

/-- A node of the observer graph: a set of nodes of `G` of the form `reach w`. -/
def ObsNode (G : LGraph L N) : Type _ := {q : Set N // ∃ w, q = G.reach w}

/-- The observer graph of a graph on finitely many nodes has finitely many nodes. -/
instance [Finite N] (G : LGraph L N) : Finite (ObsNode G) :=
  inferInstanceAs (Finite {q : Set N // ∃ w, q = G.reach w})

/-- **The observer graph** (Chapter 9, Theorem 9.0.1). There is an edge `q —i→ q'` when `q'` is
the set of nodes one `i`-edge away from `q`. -/
def LGraph.observer (G : LGraph L N) : LGraph L (ObsNode G) where
  edge q i q' := q'.val = G.post i q.val

/-- **The observer graph is complete**: every node `reach w` has the `i`-edge to
`reach (w ++ [i])`. -/
theorem observer_complete (G : LGraph L N) : Complete G.observer := by
  rintro ⟨q, w, rfl⟩ i
  exact ⟨⟨G.reach (w ++ [i]), w ++ [i], rfl⟩, G.reach_snoc w i⟩

/-- Every node of the observer graph of a path-complete graph is nonempty. -/
theorem ObsNode.nonempty {G : LGraph L N} (hG : PathComplete G) (q : ObsNode G) :
    q.val.Nonempty := by
  obtain ⟨q, w, rfl⟩ := q
  exact hG.reach_nonempty w

/-- The observer function of node `q`: the maximum of the node functions over the members of `q`. -/
noncomputable def observerFamily (V : N → X → ℝ) {G : LGraph L N} (q : ObsNode G) (x : X) : ℝ :=
  ⨆ a : q.val, V a x

/-- **Theorem 9.0.1, third bullet.** Let `G` be path-complete on finitely many nodes and let `V`
respect its edges. Then the maxima `observerFamily V q` respect the edges of the observer graph,
which is complete. So a PCLF on any path-complete graph yields a PCLF on a complete graph, whose
pointwise minimum is a common Lyapunov function. -/
theorem RespectsEdges.observer [Finite N] {G : LGraph L N} {f : L → X → X} {V : N → X → ℝ}
    (hV : RespectsEdges G f V) (hG : PathComplete G) :
    RespectsEdges G.observer f (observerFamily V) := by
  rintro q i q' (hq' : q'.val = G.post i q.val) x
  have hne : Nonempty q'.val := (ObsNode.nonempty hG q').to_subtype
  have hbdd : ∀ (p : ObsNode G) (y : X), BddAbove (Set.range fun a : p.val => V a y) :=
    fun p y => (Set.finite_range _).bddAbove
  refine ciSup_le fun b => ?_
  obtain ⟨a, ha, hab⟩ : (b : N) ∈ G.post i q.val := hq' ▸ b.property
  exact (hV a i b hab x).trans (le_ciSup (hbdd q x) ⟨a, ha⟩)

end LyapunovThesis
