import Mathlib

/-!
# Path-complete Lyapunov functions: definitions

Mattenet, *Lyapunov theory done categorically* (PhD thesis, UCLouvain 2026), Chapter 9
(introduction and Section 9.1).

A **switched system** has one state space `X` and one dynamics `f i : X → X` for every label
`i`. At each step an outside signal picks a label. A **labelled graph** has nodes and edges
`a —i→ b`. To each node we attach a candidate Lyapunov function `V a : X → ℝ`. An edge
`a —i→ b` is **respected** when the function may only go down along the move:
`V b (f i x) ≤ V a x` for all `x`. A family `V` that respects every edge is a **path-complete
Lyapunov function (PCLF)** when the graph is path-complete: every finite word of labels is the
label sequence of some path in the graph.

Main declarations.
* `LGraph`, `LGraph.Path`, `PathComplete`, `Complete`, `CoComplete`: the graphs (Chapter 9, p. 148).
* `run`: the state after a finite word of switching labels.
* `RespectsEdges`: the Lyapunov condition on every edge (Chapter 9, p. 148).
* `RespectsEdges.path_le`: along a path the candidate function never increases.
-/

namespace LyapunovThesis

universe u v w

/-- A labelled directed graph: nodes `N`, edge labels `L`, and `edge a i b` meaning there is an
edge from `a` to `b` with label `i`. (Chapter 9, Definition 9.1.1.) -/
structure LGraph (L : Type u) (N : Type v) where
  /-- `edge a i b` holds when there is an edge `a —i→ b`. -/
  edge : N → L → N → Prop

variable {L : Type u} {N : Type v} {X : Type w}

/-- `G.Path a w c` holds when the word `w` labels a path from `a` to `c`: the labels are read in
order, one edge per label. -/
inductive LGraph.Path (G : LGraph L N) : N → List L → N → Prop
  /-- The empty word labels the empty path. -/
  | nil (a : N) : G.Path a [] a
  /-- An edge `a —i→ b` followed by a path `b —w→ c` is a path `a —(i :: w)→ c`. -/
  | cons {a b c : N} {i : L} {w : List L} :
      G.edge a i b → G.Path b w c → G.Path a (i :: w) c

/-- A graph is **path-complete** when every finite word of labels labels some path, from some
node to some node (Chapter 9, p. 148: "the language it generates is the free language"). -/
def PathComplete (G : LGraph L N) : Prop := ∀ w : List L, ∃ a c, G.Path a w c

/-- A graph is **complete** when every node has an outgoing edge with every label. -/
def Complete (G : LGraph L N) : Prop := ∀ a i, ∃ b, G.edge a i b

/-- A graph is **co-complete** when every node has an incoming edge with every label. -/
def CoComplete (G : LGraph L N) : Prop := ∀ b i, ∃ a, G.edge a i b

/-- The state reached from `x` by applying the dynamics of the labels of `w`, first label first. -/
def run (f : L → X → X) : List L → X → X
  | [], x => x
  | i :: w, x => run f w (f i x)

/-- The family `V` of candidate Lyapunov functions **respects every edge** of `G`: whenever
`a —i→ b`, the value of `V b` after one step of `f i` is at most the value of `V a` before it.
This is the "Lyapunov condition" of Chapter 9, p. 148, and a solution `G → [(F, V)]` of
Definition 9.1.2 once the candidates are in the template. -/
def RespectsEdges (G : LGraph L N) (f : L → X → X) (V : N → X → ℝ) : Prop :=
  ∀ a i b, G.edge a i b → ∀ x, V b (f i x) ≤ V a x

/-- **Along a path the candidate function never increases.** If `V` respects every edge and the
word `w` labels a path `a → c`, then `V c (run w x) ≤ V a x`. -/
theorem RespectsEdges.path_le {G : LGraph L N} {f : L → X → X} {V : N → X → ℝ}
    (hV : RespectsEdges G f V) {a c : N} {w : List L} (hp : G.Path a w c) (x : X) :
    V c (run f w x) ≤ V a x := by
  induction hp generalizing x with
  | nil a => exact le_rfl
  | cons hedge _ ih => exact (ih (f _ x)).trans (hV _ _ _ hedge x)

/-- A complete graph over a nonempty node type is path-complete: follow outgoing edges. -/
theorem Complete.pathComplete [Nonempty N] {G : LGraph L N} (h : Complete G) :
    PathComplete G := by
  have key : ∀ (w : List L) (a : N), ∃ c, G.Path a w c := by
    intro w
    induction w with
    | nil => exact fun a => ⟨a, .nil a⟩
    | cons i w ih =>
      intro a
      obtain ⟨b, hb⟩ := h a i
      obtain ⟨c, hc⟩ := ih b
      exact ⟨c, .cons hb hc⟩
  intro w
  obtain ⟨a⟩ := ‹Nonempty N›
  obtain ⟨c, hc⟩ := key w a
  exact ⟨a, c, hc⟩

/-- A co-complete graph over a nonempty node type is path-complete: follow incoming edges
backwards from any node. -/
theorem CoComplete.pathComplete [Nonempty N] {G : LGraph L N} (h : CoComplete G) :
    PathComplete G := by
  have key : ∀ (w : List L) (c : N), ∃ a, G.Path a w c := by
    intro w c
    induction w with
    | nil => exact ⟨c, .nil c⟩
    | cons i w ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨a, ha⟩ := h b i
      exact ⟨a, .cons ha hb⟩
  intro w
  obtain ⟨c⟩ := ‹Nonempty N›
  obtain ⟨a, ha⟩ := key w c
  exact ⟨a, c, ha⟩

end LyapunovThesis
