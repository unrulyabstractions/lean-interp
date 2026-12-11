import LeanInterp.LyapunovThesis.PathComplete

/-!
# Problems, solutions and the conservativeness order

Mattenet, Chapter 9, Sections 9.1 and 9.2 (after Philippe and Jungers, 2019; Debauche, Jungers and
Philippe, 2022).

A **problem** is a switched system together with a **template**: the set of candidate Lyapunov
functions we are allowed to use. A graph **solves** a problem when its nodes can be given
candidates from the template so that every edge respects the Lyapunov condition. The
**representation** `p.rep` of a problem is the graph whose nodes are the candidates, with an edge
`V —i→ W` whenever `W (f i x) ≤ V x` for all `x`. Then "`G` solves `p`" says exactly that there
is a graph morphism from `G` to `p.rep`.

A graph `G` is **less conservative** than `H` for a class `P` of problems (`G ≤_P H` in the
thesis) when every problem of `P` solved by `G` is also solved by `H`. A graph morphism `G → H` lets
us turn a solution of `H` into a solution of `G`, so `H ≤_P G`. Theorem 9.0.2 asks for the converse.
We prove it for the class of all problems (`ghom_iff_conservativeLE_univ`).

Main declarations: `GHom`, `Problem`, `Problem.rep`, `Solvable`, `ConservativeLE`,
`Solvable.of_ghom`, `freeProblem`, `ghom_iff_conservativeLE_univ`.
-/

namespace LyapunovThesis

variable {L : Type} {N M K : Type}

/-- A **graph morphism** `G → H`: a map on nodes that sends every edge to an edge with the same
label (Chapter 9, Definition 9.1.1; "simulation function"). -/
structure GHom (G : LGraph L N) (H : LGraph L M) where
  /-- The map on nodes. -/
  toFun : N → M
  /-- Every edge of `G` goes to an edge of `H` with the same label. -/
  map_edge : ∀ a i b, G.edge a i b → H.edge (toFun a) i (toFun b)

/-- The identity graph morphism. -/
def GHom.id (G : LGraph L N) : GHom G G := ⟨fun a => a, fun _ _ _ h => h⟩

/-- Composition of graph morphisms. -/
def GHom.comp {G : LGraph L N} {H : LGraph L M} {K' : LGraph L K} (g : GHom H K')
    (f : GHom G H) : GHom G K' :=
  ⟨fun a => g.toFun (f.toFun a), fun a i b h => g.map_edge _ i _ (f.map_edge a i b h)⟩

/-- Graph morphisms preserve paths. -/
theorem GHom.path {G : LGraph L N} {H : LGraph L M} (φ : GHom G H) {a c : N} {w : List L}
    (hp : G.Path a w c) : H.Path (φ.toFun a) w (φ.toFun c) := by
  induction hp with
  | nil a => exact .nil _
  | cons h _ ih => exact .cons (φ.map_edge _ _ _ h) ih

/-- A graph morphism preserves path-completeness (Chapter 9, proof of Lemma 9.1.6: "graph
morphisms preserve the language of graphs"). -/
theorem GHom.pathComplete {G : LGraph L N} {H : LGraph L M} (φ : GHom G H)
    (hG : PathComplete G) : PathComplete H := by
  intro w
  obtain ⟨a, c, hp⟩ := hG w
  exact ⟨_, _, φ.path hp⟩

/-- A **problem** (Chapter 9, Definition 9.1.2): a state space, one dynamics per label, and a
template of candidate Lyapunov functions. -/
structure Problem (L : Type) where
  /-- The state space. -/
  X : Type
  /-- The dynamics of each label. -/
  dyn : L → X → X
  /-- The template: the candidate Lyapunov functions we may assign to nodes. -/
  cand : Set (X → ℝ)

/-- The **representation** of a problem (Chapter 9, Definition 9.2.3): nodes are the candidates,
and `V —i→ W` is an edge when `W (f i x) ≤ V x` for all states `x`. -/
def Problem.rep (p : Problem L) : LGraph L p.cand where
  edge V i W := ∀ x, W.val (p.dyn i x) ≤ V.val x

/-- A graph **solves** a problem when it maps to the representation (Chapter 9,
Definition 9.2.4). -/
def Solvable (G : LGraph L N) (p : Problem L) : Prop := Nonempty (GHom G p.rep)

/-- A solution is the same thing as a family of template functions that respects every edge. -/
theorem solvable_iff (G : LGraph L N) (p : Problem L) :
    Solvable G p ↔ ∃ V : N → p.X → ℝ, (∀ a, V a ∈ p.cand) ∧ RespectsEdges G p.dyn V := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨fun a => (φ.toFun a).val, fun a => (φ.toFun a).property,
      fun a i b h => φ.map_edge a i b h⟩
  · rintro ⟨V, hV, hR⟩
    exact ⟨⟨fun a => ⟨V a, hV a⟩, fun a i b h => hR a i b h⟩⟩

/-- **The conservativeness order** (Chapter 9, Definition 9.1.3). `ConservativeLE P G H` is the
thesis's `G ≤_P H`: every problem of the class `P` that `G` solves is also solved by `H`. -/
def ConservativeLE (P : Set (Problem L)) (G : LGraph L N) (H : LGraph L M) : Prop :=
  ∀ p ∈ P, Solvable G p → Solvable H p

/-- The conservativeness order is transitive. -/
theorem ConservativeLE.trans {P : Set (Problem L)} {G : LGraph L N} {H : LGraph L M}
    {K' : LGraph L K} (h₁ : ConservativeLE P G H) (h₂ : ConservativeLE P H K') :
    ConservativeLE P G K' :=
  fun p hp h => h₂ p hp (h₁ p hp h)

/-- **Theorem 9.0.2, first bullet, easy direction.** A graph morphism `G → H` turns a solution of
`H` into a solution of `G`. So `H` is more conservative than `G`, for every class of problems. -/
theorem Solvable.of_ghom {G : LGraph L N} {H : LGraph L M} (φ : GHom G H) {p : Problem L}
    (h : Solvable H p) : Solvable G p := by
  obtain ⟨ψ⟩ := h
  exact ⟨ψ.comp φ⟩

/-- The same statement in the language of the order: a morphism `G → H` gives `H ≤_P G`. -/
theorem ConservativeLE.of_ghom (P : Set (Problem L)) {G : LGraph L N} {H : LGraph L M}
    (φ : GHom G H) : ConservativeLE P H G :=
  fun _ _ h => Solvable.of_ghom φ h

section Free

variable [Finite M]

/-- The **free problem** of a graph `H` on finitely many nodes. The state is a real number for
every node of `H`. The dynamics of label `i` sends `x` to the vector whose entry at `b` is the
smallest `x a` over the nodes `a` with an edge `a —i→ b` (and `0` if there is none). The template
is the set of coordinate functions `x ↦ x a`. -/
noncomputable def freeProblem (H : LGraph L M) : Problem L where
  X := M → ℝ
  dyn i x b := sInf {r | ∃ a, H.edge a i b ∧ x a = r}
  cand := Set.range fun a : M => fun x : M → ℝ => x a

/-- Along an edge `a —i→ b`, the free dynamics of label `i` is at most `x a` at `b`. -/
theorem freeProblem_dyn_le {H : LGraph L M} {a b : M} {i : L} (hab : H.edge a i b)
    (x : M → ℝ) : (freeProblem H).dyn i x b ≤ x a := by
  have hfin : {r | ∃ a', H.edge a' i b ∧ x a' = r}.Finite :=
    (Set.finite_range x).subset fun r ⟨a', _, h⟩ => ⟨a', h⟩
  exact csInf_le hfin.bddBelow ⟨a, hab, rfl⟩

/-- `H` solves its own free problem, by sending each node to its coordinate function. -/
theorem solvable_freeProblem (H : LGraph L M) : Solvable H (freeProblem H) :=
  ⟨⟨fun a => ⟨fun x => x a, a, rfl⟩, fun _ _ _ hab x => freeProblem_dyn_le hab x⟩⟩

open Classical in
/-- The test vector for the node `a`: `-1` at `a` and `1` everywhere else. -/
noncomputable def testVector (a : M) : M → ℝ := fun a' => if a' = a then -1 else 1

omit [Finite M] in
/-- If there is no edge `a —i→ b`, the free dynamics of label `i` sends the test vector of `a` to
a vector that is nonnegative at `b`, while the test vector itself is `-1` at `a`. -/
theorem freeProblem_dyn_testVector_nonneg (H : LGraph L M) {a b : M} {i : L}
    (hnot : ¬ H.edge a i b) : 0 ≤ (freeProblem H).dyn i (testVector a) b := by
  change 0 ≤ sInf {r | ∃ a', H.edge a' i b ∧ testVector a a' = r}
  by_cases hne : {r | ∃ a', H.edge a' i b ∧ testVector a a' = r}.Nonempty
  · refine le_csInf hne ?_
    rintro r ⟨a', ha', rfl⟩
    have : a' ≠ a := fun h => hnot (h ▸ ha')
    simp [testVector, this]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

omit [Finite M] in
/-- Conversely, if the free dynamics of label `i` is below `x a` at `b` for every `x`, then there
is an edge `a —i→ b`. -/
theorem edge_of_freeProblem_le {H : LGraph L M} {a b : M} {i : L}
    (h : ∀ x, (freeProblem H).dyn i x b ≤ x a) : H.edge a i b := by
  by_contra hnot
  have h0 := freeProblem_dyn_testVector_nonneg H hnot
  have h1 : testVector a a = -1 := by simp [testVector]
  have := h (testVector a)
  linarith

/-- **Theorem 9.0.2, first bullet, for the class of all problems.** A graph `G` has a graph
morphism to a finite graph `H` exactly when every problem solved by `H` is solved by `G`.

The hard direction takes the free problem of `H`. A solution of it on `G` picks a coordinate for
every node of `G`, and a test vector shows that an edge of `G` can only land on an edge of `H`.
The thesis states the result for linear systems and a given template; this is the statement for
arbitrary systems and templates. -/
theorem ghom_iff_conservativeLE_univ (G : LGraph L N) (H : LGraph L M) :
    Nonempty (GHom G H) ↔ ConservativeLE Set.univ H G := by
  constructor
  · rintro ⟨φ⟩
    exact ConservativeLE.of_ghom _ φ
  · intro hle
    obtain ⟨ψ⟩ := hle _ (Set.mem_univ _) (solvable_freeProblem H)
    choose φ hφ using fun g => (ψ.toFun g).property
    refine ⟨⟨φ, fun g i g' hgg' => edge_of_freeProblem_le fun x => ?_⟩⟩
    have hx := ψ.map_edge g i g' hgg' x
    rw [← hφ g, ← hφ g'] at hx
    exact hx

end Free

end LyapunovThesis
