import LeanInterp.LyapunovThesis.MinLift

/-!
# Extremal lifts and the key lemma

Mattenet, Chapter 9, Sections 9.1 to 9.3 (Definitions 9.1.4, 9.1.5, 9.2.6, Lemma 9.1.6,
Theorem 9.2.8, Corollaries 9.1.7, 9.3.4).

A **lift** `L` sends a graph to a graph, and a **valid lift** keeps path-completeness and is no
more conservative than the graph it starts from. The thesis shows that the lifts used in practice
are **extremal lifts**: right adjoints, in the order of graphs, of the inclusion into the
conservativeness order. Concretely, an extremal lift `L` for a class `P` of problems satisfies

  `G → L H` if and only if `H ≤_P G`.

We state this as a structure `ExtremalLift P`. A **key lemma** gives, for every graph `H`, a
smallest problem `U H` in `P` that `H` solves, with every solution of `H` in `P` factoring through
it. Theorem 9.2.8 says that a key lemma yields an extremal lift, namely the representation of `U H`.

Main declarations: `ExtremalLift`, `KeyLemma`, `KeyLemma.extremalLift`,
`ExtremalLift.conservativeLE_lift`, `ExtremalLift.pathComplete_lift`,
`ExtremalLift.orderEquiv_lift_lift`, `ExtremalLift.orderEquiv_unique`, `minLiftExtremal`,
`identityExtremal`, `freeKeyLemma`.
-/

namespace LyapunovThesis

variable {L : Type} {N M : Type}

/-- **An extremal lift for the class `P`** (Chapter 9, Definition 9.1.4). It sends each graph `H`
to a graph `lift H`, and a graph `G` maps to `lift H` exactly when every problem of `P` that `H`
solves is solved by `G`. Only graphs on finitely many nodes are asked for, as in the thesis. -/
structure ExtremalLift (P : Set (Problem L)) where
  /-- The node type of the lifted graph. -/
  Node : ∀ {M : Type}, LGraph L M → Type
  /-- The lifted graph. -/
  lift : ∀ {M : Type} (H : LGraph L M), LGraph L (Node H)
  /-- The adjunction: `G → L H` if and only if `H ≤_P G`. -/
  adj : ∀ {N M : Type} [Finite M] (G : LGraph L N) (H : LGraph L M),
    Nonempty (GHom G (lift H)) ↔ ConservativeLE P H G

/-- **A key lemma for the class `P`** (Chapter 9, Definition 9.2.6, with the existence part of
the universal arrow). For every graph `H` there is a problem `prob H` in `P`, solved by `H`
through `unit H`, such that every solution of `H` for a problem of `P` extends along `unit H`. -/
structure KeyLemma (P : Set (Problem L)) where
  /-- The universal problem of a graph. -/
  prob : ∀ {M : Type}, LGraph L M → Problem L
  /-- The universal problem lies in the class. -/
  mem : ∀ {M : Type} (H : LGraph L M), prob H ∈ P
  /-- The graph solves its universal problem. -/
  unit : ∀ {M : Type} [Finite M] (H : LGraph L M), GHom H (prob H).rep
  /-- Every solution of `H` in `P` is the universal one followed by a morphism of
  representations. -/
  extend : ∀ {M : Type} [Finite M] (H : LGraph L M) (p : Problem L), p ∈ P → (s : GHom H p.rep) →
    ∃ h : GHom (prob H).rep p.rep, ∀ a, h.toFun ((unit H).toFun a) = s.toFun a

/-- **Theorem 9.2.8.** A key lemma yields an extremal lift: the representation of the universal
problem. -/
def KeyLemma.extremalLift {P : Set (Problem L)} (K : KeyLemma P) : ExtremalLift P where
  Node H := (K.prob H).cand
  lift H := (K.prob H).rep
  adj G H := by
    constructor
    · rintro ⟨φ⟩ p hp hH
      obtain ⟨s⟩ := hH
      obtain ⟨h, -⟩ := K.extend H p hp s
      exact ⟨h.comp φ⟩
    · intro hle
      obtain ⟨ψ⟩ := hle _ (K.mem H) ⟨K.unit H⟩
      exact ⟨ψ⟩

namespace ExtremalLift

variable {P : Set (Problem L)} (E : ExtremalLift P)

/-- **A graph maps to its lift** (Chapter 9, Lemma 9.1.6, the unit of the adjunction). -/
theorem exists_ghom_lift [Finite M] (H : LGraph L M) : Nonempty (GHom H (E.lift H)) :=
  (E.adj H H).2 fun _ _ h => h

/-- **The lift is less conservative than the graph** (Chapter 9, Definition 9.1.5, first
condition; the counit of the adjunction). In the thesis's notation, `H ≤_P L H`. -/
theorem conservativeLE_lift [Finite M] (H : LGraph L M) : ConservativeLE P H (E.lift H) :=
  (E.adj (E.lift H) H).1 ⟨GHom.id _⟩

/-- **The lift keeps path-completeness** (Chapter 9, Definition 9.1.5, second condition). With
`conservativeLE_lift`, this makes an extremal lift a valid lift (Lemma 9.1.6, first half). -/
theorem pathComplete_lift [Finite M] {H : LGraph L M} (hH : PathComplete H) :
    PathComplete (E.lift H) := by
  obtain ⟨φ⟩ := E.exists_ghom_lift H
  exact φ.pathComplete hH

/-- Two graphs are **order-equivalent** when there are graph morphisms both ways
(Chapter 9, Definition 9.3.2). -/
def OrderEquiv (G : LGraph L N) (H : LGraph L M) : Prop :=
  Nonempty (GHom G H) ∧ Nonempty (GHom H G)

/-- **A lift is idempotent up to order-equivalence** (Chapter 9, Corollary 9.3.4, first half). -/
theorem orderEquiv_lift_lift [Finite M] (H : LGraph L M) [Finite (E.Node H)] :
    OrderEquiv (E.lift (E.lift H)) (E.lift H) :=
  ⟨(E.adj (E.lift (E.lift H)) H).2
      ((E.conservativeLE_lift H).trans (E.conservativeLE_lift (E.lift H))),
    E.exists_ghom_lift (E.lift H)⟩

/-- **Extremal lifts are unique up to order-equivalence** (Chapter 9, Corollary 9.3.4, second
half). -/
theorem orderEquiv_unique (E' : ExtremalLift P) [Finite M] (H : LGraph L M) :
    OrderEquiv (E.lift H) (E'.lift H) :=
  ⟨(E'.adj (E.lift H) H).2 (E.conservativeLE_lift H),
    (E.adj (E'.lift H) H).2 (E'.conservativeLE_lift H)⟩

end ExtremalLift

/-- **The min-lift is an extremal lift** for the class of problems with a min-closed template
(Chapter 9, Corollary 9.1.7), with nonempty sets as nodes. -/
def minLiftExtremal : ExtremalLift (minClosedProblems : Set (Problem L)) where
  Node _ := {S : Set _ // S.Nonempty}
  lift H := H.minLift
  adj G H := ghom_minLift_iff_conservativeLE G H

/-- **The identity is an extremal lift** for the class of all problems (Chapter 9,
Corollary 9.1.7). -/
def identityExtremal : ExtremalLift (Set.univ : Set (Problem L)) where
  Node _ := _
  lift H := H
  adj G H := ghom_iff_conservativeLE_univ G H

/-- A coordinate function determines its coordinate. -/
theorem coord_injective {a a' : M} (h : (fun x : M → ℝ => x a) = fun x => x a') : a = a' := by
  by_contra hne
  have := congrFun h (testVector a)
  simp [testVector, Ne.symm hne] at this
  norm_num at this

/-- **A key lemma for the class of all problems**: the free problem of `H` is its universal
problem (Chapter 9, Example 9.2.7, for the identity lift). -/
noncomputable def freeKeyLemma : KeyLemma (Set.univ : Set (Problem L)) where
  prob H := freeProblem H
  mem _ := Set.mem_univ _
  unit H := ⟨fun a => ⟨fun x => x a, a, rfl⟩, fun _ _ _ hab x => freeProblem_dyn_le hab x⟩
  extend H p _ s := by
    choose c hc using fun V : (freeProblem H).cand => V.property
    refine ⟨⟨fun V => s.toFun (c V), fun V i W hVW => ?_⟩, fun a => ?_⟩
    · refine s.map_edge _ i _ (edge_of_freeProblem_le fun x => ?_)
      have := hVW x
      rwa [← hc V, ← hc W] at this
    · have h1 := hc ⟨fun x => x a, a, rfl⟩
      exact congrArg s.toFun (coord_injective h1)

/-- The problems of the thesis's classes: linear dynamics on a real vector space and a finite
template. -/
def linearFiniteProblems : Set (Problem L) :=
  {p | (∃ (_ : AddCommGroup p.X) (_ : Module ℝ p.X), ∀ i, IsLinearMap ℝ (p.dyn i)) ∧
    p.cand.Finite}

/-- **Open** (Theorem 9.0.2, second bullet, as the thesis states it, from Debauche 2024,
Theorem 8.5). For linear systems with a finite template closed under minimum, there is a graph
morphism `G → Lmin H` exactly when `H ≤_P G`. We prove this for the class of all min-closed
problems (`ghom_minLift_iff_conservativeLE`) but not for this smaller class, whose universal
problem is linear with dimension growing with the graph. -/
def LinearMinLiftIffOpen : Prop :=
  ∀ {N M : Type} [Finite M] (G : LGraph L N) (H : LGraph L M),
    Nonempty (GHom G H.minLift) ↔
      ConservativeLE (linearFiniteProblems ∩ minClosedProblems) H G

end LyapunovThesis
