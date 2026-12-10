import LeanInterp.CompositionalAbstraction.Free.CausalGraph
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Set

/-!
# String diagrams on a causal signature (Appendix A.1, Definition 65, Lemma 66)

A causal model has one box per non-input variable: the mechanism `c_V : Pa(V) → V`. The paper
builds three structure categories from these boxes: the free cd-category `CD(S)`, the free
Markov category `Markov(S)` and the free Cartesian category `Cart(S)` (Definition 50). Their
morphisms are **string diagrams**: boxes wired together, where a wire may be copied (it feeds
several boxes) or discarded (it feeds nothing).

**Plain intuition.** A string diagram is a circuit. Each box is one copy of a mechanism. Each
wire carries one variable. A wire starts either at an input of the circuit or at the output of
a box, and it may feed any number of box inputs and circuit outputs.

## The term model

We present a diagram the way Fritz and Liang do (arXiv:2204.02284): as a **term graph**. A
diagram has a finite set of box nodes, each labelled by a non-input variable `V` (the node is a
copy of the box `c_V`). Each input wire `Y ∈ Pa(V)` of a node is fed by a **source**: an input of
the diagram or another node. Each output of the diagram is fed by a source too. The wiring has
no cycles.

The three structure categories differ only in when two term graphs count as the same diagram.

* In `CD(S)` two term graphs are the same diagram when they are **isomorphic**: they differ by
  a renaming of the nodes (`Diagram.Iso`, this file).
* In `Markov(S)` every box is also a channel: a box whose output is discarded can be deleted.
  Two term graphs are the same diagram when their **prunings**, which keep only the nodes with a
  path to an output, are isomorphic (`Diagram.MarkovEq`, in `Free/Pruning.lean`).
* In `Cart(S)` every box is also deterministic: copying a box's output is the same as running
  the box twice. A diagram is then determined by the tree that each output unfolds to
  (`Diagram.CartEq`, in `Free/Tree.lean`).

Fritz and Liang prove that the first two descriptions present the free cd-category and the free
Markov category. We do not prove these universal properties: **the term model serves as the
definition.**

## Sets of variables as the boundary

The paper's types are lists of variables. Lemma 66 and everything after it uses lists with no
repeated variable, taken up to swapping wires. We therefore index the inputs and outputs of a
diagram by **sets of variables**: a diagram `A → B` has one input wire for each `a ∈ A` and one
output for each `b ∈ B`. The paper's "lists without repeats, up to swaps" are exactly these.

## Main declarations

* `Diagram`: a term graph on a causal signature, with inputs `A` and outputs `B`.
* `Diagram.IsNetwork`, `Diagram.IsNormalised`: Definition 65.
* `Diagram.isNormalisedNetwork_iff`: Lemma 66 (1).
* `Diagram.exists_node_of_pathAvoiding`: Lemma 66 (2).
* `Diagram.Iso`, `Diagram.nonempty_iso_of_normalisedNetwork`: Lemma 66 (3).
* `Diagram.net`, `Diagram.exists_normalisedNetwork_iff`: a normalised network diagram `A → B`
  exists exactly when no input variable reaches `B` while avoiding `A`.

The meaning of a diagram in `Type` is in `Free/DiagramInterp.lean`.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

/-! ## Term graphs -/

/-- A **string diagram** from the variables `A` to the variables `B`, built from the boxes of a
causal signature, presented as a term graph.

Each node is one copy of a box `c_V`, where `V` is its label. Each input wire `Y ∈ Pa(V)` of a
node is fed by a source: an input `a ∈ A` of the diagram (`Sum.inl a`) or another node
(`Sum.inr m`). Each output `b ∈ B` is fed by a source as well. Wires are typed: a source of a
wire of variable `Y` carries the variable `Y`. Copying is a source feeding several wires;
discarding is a source feeding none. -/
structure Diagram (S : CausalSignature.{u}) (A B : Set S.Var) where
  /-- The box nodes of the diagram. -/
  Node : Type u
  /-- A diagram has finitely many boxes. -/
  [finite : Finite Node]
  /-- The variable `V` of each node: the node is a copy of the box `c_V`. -/
  label : Node → S.Var
  /-- Only non-input variables have boxes. -/
  label_box : ∀ n, ¬ S.IsInput (label n)
  /-- The source feeding the input wire `Y ∈ Pa(V)` of a node labelled `V`. -/
  arg : ∀ n, ∀ Y ∈ S.parents (label n), A ⊕ Node
  /-- The source feeding the wire `Y` carries the variable `Y`. -/
  arg_var : ∀ n Y (h : Y ∈ S.parents (label n)), Sum.elim Subtype.val label (arg n Y h) = Y
  /-- The source feeding the output `b`. -/
  out : B → A ⊕ Node
  /-- The source feeding the output `b` carries the variable `b`. -/
  out_var : ∀ b, Sum.elim Subtype.val label (out b) = b.val
  /-- The wiring has no cycles: following sources backwards always stops. -/
  acyclic : WellFounded fun m n ↦ ∃ Y h, arg n Y h = Sum.inr m

attribute [instance] Diagram.finite

namespace Diagram

variable {S : CausalSignature.{u}} {A B : Set S.Var} (D : Diagram S A B)

/-- The variable carried by a source: the input variable itself, or the label of the node. -/
def srcVar : A ⊕ D.Node → S.Var := Sum.elim Subtype.val D.label

@[simp] theorem srcVar_inl (a : A) : D.srcVar (Sum.inl a) = a.val := rfl

@[simp] theorem srcVar_inr (n : D.Node) : D.srcVar (Sum.inr n) = D.label n := rfl

/-- The source of the wire `Y` of node `n` carries `Y`. -/
theorem srcVar_arg (n : D.Node) (Y : S.Var) (h : Y ∈ S.parents (D.label n)) :
    D.srcVar (D.arg n Y h) = Y := D.arg_var n Y h

/-- The source of the output `b` carries `b`. -/
theorem srcVar_out (b : B) : D.srcVar (D.out b) = b.val := D.out_var b

/-- Node `m` **feeds** node `n`: the output of `m` is wired into an input of `n`. -/
def Feeds (m n : D.Node) : Prop := ∃ Y h, D.arg n Y h = Sum.inr m

/-- Feeding is well-founded: the diagram has no cycles. -/
theorem feeds_wf : WellFounded D.Feeds := D.acyclic

/-- A node that feeds another is a parent of it in the causal graph. -/
theorem edge_of_feeds {m n : D.Node} (h : D.Feeds m n) : S.Edge (D.label m) (D.label n) := by
  obtain ⟨Y, hY, he⟩ := h
  have := D.srcVar_arg n Y hY
  rw [he, srcVar_inr] at this
  exact ⟨this ▸ hY, D.label_box n⟩

/-- Node `n` has a **path to an output**: it feeds, through a chain of nodes, the source of some
output of the diagram. -/
def Reaches (n : D.Node) : Prop :=
  ∃ b m, D.out b = Sum.inr m ∧ ReflTransGen D.Feeds n m

/-! ## Network diagrams (Definition 65) and Lemma 66 -/

/-- **Definition 65, network diagram.** Two different wires never carry the same variable: no two
nodes copy the same box, and no node produces a variable that is also an input of the diagram.
In the paper's words, wires not connected by copy maps get distinct labels. (Inputs and outputs
are sets, so they have no repeats, and each box takes each parent once.) -/
def IsNetwork : Prop := Function.Injective D.label ∧ ∀ n, D.label n ∉ A

/-- **Definition 65, normalised.** Every box has a path to an output: nothing is computed only to
be discarded. -/
def IsNormalised : Prop := ∀ n, D.Reaches n

/-- **Lemma 66 (1).** A diagram is a normalised network diagram exactly when each box `c_V` that
appears in it appears only once, `V` is not an input of the diagram, and `c_V` has a path to an
output. In the term model the wiring is consistent by construction, so this is a restatement of
Definition 65. -/
theorem isNormalisedNetwork_iff : D.IsNetwork ∧ D.IsNormalised ↔
    ∀ n, (∀ n', D.label n' = D.label n → n' = n) ∧ D.label n ∉ A ∧ D.Reaches n := by
  constructor
  · rintro ⟨⟨hinj, hA⟩, hN⟩ n
    exact ⟨fun n' h ↦ hinj h, hA n, hN n⟩
  · intro h
    exact ⟨⟨fun n n' hnn' ↦ ((h n').1 n hnn'), fun n ↦ (h n).2.1⟩, fun n ↦ (h n).2.2⟩

/-- In a network diagram, different sources carry different variables. -/
theorem srcVar_injective {D : Diagram S A B} (hD : D.IsNetwork) : Function.Injective D.srcVar := by
  rintro (a | m) (a' | m') h <;> simp only [srcVar_inl, srcVar_inr] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact absurd (h ▸ a.property) (hD.2 m')
  · exact absurd (h ▸ a'.property) (hD.2 m)
  · exact congrArg Sum.inr (hD.1 h)

/-- **Lemma 66 (2).** Suppose there is a path from `V` to an output `b` that avoids the inputs
`A`. Then the box `c_V` appears in the diagram, and its copy feeds, through a chain of nodes, the
source of the output `b`. The proof follows the path backwards from `b`: a variable outside `A`
can only be carried by a node. -/
theorem exists_node_of_pathAvoiding {V : S.Var} {b : B} (hp : S.PathAvoiding A V b) :
    ∃ n m, D.out b = Sum.inr m ∧ D.label n = V ∧ ReflTransGen D.Feeds n m := by
  obtain ⟨hpath, hb⟩ := hp
  obtain ⟨m, hm⟩ : ∃ m, D.out b = Sum.inr m := by
    cases h : D.out b with
    | inl a =>
      have := D.srcVar_out b
      rw [h, srcVar_inl] at this
      exact absurd (this ▸ a.property) hb
    | inr m => exact ⟨m, rfl⟩
  have hmb : D.label m = b := by have := D.srcVar_out b; rwa [hm] at this
  suffices key : ∀ P, ReflTransGen (fun P Q ↦ P ∉ A ∧ S.Edge P Q) P b →
      ∃ n, D.label n = P ∧ ReflTransGen D.Feeds n m by
    obtain ⟨n, hn, hnm⟩ := key V hpath
    exact ⟨n, m, hm, hn, hnm⟩
  intro P hP
  induction hP using ReflTransGen.head_induction_on with
  | refl => exact ⟨m, hmb, ReflTransGen.refl⟩
  | @head P P' hstep _ ih =>
    obtain ⟨hPA, hPP', -⟩ := hstep
    obtain ⟨k, hk, hkm⟩ := ih
    have hmem : P ∈ S.parents (D.label k) := hk ▸ hPP'
    cases harg : D.arg k P hmem with
    | inl a =>
      have := D.srcVar_arg k P hmem
      rw [harg, srcVar_inl] at this
      exact absurd (this ▸ a.property) hPA
    | inr n =>
      have := D.srcVar_arg k P hmem
      rw [harg, srcVar_inr] at this
      exact ⟨n, this, ReflTransGen.head ⟨P, hmem, harg⟩ hkm⟩

/-- **No diagram computes past an input.** If an input variable of the signature reaches `B`
while avoiding `A`, there is no diagram `A → B` at all. By Lemma 66 (2) such a diagram would
contain a box of the input, and inputs have no box. This is the necessity half of Remark 56 and
Equation (63), for any diagram, normalised or not. -/
theorem isEmpty_of_input_reaches {V : S.Var} (hV : S.IsInput V) (h : S.ReachesAvoiding A B V) :
    IsEmpty (Diagram S A B) := by
  refine ⟨fun D ↦ ?_⟩
  obtain ⟨W, hW, hp⟩ := h
  obtain ⟨n, -, -, hn, -⟩ := D.exists_node_of_pathAvoiding (b := ⟨W, hW⟩) hp
  exact D.label_box n (hn ▸ hV)

/-- A node with a path to an output has a path in the causal graph to an output variable. -/
theorem reaches_edgePath {n : D.Node} (h : D.Reaches n) :
    ∃ b : B, ReflTransGen S.Edge (D.label n) b.val := by
  obtain ⟨b, m, hm, hnm⟩ := h
  have hmb : D.label m = b.val := by have := D.srcVar_out b; rwa [hm] at this
  exact ⟨b, hmb ▸ hnm.lift D.label fun _ _ h ↦ D.edge_of_feeds h⟩

/-- A node that feeds, through a chain of nodes, a node with a path to an output has a path to
an output. -/
theorem reaches_of_reflTransGen {n m : D.Node} (h : ReflTransGen D.Feeds n m)
    (hm : D.Reaches m) : D.Reaches n := by
  obtain ⟨b, k, hk, hmk⟩ := hm
  exact ⟨b, k, hk, h.trans hmk⟩

/-- A node that feeds a node with a path to an output has a path to an output. -/
theorem reaches_of_feeds {m n : D.Node} (h : D.Feeds m n) (hn : D.Reaches n) : D.Reaches m := by
  obtain ⟨b, k, hk, hnk⟩ := hn
  exact ⟨b, k, hk, ReflTransGen.head h hnk⟩

/-- In a network diagram, every node with a path to an output carries a variable that reaches
the outputs while avoiding the inputs. -/
theorem reachesAvoiding_of_reaches {D : Diagram S A B} (hD : D.IsNetwork) {n : D.Node}
    (hn : D.Reaches n) : S.ReachesAvoiding A B (D.label n) := by
  obtain ⟨b, m, hm, hnm⟩ := hn
  have hmb : D.label m = b := by have := D.srcVar_out b; rwa [hm] at this
  refine ⟨b, b.property, ?_, hmb ▸ hD.2 m⟩
  rw [← hmb]
  exact hnm.lift D.label fun k k' h ↦ ⟨hD.2 k, D.edge_of_feeds h⟩

/-- The boxes of a normalised network diagram `A → B` are exactly the variables that reach `B`
while avoiding `A` (proof of Lemma 66 (3)). -/
theorem range_label_eq {D : Diagram S A B} (hD : D.IsNetwork) (hN : D.IsNormalised) :
    Set.range D.label = {V | S.ReachesAvoiding A B V} := by
  ext V
  constructor
  · rintro ⟨n, rfl⟩
    exact reachesAvoiding_of_reaches hD (hN n)
  · rintro ⟨W, hW, hp⟩
    obtain ⟨n, -, -, hn, -⟩ := D.exists_node_of_pathAvoiding (b := ⟨W, hW⟩) hp
    exact ⟨n, hn⟩

/-- An **isomorphism of diagrams**: a renaming of the nodes that keeps every label and every
wire. In `CD(S)`, isomorphic term graphs are the same morphism. -/
structure Iso (D D' : Diagram S A B) where
  /-- The renaming of the nodes. -/
  equiv : D.Node ≃ D'.Node
  /-- The renaming keeps labels. -/
  label_equiv : ∀ n, D'.label (equiv n) = D.label n
  /-- The renaming keeps the wiring of the boxes. -/
  arg_equiv : ∀ n Y h h', D'.arg (equiv n) Y h' = Sum.map id equiv (D.arg n Y h)
  /-- The renaming keeps the wiring of the outputs. -/
  out_equiv : ∀ b, D'.out b = Sum.map id equiv (D.out b)

/-- A renaming that keeps labels sends each source to a source carrying the same variable. -/
theorem srcVar_map {D D' : Diagram S A B} (e : D.Node ≃ D'.Node)
    (he : ∀ n, D'.label (e n) = D.label n) (s : A ⊕ D.Node) :
    D'.srcVar (Sum.map id e s) = D.srcVar s := by
  cases s <;> simp [he]

/-- **Lemma 66 (3).** There is at most one normalised network diagram `A → B` in `CD(S)`: any
two are isomorphic. Their boxes are the variables that reach `B` while avoiding `A`, each used
once, and in a network diagram each wire is determined by its variable. -/
theorem nonempty_iso_of_normalisedNetwork {D D' : Diagram S A B} (hD : D.IsNetwork)
    (hN : D.IsNormalised) (hD' : D'.IsNetwork) (hN' : D'.IsNormalised) : Nonempty (Iso D D') := by
  have hrange : Set.range D.label = Set.range D'.label := by
    rw [range_label_eq hD hN, range_label_eq hD' hN']
  let f : Set.range D.label ≃ Set.range D'.label :=
    Equiv.subtypeEquivRight fun V ↦ Iff.of_eq (congrArg (V ∈ ·) hrange)
  let e : D.Node ≃ D'.Node :=
    (Equiv.ofInjective D.label hD.1).trans (f.trans (Equiv.ofInjective D'.label hD'.1).symm)
  have he : ∀ n, D'.label (e n) = D.label n := by
    intro n
    exact Equiv.apply_ofInjective_symm hD'.1 (f ⟨D.label n, n, rfl⟩)
  refine ⟨⟨e, he, fun n Y h h' ↦ ?_, fun b ↦ ?_⟩⟩
  · apply srcVar_injective hD'
    rw [srcVar_map e he, D.srcVar_arg, D'.srcVar_arg]
  · apply srcVar_injective hD'
    rw [srcVar_map e he, D.srcVar_out, D'.srcVar_out]

end Diagram

/-! ## The normalised network diagram between two sets of variables -/

namespace Diagram

variable {S : CausalSignature.{u}} [Finite S.Var] {A B : Set S.Var}

open Classical in
/-- **The normalised network diagram `A → B`**, when it exists. Its boxes are the variables that
reach `B` while avoiding `A`, each used once; a box takes each parent from the input of the
diagram when the parent lies in `A`, and from the parent's own box otherwise. It exists when no
input variable of the signature reaches `B` while avoiding `A` (`hin`). -/
noncomputable def net (hS : S.IsAcyclic) (hin : ∀ V, S.ReachesAvoiding A B V → ¬ S.IsInput V) :
    Diagram S A B where
  Node := {V // S.ReachesAvoiding A B V}
  label := Subtype.val
  label_box n := hin n.val n.property
  arg n Y hY := if hYA : Y ∈ A then Sum.inl ⟨Y, hYA⟩ else
    Sum.inr ⟨Y, n.property.head hYA ⟨hY, hin n.val n.property⟩⟩
  arg_var n Y hY := by by_cases hYA : Y ∈ A <;> simp [hYA]
  out b := if hb : b.val ∈ A then Sum.inl ⟨b, hb⟩ else
    Sum.inr ⟨b, b, b.property, ReflTransGen.refl, hb⟩
  out_var b := by by_cases hb : b.val ∈ A <;> simp [hb]
  acyclic := by
    refine Subrelation.wf (r := InvImage S.Edge Subtype.val) ?_ (InvImage.wf _ hS)
    rintro m n ⟨Y, hY, h⟩
    by_cases hYA : Y ∈ A
    · simp [hYA] at h
    · simp only [hYA, dite_false, Sum.inr.injEq] at h
      subst h
      exact ⟨hY, hin n.val n.property⟩

section Net

variable (hS : S.IsAcyclic) (hin : ∀ V, S.ReachesAvoiding A B V → ¬ S.IsInput V)

@[simp] theorem net_label (n : (net hS hin).Node) : (net hS hin).label n = n.val := rfl

/-- The normalised network diagram is a network diagram. -/
theorem net_isNetwork : (net hS hin).IsNetwork :=
  ⟨Subtype.val_injective, fun n ↦ n.property.not_mem⟩

/-- The normalised network diagram is normalised: each box lies on a path to an output, and the
diagram contains every box of that path. -/
theorem net_isNormalised : (net hS hin).IsNormalised := by
  rintro ⟨V, W, hW, hp, hWA⟩
  refine ⟨⟨W, hW⟩, ⟨W, W, hW, ReflTransGen.refl, hWA⟩, by simp [net, hWA], ?_⟩
  suffices key : ∀ P, ReflTransGen (fun P Q ↦ P ∉ A ∧ S.Edge P Q) P W →
      ∀ hP : S.ReachesAvoiding A B P,
        ReflTransGen (net hS hin).Feeds ⟨P, hP⟩ ⟨W, W, hW, ReflTransGen.refl, hWA⟩ from key V hp _
  intro P hP
  induction hP using ReflTransGen.head_induction_on with
  | refl => intro _; exact ReflTransGen.refl
  | @head P P' hstep hrest ih =>
    intro hPr
    have hP'r : S.ReachesAvoiding A B P' := ⟨W, hW, hrest, hWA⟩
    have hf : (net hS hin).Feeds ⟨P, hPr⟩ ⟨P', hP'r⟩ := by
      refine ⟨P, (hstep.2.1 : P ∈ S.parents P'), ?_⟩
      simp [net, hstep.1]
    exact ReflTransGen.head hf (ih hP'r)

end Net

/-- **When a normalised network diagram exists.** There is a normalised network diagram `A → B`
exactly when no input variable of the signature reaches `B` while avoiding `A`. Necessity is
Lemma 66 (2): such a variable would need a box. With Lemma 66 (3), the diagram is then unique up
to isomorphism. -/
theorem exists_normalisedNetwork_iff (hS : S.IsAcyclic) :
    (∃ D : Diagram S A B, D.IsNetwork ∧ D.IsNormalised) ↔
      ∀ V, S.ReachesAvoiding A B V → ¬ S.IsInput V := by
  constructor
  · rintro ⟨D, -, -⟩ V ⟨W, hW, hp⟩
    obtain ⟨n, -, -, hn, -⟩ := D.exists_node_of_pathAvoiding (b := ⟨W, hW⟩) hp
    exact hn ▸ D.label_box n
  · intro hin
    exact ⟨net hS hin, net_isNetwork hS hin, net_isNormalised hS hin⟩

end Diagram

/-! ## Isomorphisms keep the shape of a diagram -/

namespace Diagram.Iso

variable {S : CausalSignature.{u}} {A B : Set S.Var} {D D' : Diagram S A B}

/-- An isomorphism keeps feeding: if `m` feeds `n`, the renamed `m` feeds the renamed `n`. -/
theorem feeds (i : Iso D D') {m n : D.Node} (h : D.Feeds m n) :
    D'.Feeds (i.equiv m) (i.equiv n) := by
  obtain ⟨Y, hY, he⟩ := h
  refine ⟨Y, (i.label_equiv n).symm ▸ hY, ?_⟩
  rw [i.arg_equiv n Y hY, he]
  rfl

/-- An isomorphism keeps paths to outputs. -/
theorem reaches (i : Iso D D') {n : D.Node} (h : D.Reaches n) : D'.Reaches (i.equiv n) := by
  obtain ⟨b, m, hm, hnm⟩ := h
  refine ⟨b, i.equiv m, by rw [i.out_equiv b, hm]; rfl, ?_⟩
  exact hnm.lift i.equiv fun _ _ h ↦ i.feeds h

/-- The inverse of an isomorphism. -/
def symm (i : Iso D D') : Iso D' D where
  equiv := i.equiv.symm
  label_equiv n := by rw [← i.label_equiv (i.equiv.symm n), Equiv.apply_symm_apply]
  arg_equiv n Y h h' := by
    have key := i.arg_equiv (i.equiv.symm n) Y h' (by rwa [i.equiv.apply_symm_apply])
    simp only [Equiv.apply_symm_apply] at key
    rw [key, Sum.map_map]
    cases D.arg (i.equiv.symm n) Y h' <;> simp
  out_equiv b := by rw [i.out_equiv b, Sum.map_map]; cases D.out b <;> simp

/-- Isomorphic diagrams are network diagrams together. -/
theorem isNetwork (i : Iso D D') (h : D'.IsNetwork) : D.IsNetwork := by
  refine ⟨fun n n' hnn' ↦ i.equiv.injective (h.1 ?_), fun n ↦ ?_⟩
  · rw [i.label_equiv, i.label_equiv, hnn']
  · rw [← i.label_equiv]; exact h.2 _

/-- Isomorphic diagrams are normalised together. -/
theorem isNormalised (i : Iso D D') (h : D'.IsNormalised) : D.IsNormalised := by
  intro n
  have := i.symm.reaches (h (i.equiv n))
  simpa [symm] using this

end Diagram.Iso

end CompositionalAbstraction.Free
