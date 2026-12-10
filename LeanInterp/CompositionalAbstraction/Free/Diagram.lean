import LeanInterp.CompositionalAbstraction.Free.Cartesian
import Mathlib.Logic.Relation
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
  a renaming of the nodes (`Diagram.Iso`).
* In `Markov(S)` every box is also a channel: a box whose output is discarded can be deleted.
  Two term graphs are the same diagram when their **prunings**, which keep only the nodes with a
  path to an output, are isomorphic (`Diagram.MarkovEq`).
* In `Cart(S)` every box is also deterministic: copying a box's output is the same as running
  the box twice. A diagram is then determined by the tree that each output unfolds to
  (`Diagram.CartEq`). These trees are the terms of `Free/Cartesian.lean`.

Fritz and Liang prove that the first two descriptions present the free cd-category and the free
Markov category. We do not prove these universal properties: **the term model serves as the
definition.** We also do not build the categories themselves (composition and tensor of term
graphs); the results below need only the hom-sets and the three notions of equality.

## Sets of variables as the boundary

The paper's types are lists of variables. Lemma 66 and everything after it uses lists with no
repeated variable, taken up to swapping wires. We therefore index the inputs and outputs of a
diagram by **sets of variables**: a diagram `A → B` has one input wire for each `a ∈ A` and one
output for each `b ∈ B`. The paper's "lists without repeats, up to swaps" are exactly these.

## Main declarations

* `CausalSignature.Edge`, `PathAvoiding`, `ReachesAvoiding`: the causal graph of a signature,
  and paths that avoid a set of variables.
* `Diagram`: a term graph on a causal signature, with inputs `A` and outputs `B`.
* `Diagram.interp`, `Diagram.interp_eq_of_isFixedPoint`: the meaning of a diagram in `Type`.
* `Diagram.IsNetwork`, `Diagram.IsNormalised`: Definition 65.
* `Diagram.isNormalisedNetwork_iff`: Lemma 66 (1).
* `Diagram.exists_node_of_pathAvoiding`: Lemma 66 (2).
* `Diagram.Iso`, `Diagram.nonempty_iso_of_normalisedNetwork`: Lemma 66 (3).
* `Diagram.net`, `Diagram.exists_normalisedNetwork_iff`: a normalised network diagram `A → B`
  exists exactly when no input variable reaches `B` while avoiding `A`.
* `Diagram.prune`, `Diagram.MarkovEq`: equality in `Markov(S)`.
* `Tree`, `Diagram.outTree`, `Diagram.CartEq`, `Diagram.cartEq_of_avoids`: equality in
  `Cart(S)`, and the generalisation of Lemma 66 (4) that the proofs of Appendix A.1 use.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

/-! ## The causal graph of a signature -/

namespace CausalSignature

variable (S : CausalSignature.{u})

/-- The parents `Pa(X)` of a variable, as a set. -/
def parentSet (X : S.Var) : Set S.Var := {Y | Y ∈ S.parents X}

/-- An **edge** `Y → X` of the causal graph: `X` is a non-input and `Y` is one of its parents.
Inputs have no box, so no edge enters them. -/
def Edge (Y X : S.Var) : Prop := Y ∈ S.parents X ∧ ¬ S.IsInput X

/-- The causal graph is **acyclic**: following edges backwards always stops. For finitely many
variables this says the graph has no directed cycle. -/
def IsAcyclic : Prop := WellFounded S.Edge

/-- A **directed path from `V` to `W` that avoids `A`**: every vertex of the path, both ends
included, lies outside `A`. A path of length zero counts. -/
def PathAvoiding (A : Set S.Var) (V W : S.Var) : Prop :=
  ReflTransGen (fun P Q ↦ P ∉ A ∧ S.Edge P Q) V W ∧ W ∉ A

/-- `V` **reaches `B` while avoiding `A`**: there is a path from `V` to some variable of `B` with
every vertex outside `A`. -/
def ReachesAvoiding (A B : Set S.Var) (V : S.Var) : Prop :=
  ∃ W ∈ B, S.PathAvoiding A V W

variable {S}

/-- The start of a path that avoids `A` lies outside `A`. -/
theorem PathAvoiding.start_not_mem {A : Set S.Var} {V W : S.Var} (h : S.PathAvoiding A V W) :
    V ∉ A := by
  obtain ⟨hp, hW⟩ := h
  cases hp.cases_head with
  | inl h => exact h ▸ hW
  | inr h => obtain ⟨_, ⟨hV, _⟩, _⟩ := h; exact hV

/-- A variable that reaches `B` while avoiding `A` lies outside `A`. -/
theorem ReachesAvoiding.not_mem {A B : Set S.Var} {V : S.Var} (h : S.ReachesAvoiding A B V) :
    V ∉ A := by
  obtain ⟨_, _, hp⟩ := h
  exact hp.start_not_mem

/-- Prepending an edge from outside `A` to a path that avoids `A`. -/
theorem ReachesAvoiding.head {A B : Set S.Var} {V W : S.Var} (hV : V ∉ A) (e : S.Edge V W)
    (h : S.ReachesAvoiding A B W) : S.ReachesAvoiding A B V := by
  obtain ⟨Z, hZ, hp, hZA⟩ := h
  exact ⟨Z, hZ, ReflTransGen.head ⟨hV, e⟩ hp, hZA⟩

/-- One step of reaching: `V` reaches `B` while avoiding `A` exactly when `V` lies outside `A`
and either lies in `B` or has an edge into a variable that reaches `B` while avoiding `A`. -/
theorem reachesAvoiding_iff {A B : Set S.Var} {V : S.Var} :
    S.ReachesAvoiding A B V ↔ V ∉ A ∧ (V ∈ B ∨ ∃ W, S.Edge V W ∧ S.ReachesAvoiding A B W) := by
  constructor
  · intro h
    refine ⟨h.not_mem, ?_⟩
    obtain ⟨W, hW, hp, hWA⟩ := h
    rcases hp.cases_head with rfl | ⟨c, ⟨-, e⟩, hc⟩
    · exact Or.inl hW
    · exact Or.inr ⟨c, e, W, hW, hc, hWA⟩
  · rintro ⟨hVA, hV | ⟨W, e, h⟩⟩
    · exact ⟨V, hV, ReflTransGen.refl, hVA⟩
    · exact h.head hVA e

end CausalSignature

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

/-! ## Meaning in `Type` -/

section Interp

variable (M : FreeCart.TypeModel S)

/-- Transport a value along an equation of variables. -/
def castVal {V W : S.Var} (h : V = W) (x : M.Val V) : M.Val W := cast (congrArg M.Val h) x

@[simp] theorem castVal_rfl {V : S.Var} (x : M.Val V) : castVal M rfl x = x := rfl

/-- Transporting the value of a total setting gives its value at the other variable. -/
theorem castVal_apply {V W : S.Var} (h : V = W) (r : ∀ V, M.Val V) : castVal M h (r V) = r W := by
  subst h; rfl

/-- The value on the wire `Y` of node `n`, given the inputs `x` and the values of the nodes that
feed `n`. -/
def argVal (x : ∀ a : A, M.Val a) (n : D.Node) (ih : ∀ m, D.Feeds m n → M.Val (D.label m))
    (Y : S.Var) (hY : Y ∈ S.parents (D.label n)) : M.Val Y :=
  match h : D.arg n Y hY with
  | .inl a => castVal M (by have := D.srcVar_arg n Y hY; rwa [h] at this) (x a)
  | .inr m => castVal M (by have := D.srcVar_arg n Y hY; rwa [h] at this) (ih m ⟨Y, hY, h⟩)

/-- **The value of each node**, at inputs `x`: run the boxes in the order of the wiring. Each
node applies the mechanism of its variable to the values on its input wires. -/
def nodeVal (x : ∀ a : A, M.Val a) : ∀ n, M.Val (D.label n) :=
  D.feeds_wf.fix fun n ih ↦
    M.mech (D.label n) (D.label_box n) fun j ↦ D.argVal M x n ih _ (List.getElem_mem j.isLt)

/-- The unfolding equation of `nodeVal`: a node applies its mechanism to its input wires. -/
theorem nodeVal_eq (x : ∀ a : A, M.Val a) (n : D.Node) :
    D.nodeVal M x n = M.mech (D.label n) (D.label_box n) fun j ↦
      D.argVal M x n (fun m _ ↦ D.nodeVal M x m) _ (List.getElem_mem j.isLt) :=
  WellFounded.fix_eq _ _ _

/-- The value carried by a source. -/
def srcVal (x : ∀ a : A, M.Val a) : ∀ s : A ⊕ D.Node, M.Val (D.srcVar s)
  | .inl a => x a
  | .inr n => D.nodeVal M x n

/-- **The meaning of a diagram** in `Type`: the function sending input values to output
values. This is the semantics functor `[-]` of a deterministic model applied to the diagram. -/
def interp (x : ∀ a : A, M.Val a) (b : B) : M.Val b :=
  castVal M (D.srcVar_out b) (D.srcVal M x (D.out b))

/-- A total setting `r` is a **fixed point of the boxes of `D`** when, for each node, the value
of `r` at its variable is the mechanism applied to the values of `r` at the parents. -/
def IsFixedPoint (r : ∀ V, M.Val V) : Prop :=
  ∀ n, r (D.label n) = M.mech (D.label n) (D.label_box n) fun j ↦ r (S.parents (D.label n))[j]

/-- If `r` is a fixed point of the boxes, every node computes the value of `r`. -/
theorem nodeVal_eq_of_isFixedPoint (r : ∀ V, M.Val V) (hr : D.IsFixedPoint M r) (n : D.Node) :
    D.nodeVal M (fun a ↦ r a) n = r (D.label n) := by
  induction n using D.feeds_wf.induction with
  | h n ih =>
    rw [nodeVal_eq, hr n]
    congr 1
    funext j
    unfold argVal
    split
    · exact castVal_apply M _ r
    · rename_i m hm
      simp only
      have := ih m ⟨_, _, hm⟩
      generalize D.nodeVal M (fun a ↦ r a) m = v at this ⊢
      subst this
      exact castVal_apply M _ r

/-- If `r` is a fixed point of the boxes, every source carries the value of `r`. -/
theorem srcVal_eq_of_isFixedPoint (r : ∀ V, M.Val V) (hr : D.IsFixedPoint M r)
    (s : A ⊕ D.Node) : D.srcVal M (fun a ↦ r a) s = r (D.srcVar s) := by
  cases s with
  | inl a => rfl
  | inr n => exact D.nodeVal_eq_of_isFixedPoint M r hr n

/-- **Every diagram computes a fixed point.** If `r` is a fixed point of the boxes of `D`, then
`D` sends the values of `r` on its inputs to the values of `r` on its outputs. In particular
two diagrams `A → B` whose boxes both fix `r` have the same meaning at the inputs of `r`. -/
theorem interp_eq_of_isFixedPoint (r : ∀ V, M.Val V) (hr : D.IsFixedPoint M r) (b : B) :
    D.interp M (fun a ↦ r a) b = r b := by
  unfold interp
  rw [D.srcVal_eq_of_isFixedPoint M r hr]
  exact castVal_apply M _ r

end Interp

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

/-! ## Equality in `Markov(S)`: pruning -/

namespace Diagram

variable {S : CausalSignature.{u}} {A B : Set S.Var} (D : Diagram S A B)

/-- A node that feeds a node with a path to an output has a path to an output. -/
theorem reaches_of_feeds {m n : D.Node} (h : D.Feeds m n) (hn : D.Reaches n) : D.Reaches m := by
  obtain ⟨b, k, hk, hnk⟩ := hn
  exact ⟨b, k, hk, ReflTransGen.head h hnk⟩

/-- A source of `D`, read as a source of the pruned diagram. -/
def pruneSrc : (s : A ⊕ D.Node) → (∀ m, s = Sum.inr m → D.Reaches m) → A ⊕ {n // D.Reaches n}
  | .inl a, _ => Sum.inl a
  | .inr m, h => Sum.inr ⟨m, h m rfl⟩

theorem pruneSrc_eq_inr {s : A ⊕ D.Node} {h : ∀ m, s = Sum.inr m → D.Reaches m}
    {m : {n // D.Reaches n}} : D.pruneSrc s h = Sum.inr m ↔ s = Sum.inr m.val := by
  cases s <;> simp [pruneSrc, Subtype.ext_iff]

theorem srcVar_pruneSrc (s : A ⊕ D.Node) (h : ∀ m, s = Sum.inr m → D.Reaches m) :
    Sum.elim Subtype.val (fun n : {n // D.Reaches n} ↦ D.label n.val) (D.pruneSrc s h) =
      D.srcVar s := by
  cases s <;> rfl

/-- **Pruning**: keep only the boxes with a path to an output. In a Markov category a box whose
output is discarded can be deleted (each box is a channel), so `D` and its pruning are the same
morphism of `Markov(S)`. -/
def prune : Diagram S A B where
  Node := {n // D.Reaches n}
  label n := D.label n.val
  label_box n := D.label_box n.val
  arg n Y h := D.pruneSrc (D.arg n.val Y h) fun _ hm ↦ D.reaches_of_feeds ⟨Y, h, hm⟩ n.property
  arg_var n Y h := (D.srcVar_pruneSrc _ _).trans (D.srcVar_arg n.val Y h)
  out b := D.pruneSrc (D.out b) fun m hm ↦ ⟨b, m, hm, ReflTransGen.refl⟩
  out_var b := (D.srcVar_pruneSrc _ _).trans (D.srcVar_out b)
  acyclic := by
    refine Subrelation.wf (r := InvImage D.Feeds Subtype.val) ?_ (InvImage.wf _ D.feeds_wf)
    rintro m n ⟨Y, hY, h⟩
    exact ⟨Y, hY, (D.pruneSrc_eq_inr).1 h⟩

/-- The pruned diagram is normalised. -/
theorem prune_isNormalised : D.prune.IsNormalised := by
  rintro ⟨n, b, k, hk, hnk⟩
  have hkr : D.Reaches k := ⟨b, k, hk, ReflTransGen.refl⟩
  refine ⟨b, ⟨k, hkr⟩, (D.pruneSrc_eq_inr).2 hk, ?_⟩
  suffices key : ∀ n', ReflTransGen D.Feeds n' k → ∀ hn' : D.Reaches n',
      ReflTransGen D.prune.Feeds ⟨n', hn'⟩ ⟨k, hkr⟩ from key n hnk _
  intro n' hn'
  induction hn' using ReflTransGen.head_induction_on with
  | refl => intro _; exact ReflTransGen.refl
  | @head a c hac hck ih =>
    intro har
    have hcr : D.Reaches c := ⟨b, k, hk, hck⟩
    obtain ⟨Y, hY, he⟩ := hac
    have hf : D.prune.Feeds ⟨a, har⟩ ⟨c, hcr⟩ := ⟨Y, hY, (D.pruneSrc_eq_inr).2 he⟩
    exact ReflTransGen.head hf (ih hcr)

/-- Pruning a network diagram gives a network diagram. -/
theorem prune_isNetwork {D : Diagram S A B} (hD : D.IsNetwork) : D.prune.IsNetwork :=
  ⟨fun _ _ h ↦ Subtype.ext (hD.1 h), fun n ↦ hD.2 n.val⟩

/-- **Equality in `Markov(S)`.** Two term graphs are the same morphism of the free Markov
category when their prunings are isomorphic. -/
def MarkovEq (D D' : Diagram S A B) : Prop := Nonempty (Iso D.prune D'.prune)

/-- **Lemma 66 (3) in `Markov(S)`.** Any two network diagrams `A → B` are equal in `Markov(S)`:
pruning makes both normalised, and normalised network diagrams are isomorphic. -/
theorem markovEq_of_isNetwork {D D' : Diagram S A B} (hD : D.IsNetwork) (hD' : D'.IsNetwork) :
    MarkovEq D D' :=
  nonempty_iso_of_normalisedNetwork (prune_isNetwork hD) D.prune_isNormalised
    (prune_isNetwork hD') D'.prune_isNormalised

end Diagram

/-! ## Equality in `Cart(S)`: unfolding to trees -/

/-- A **tree** with leaves in `A` and output variable `V`: a term of the free Cartesian category.
A leaf is an input wire `a ∈ A`. A node is a box `c_V` with one subtree for each parent of `V`.
This is the term model of `Free/Cartesian.lean`, with the inputs given as a set. -/
inductive Tree (S : CausalSignature.{u}) (A : Set S.Var) : S.Var → Type u
  /-- The input wire `a`. -/
  | leaf (a : A) : Tree S A a.val
  /-- The box `c_V`, applied to one subtree for each parent of `V`. -/
  | node (V : S.Var) (h : ¬ S.IsInput V) (args : ∀ Y, Y ∈ S.parents V → Tree S A Y) : Tree S A V

namespace Tree

variable {S : CausalSignature.{u}} {A : Set S.Var}

/-- No box of the tree is the box of a variable in `A`. -/
def Avoids : {V : S.Var} → Tree S A V → Prop
  | _, leaf _ => True
  | _, node V _ args => V ∉ A ∧ ∀ Y hY, (args Y hY).Avoids

/-- The tree contains a copy of the box `c_V`. -/
def HasBox (V : S.Var) : {W : S.Var} → Tree S A W → Prop
  | _, leaf _ => False
  | _, node W _ args => W = V ∨ ∃ Y hY, (args Y hY).HasBox V

/-- Transport a tree along an equation of variables. -/
def castTree {V W : S.Var} (h : V = W) (t : Tree S A V) : Tree S A W := h ▸ t

@[simp] theorem avoids_castTree {V W : S.Var} (h : V = W) (t : Tree S A V) :
    (castTree h t).Avoids ↔ t.Avoids := by subst h; rfl

@[simp] theorem hasBox_castTree {V W X : S.Var} (h : V = W) (t : Tree S A V) :
    (castTree h t).HasBox X ↔ t.HasBox X := by subst h; rfl

/-- **Trees that avoid `A` are unique.** Two trees with leaves in `A`, the same output, and no box
of a variable in `A` are equal. A variable in `A` can only be a leaf, and a variable outside `A`
can only be a box, whose subtrees are again forced. -/
theorem heq_of_avoids {V : S.Var} (t : Tree S A V) (ht : t.Avoids) :
    ∀ {W : S.Var} (t' : Tree S A W), t'.Avoids → V = W → HEq t t' := by
  induction t with
  | leaf a =>
    intro W t' ht' hVW
    cases t' with
    | leaf a' =>
      have : a = a' := Subtype.ext hVW
      subst this; rfl
    | node W h args => exact absurd (hVW ▸ a.property) ht'.1
  | node V h args ih =>
    intro W t' ht' hVW
    cases t' with
    | leaf a' => exact absurd (hVW ▸ a'.property) ht.1
    | node W h' args' =>
      subst hVW
      exact heq_of_eq (congrArg (node V h) (funext fun Y ↦ funext fun hY ↦
        eq_of_heq (ih Y hY (ht.2 Y hY) (args' Y hY) (ht'.2 Y hY) rfl)))

/-- Two trees with the same output that avoid `A` are equal. -/
theorem eq_of_avoids {V : S.Var} {t t' : Tree S A V} (ht : t.Avoids) (ht' : t'.Avoids) :
    t = t' :=
  eq_of_heq (heq_of_avoids t ht t' ht' rfl)

end Tree

namespace Diagram

variable {S : CausalSignature.{u}} {A B : Set S.Var} (D : Diagram S A B)

/-- The tree below a source of node `n`, given the trees of the nodes that feed `n`. -/
def argTree (n : D.Node) (ih : ∀ m, D.Feeds m n → Tree S A (D.label m)) :
    (s : A ⊕ D.Node) → (∀ m, s = Sum.inr m → D.Feeds m n) → Tree S A (D.srcVar s)
  | .inl a, _ => Tree.leaf a
  | .inr m, h => ih m (h m rfl)

/-- The tree that a node unfolds to: its box, with the trees of its sources below. Unfolding
forgets which wires were copies of one wire, as `Cart(S)` does. -/
def unfoldNode : ∀ n, Tree S A (D.label n) :=
  D.feeds_wf.fix fun n ih ↦ Tree.node (D.label n) (D.label_box n) fun Y hY ↦
    Tree.castTree (D.srcVar_arg n Y hY) (D.argTree n ih (D.arg n Y hY) fun _ hm ↦ ⟨Y, hY, hm⟩)

/-- The tree that a source unfolds to. -/
def unfoldSrc : ∀ s : A ⊕ D.Node, Tree S A (D.srcVar s)
  | .inl a => Tree.leaf a
  | .inr n => D.unfoldNode n

/-- With the trees of the feeding nodes taken from `unfoldNode`, the tree below a source is the
tree of that source. -/
theorem argTree_unfold (n : D.Node) (s : A ⊕ D.Node) (h : ∀ m, s = Sum.inr m → D.Feeds m n) :
    D.argTree n (fun m _ ↦ D.unfoldNode m) s h = D.unfoldSrc s := by
  cases s <;> rfl

/-- The unfolding equation of `unfoldNode`. -/
theorem unfoldNode_eq (n : D.Node) :
    D.unfoldNode n = Tree.node (D.label n) (D.label_box n) fun Y hY ↦
      Tree.castTree (D.srcVar_arg n Y hY) (D.unfoldSrc (D.arg n Y hY)) := by
  unfold unfoldNode
  rw [WellFounded.fix_eq]
  congr 1
  funext Y hY
  congr 1
  exact D.argTree_unfold n _ _

/-- The tree of the output `b`. -/
def outTree (b : B) : Tree S A b := Tree.castTree (D.srcVar_out b) (D.unfoldSrc (D.out b))

/-- **Equality in `Cart(S)`.** Two term graphs are the same morphism of the free Cartesian
category when every output unfolds to the same tree. -/
def CartEq (D D' : Diagram S A B) : Prop := ∀ b, D.outTree b = D'.outTree b

/-- If no box of `D` is the box of a variable in `A`, neither is any box of its trees. -/
theorem unfoldSrc_avoids (hD : ∀ n, D.label n ∉ A) (s : A ⊕ D.Node) : (D.unfoldSrc s).Avoids := by
  cases s with
  | inl a => trivial
  | inr n =>
    induction n using D.feeds_wf.induction with
    | h n ih =>
      change (D.unfoldNode n).Avoids
      rw [unfoldNode_eq]
      refine ⟨hD n, fun Y hY ↦ ?_⟩
      rw [Tree.avoids_castTree]
      cases h : D.arg n Y hY with
      | inl a => trivial
      | inr m => exact ih m ⟨Y, hY, h⟩

/-- A box with a path to a node appears in the tree of that node. -/
theorem hasBox_unfoldNode {n m : D.Node} (h : ReflTransGen D.Feeds n m) :
    (D.unfoldNode m).HasBox (D.label n) := by
  induction h with
  | refl => rw [unfoldNode_eq]; exact Or.inl rfl
  | @tail _b c _ hbc ih =>
    obtain ⟨Y, hY, harg⟩ := hbc
    rw [unfoldNode_eq]
    refine Or.inr ⟨Y, hY, ?_⟩
    rw [Tree.hasBox_castTree, harg]
    exact ih

/-- If `D` has no box `c_V` at all, none of its trees contains `c_V`. -/
theorem not_hasBox_unfoldSrc {V : S.Var} (hV : ∀ n, D.label n ≠ V) (s : A ⊕ D.Node) :
    ¬ (D.unfoldSrc s).HasBox V := by
  cases s with
  | inl a => exact id
  | inr n =>
    induction n using D.feeds_wf.induction with
    | h n ih =>
      change ¬ (D.unfoldNode n).HasBox V
      rw [unfoldNode_eq]
      rintro (h | ⟨Y, hY, h⟩)
      · exact hV n h
      · rw [Tree.hasBox_castTree] at h
        cases harg : D.arg n Y hY with
        | inl a => rw [harg] at h; exact h
        | inr m => rw [harg] at h; exact ih m ⟨Y, hY, harg⟩ h

/-- **Lemma 66 (4), in the form the proofs of Appendix A.1 use.** In `Cart(S)`, two diagrams
`A → B` that use no box of a variable in `A` are equal. With `A` a set of input variables this is
Lemma 66 (4), since inputs have no box. The general form is Lemma 66 (4) for the model opened at
`A`, which is how Appendix A.1 applies it. -/
theorem cartEq_of_avoids {D D' : Diagram S A B} (hD : ∀ n, D.label n ∉ A)
    (hD' : ∀ n, D'.label n ∉ A) : CartEq D D' := fun _ ↦
  Tree.eq_of_avoids ((Tree.avoids_castTree _ _).2 (D.unfoldSrc_avoids hD _))
    ((Tree.avoids_castTree _ _).2 (D'.unfoldSrc_avoids hD' _))

/-- **Lemma 66 (4).** If every variable of `A` is an input of the signature, there is at most one
morphism `A → B` in `Cart(S)`. -/
theorem cartEq_of_subset_inputs (hA : ∀ a ∈ A, S.IsInput a) (D D' : Diagram S A B) :
    CartEq D D' :=
  cartEq_of_avoids (fun n h ↦ D.label_box n (hA _ h)) (fun n h ↦ D'.label_box n (hA _ h))

/-- Two diagrams differ in `Cart(S)` when the tree of some output of the first contains the box
`c_V`, and the second has no box `c_V` at all. -/
theorem not_cartEq_of_hasBox {D D' : Diagram S A B} {V : S.Var} {b : B} {n m : D.Node}
    (hm : D.out b = Sum.inr m) (hn : D.label n = V) (hnm : ReflTransGen D.Feeds n m)
    (hV : ∀ n', D'.label n' ≠ V) : ¬ CartEq D D' := by
  intro h
  have h1 : (D.outTree b).HasBox V := by
    unfold outTree
    rw [Tree.hasBox_castTree]
    revert hm
    generalize D.out b = s
    rintro rfl
    exact hn ▸ D.hasBox_unfoldNode hnm
  rw [h b] at h1
  unfold outTree at h1
  rw [Tree.hasBox_castTree] at h1
  exact D'.not_hasBox_unfoldSrc hV _ h1

end Diagram

end CompositionalAbstraction.Free
