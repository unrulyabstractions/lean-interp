import Mathlib.Logic.Equiv.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Term graphs with many-output boxes (Section 7, Definitions 58 and 59)

Section 7 of the paper draws diagrams whose boxes may have several outputs. The box
`s_X : X → Ch(X)` of the diagram `D(G, V_out)` sends one wire to one wire per child of `X`. The
term graphs of `Free/Diagram.lean` cannot express this: each of their boxes has exactly one
output, named by its variable. This file generalizes them.

**Plain intuition.** A box signature lists the kinds of wire and the kinds of box. Each box has
a family of input ports and a family of output ports, and each port carries a wire label. A
term graph is a circuit built from copies of these boxes. Each input port of a box, and each
output of the circuit, is plugged into a **source**: an input of the circuit or an output port
of a box. A source may feed many ports (copying) or none (discarding). The wiring has no cycles.

This is Fritz and Liang's description of the morphisms of the free cd-category on a signature
(arXiv:2204.02284). Two term graphs are the same morphism of the free cd-category when they
differ only by a renaming of their nodes (`TermGraph.Iso`). As in `Free/Diagram.lean`, we use this
description as the definition and do not prove its universal property.

## The encoding

* The nodes come **sorted by box**: `Node f` is the type of copies of the box `f`. A renaming of
  nodes is then a family of bijections `Node f ≃ Node' f`, one per box, and a renamed node keeps
  its ports on the nose. This avoids transporting ports along equations of boxes.
* The boundary of a term graph is given by index types with labels, `inp : ι → Wire` and
  `outp : κ → Wire`. Lists of wires are the case `ι = Fin n`, used for the category in
  `Free/TermGraphCategory.lean`. Sets of variables are the case used by `Free/Diagram.lean`.

## Main declarations

* `BoxSignature`: wire labels, boxes, and the labelled input and output ports of each box.
* `BoxSignature.Source`, `Source.label`, `Source.subst`, `Source.map`: sources of wires.
* `TermGraph`: a term graph between two labelled boundaries.
* `TermGraph.Iso`, `TermGraph.setoid`: equality in the free cd-category.
-/

namespace CompositionalAbstraction.Free

universe u a b c

/-- A **box signature** (Section 7, the signature `S_D` of a diagram `D`). It lists the wire
labels and the boxes. Each box `f` has a type of input ports and a type of output ports, and each
port carries a wire label. A box `f` with inputs labelled `A_1, ..., A_n` and outputs labelled
`B_1, ..., B_m` stands for a generating morphism `A_1 ⊗ ... ⊗ A_n → B_1 ⊗ ... ⊗ B_m`. -/
structure BoxSignature where
  /-- The wire labels: the objects that generate the types. -/
  Wire : Type u
  /-- The boxes: the generating morphisms. -/
  Box : Type u
  /-- The input ports of each box. -/
  In : Box → Type u
  /-- The output ports of each box. -/
  Out : Box → Type u
  /-- The wire label of each input port. -/
  inLabel : ∀ f, In f → Wire
  /-- The wire label of each output port. -/
  outLabel : ∀ f, Out f → Wire

namespace BoxSignature

/-- A **source** inside a term graph with inputs `ι` and nodes `N`: either an input `i` of the
diagram (`Sum.inl i`), or the output port `p` of a node `n` that is a copy of the box `g`
(`Sum.inr ⟨g, n, p⟩`). Every wire of a term graph starts at a source. -/
abbrev Source (Γ : BoxSignature.{u}) (ι : Type a) (N : Γ.Box → Type u) : Type (max a u) :=
  ι ⊕ Σ g, N g × Γ.Out g

variable {Γ : BoxSignature.{u}} {ι : Type a} {ι' : Type b} {ι'' : Type c}
  {N N' N'' : Γ.Box → Type u}

namespace Source

/-- The wire label carried by a source: the label of the diagram input, or the label of the
output port. -/
def label (inp : ι → Γ.Wire) : Γ.Source ι N → Γ.Wire :=
  Sum.elim inp fun q ↦ Γ.outLabel q.1 q.2.2

/-- A diagram input carries its own label. -/
@[simp] theorem label_inl (inp : ι → Γ.Wire) (i : ι) :
    Source.label inp (Sum.inl i : Γ.Source ι N) = inp i := rfl

/-- An output port carries the label of that port. -/
@[simp] theorem label_inr (inp : ι → Γ.Wire) (g : Γ.Box) (n : N g) (p : Γ.Out g) :
    Source.label inp (Sum.inr ⟨g, n, p⟩ : Γ.Source ι N) = Γ.outLabel g p := rfl

/-- **Substitution** in a source. Each diagram input `i` becomes the source `σ i`, and each node
`n` of box `g` is renamed to `e g n`. Gluing two term graphs end to end uses this: the inputs of
the second graph become the sources that feed the outputs of the first. -/
def subst (σ : ι → Γ.Source ι' N') (e : ∀ g, N g → N' g) : Γ.Source ι N → Γ.Source ι' N'
  | .inl i => σ i
  | .inr ⟨g, n, p⟩ => .inr ⟨g, e g n, p⟩

/-- **Renaming** a source: rename the diagram inputs by `φ` and the nodes by `e`. -/
def map (φ : ι → ι') (e : ∀ g, N g → N' g) (s : Γ.Source ι N) : Γ.Source ι' N' :=
  Source.subst (fun i ↦ .inl (φ i)) e s

/-- Substitution replaces a diagram input by its source. -/
@[simp] theorem subst_inl (σ : ι → Γ.Source ι' N') (e : ∀ g, N g → N' g) (i : ι) :
    Source.subst σ e (Sum.inl i : Γ.Source ι N) = σ i := rfl

/-- Substitution renames the node of an output port. -/
@[simp] theorem subst_inr (σ : ι → Γ.Source ι' N') (e : ∀ g, N g → N' g) (g : Γ.Box) (n : N g)
    (p : Γ.Out g) : Source.subst σ e (Sum.inr ⟨g, n, p⟩ : Γ.Source ι N) =
      (.inr ⟨g, e g n, p⟩ : Γ.Source ι' N') := rfl

/-- Renaming renames a diagram input. -/
@[simp] theorem map_inl (φ : ι → ι') (e : ∀ g, N g → N' g) (i : ι) :
    Source.map φ e (Sum.inl i : Γ.Source ι N) = (.inl (φ i) : Γ.Source ι' N') := rfl

/-- Renaming renames the node of an output port. -/
@[simp] theorem map_inr (φ : ι → ι') (e : ∀ g, N g → N' g) (g : Γ.Box) (n : N g)
    (p : Γ.Out g) : Source.map φ e (Sum.inr ⟨g, n, p⟩ : Γ.Source ι N) =
      (.inr ⟨g, e g n, p⟩ : Γ.Source ι' N') := rfl

/-- Substitution keeps labels, provided each substituted source carries the label of the input
it replaces. -/
theorem label_subst {inp : ι → Γ.Wire} {inp' : ι' → Γ.Wire} {σ : ι → Γ.Source ι' N'}
    (hσ : ∀ i, Source.label inp' (σ i) = inp i) (e : ∀ g, N g → N' g) (s : Γ.Source ι N) :
    Source.label inp' (Source.subst σ e s) = Source.label inp s := by
  rcases s with i | ⟨g, n, p⟩
  · exact hσ i
  · rfl

/-- Renaming a source reads its label through the renaming of the inputs. -/
theorem label_map (inp' : ι' → Γ.Wire) (φ : ι → ι') (e : ∀ g, N g → N' g) (s : Γ.Source ι N) :
    Source.label inp' (Source.map φ e s) = Source.label (inp' ∘ φ) s :=
  label_subst (fun _ ↦ rfl) e s

/-- Renaming the nodes only keeps labels. -/
@[simp] theorem label_map_id (inp : ι → Γ.Wire) (e : ∀ g, N g → N' g) (s : Γ.Source ι N) :
    Source.label inp (Source.map id e s) = Source.label inp s :=
  label_subst (fun _ ↦ rfl) e s

/-- Renaming by identities changes nothing. -/
@[simp] theorem map_id_id (s : Γ.Source ι N) : Source.map id (fun _ ↦ id) s = s := by
  rcases s with i | ⟨g, n, p⟩ <;> rfl

/-- Renaming twice is renaming once by the composite. -/
theorem map_map (φ : ι → ι') (φ' : ι' → ι'') (e : ∀ g, N g → N' g) (e' : ∀ g, N' g → N'' g)
    (s : Γ.Source ι N) :
    Source.map φ' e' (Source.map φ e s) = Source.map (φ' ∘ φ) (fun g ↦ e' g ∘ e g) s := by
  rcases s with i | ⟨g, n, p⟩ <;> rfl

/-- Renaming after a substitution is a substitution. -/
theorem map_subst {ι''' : Type a} {N''' : Γ.Box → Type u} (σ : ι → Γ.Source ι' N')
    (e : ∀ g, N g → N' g) (φ : ι' → ι''') (e' : ∀ g, N' g → N''' g) (s : Γ.Source ι N) :
    Source.map φ e' (Source.subst σ e s) =
      Source.subst (fun i ↦ Source.map φ e' (σ i)) (fun g ↦ e' g ∘ e g) s := by
  rcases s with i | ⟨g, n, p⟩ <;> rfl

/-- A renamed source is an output port exactly when the original one is. -/
theorem map_eq_inr_iff {φ : ι → ι'} {e : ∀ g, N g → N' g} {s : Γ.Source ι N} {g : Γ.Box}
    {n : N g} {p : Γ.Out g} (he : Function.Injective (e g)) :
    Source.map φ e s = .inr ⟨g, e g n, p⟩ ↔ s = .inr ⟨g, n, p⟩ := by
  constructor
  · rcases s with i | ⟨g', n', p'⟩
    · simp
    · intro h
      simp only [Source.map, subst_inr, Sum.inr.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [heq_eq_eq, Prod.mk.injEq] at h
      rw [he h.1, h.2]
  · rintro rfl; rfl

end Source

/-- Which family a node of a sum of two node families lies in. Composition and tensor of term
graphs put the nodes of two graphs side by side in this way. -/
def sumSide : (Σ f, N f ⊕ N' f) → (Σ f, N f) ⊕ (Σ f, N' f)
  | ⟨f, .inl n⟩ => .inl ⟨f, n⟩
  | ⟨f, .inr n⟩ => .inr ⟨f, n⟩

/-- Sorting nodes by family loses nothing. -/
theorem sumSide_injective : Function.Injective (sumSide (N := N) (N' := N')) := by
  rintro ⟨f, n | n⟩ ⟨f', n' | n'⟩ h <;> simp only [sumSide] at h <;> cases h <;> rfl

end BoxSignature

open BoxSignature

/-- A **term graph** from the boundary `inp : ι → Wire` to the boundary `outp : κ → Wire`, built
from the boxes of the signature `Γ` (Fritz and Liang's description of a string diagram).

It has finitely many nodes, sorted by box: `Node f` holds the copies of the box `f`. Every input
port `j` of a node `n` is fed by a source `arg f n j`, and every output `k` of the diagram by a
source `out k`. A source carries the label of the port it feeds. Following sources backwards
always stops: the wiring has no cycles. Copying is a source that feeds several ports; discarding
is a source that feeds none. -/
structure TermGraph (Γ : BoxSignature.{u}) {ι : Type a} {κ : Type b} (inp : ι → Γ.Wire)
    (outp : κ → Γ.Wire) where
  /-- The copies of each box in the diagram. -/
  Node : Γ.Box → Type u
  /-- A diagram has finitely many nodes. -/
  [finite : Finite (Σ f, Node f)]
  /-- The source feeding the input port `j` of the node `n`, a copy of the box `f`. -/
  arg : ∀ f, Node f → Γ.In f → Γ.Source ι Node
  /-- The source of an input port carries the label of that port. -/
  arg_label : ∀ f n j, Source.label inp (arg f n j) = Γ.inLabel f j
  /-- The source feeding the output `k` of the diagram. -/
  out : κ → Γ.Source ι Node
  /-- The source of an output carries the label of that output. -/
  out_label : ∀ k, Source.label inp (out k) = outp k
  /-- The wiring has no cycles: following sources backwards always stops. -/
  acyclic : WellFounded fun m n : (Σ f, Node f) ↦ ∃ j p, arg n.1 n.2 j = .inr ⟨m.1, m.2, p⟩

attribute [instance] TermGraph.finite

namespace TermGraph

variable {Γ : BoxSignature.{u}} {ι : Type a} {κ : Type b} {inp : ι → Γ.Wire}
  {outp : κ → Γ.Wire}

/-- All nodes of a term graph, each paired with its box. -/
abbrev Nodes (D : TermGraph Γ inp outp) : Type u := Σ f, D.Node f

/-- Node `m` **feeds** node `n`: some output port of `m` is wired into an input port of `n`. -/
def Feeds (D : TermGraph Γ inp outp) (m n : D.Nodes) : Prop :=
  ∃ j p, D.arg n.1 n.2 j = .inr ⟨m.1, m.2, p⟩

/-- Feeding is well-founded: the diagram has no cycles. -/
theorem feeds_wf (D : TermGraph Γ inp outp) : WellFounded D.Feeds := D.acyclic

/-- An **isomorphism of term graphs**: for each box, a bijection between the copies of that box in
the two diagrams, which keeps every wire. In the free cd-category, isomorphic term graphs are the
same morphism (Fritz and Liang). -/
structure Iso (D D' : TermGraph Γ inp outp) where
  /-- The renaming of the copies of each box. -/
  equiv : ∀ f, D.Node f ≃ D'.Node f
  /-- The renaming keeps the source of every input port. -/
  arg_equiv : ∀ f n j, D'.arg f (equiv f n) j = Source.map id (fun g ↦ equiv g) (D.arg f n j)
  /-- The renaming keeps the source of every output. -/
  out_equiv : ∀ k, D'.out k = Source.map id (fun g ↦ equiv g) (D.out k)

namespace Iso

variable {D D' D'' : TermGraph Γ inp outp}

/-- Every term graph is isomorphic to itself. -/
def refl (D : TermGraph Γ inp outp) : Iso D D where
  equiv _ := Equiv.refl _
  arg_equiv _ _ _ := (Source.map_id_id _).symm
  out_equiv _ := (Source.map_id_id _).symm

/-- The inverse of an isomorphism. -/
def symm (i : Iso D D') : Iso D' D where
  equiv f := (i.equiv f).symm
  arg_equiv f n j := by
    have key := i.arg_equiv f ((i.equiv f).symm n) j
    rw [Equiv.apply_symm_apply] at key
    rw [key, Source.map_map]
    conv_lhs => rw [← Source.map_id_id (D.arg f _ j)]
    congr 1
    funext g
    exact ((i.equiv g).symm_comp_self).symm
  out_equiv k := by
    rw [i.out_equiv k, Source.map_map]
    conv_lhs => rw [← Source.map_id_id (D.out k)]
    congr 1
    funext g
    exact ((i.equiv g).symm_comp_self).symm

/-- The composite of two isomorphisms. -/
def trans (i : Iso D D') (i' : Iso D' D'') : Iso D D'' where
  equiv f := (i.equiv f).trans (i'.equiv f)
  arg_equiv f n j := by
    simp only [Equiv.trans_apply]
    rw [i'.arg_equiv, i.arg_equiv, Source.map_map]
    rfl
  out_equiv k := by
    rw [i'.out_equiv, i.out_equiv, Source.map_map]
    rfl

end Iso

/-- **Equality in the free cd-category**: two term graphs are the same morphism when they are
isomorphic. This relation is an equivalence. -/
instance setoid : Setoid (TermGraph Γ inp outp) where
  r D D' := Nonempty (Iso D D')
  iseqv := ⟨fun D ↦ ⟨Iso.refl D⟩, fun ⟨i⟩ ↦ ⟨i.symm⟩, fun ⟨i⟩ ⟨i'⟩ ↦ ⟨i.trans i'⟩⟩

end TermGraph

end CompositionalAbstraction.Free
