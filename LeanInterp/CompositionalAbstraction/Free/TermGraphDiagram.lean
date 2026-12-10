import LeanInterp.CompositionalAbstraction.Free.TermGraphInterp
import LeanInterp.CompositionalAbstraction.Free.DiagramInterp

/-!
# One-output diagrams as term graphs (Section 6.2 and Section 7)

The string diagrams of `Free/Diagram.lean` are term graphs whose every box has one output,
named by its variable: the mechanism `c_V : Pa(V) → V` of a non-input variable `V`. This file
shows that they are a special case of the term graphs of `Free/TermGraph.lean`.

**Plain intuition.** A causal signature is a box signature in which each non-input variable `V`
has one box. The box has one input port for each position of the list of parents of `V`, and one
output port, which carries `V`. A one-output diagram becomes a term graph by sorting its nodes by
box, and its meaning does not change.

## Main declarations

* `CausalSignature.boxSignature`: the box signature of a causal signature.
* `FreeCart.TypeModel.toBoxModel`: a model of a causal signature as a model of its boxes.
* `Diagram.toTermGraph`: the embedding of one-output diagrams into term graphs.
* `Diagram.Iso.toTermGraph`: the embedding keeps isomorphisms, so it respects equality in
  `CD(S)`.
* `Diagram.toTermGraph_interp`: the embedding keeps the meaning in `Type`.
-/

namespace CompositionalAbstraction.Free

universe u

open BoxSignature

/-- **The box signature of a causal signature** (Section 3.1, the signature `S_G`). Its wire
labels are the variables. Each non-input variable `V` has one box `c_V`. Its input ports are the
positions of the list `Pa(V)`, the port at position `j` carrying the `j`-th parent. Its single
output port carries `V`. -/
abbrev CausalSignature.boxSignature (S : CausalSignature.{u}) : BoxSignature.{u} where
  Wire := S.Var
  Box := {V // ¬ S.IsInput V}
  In V := ULift (Fin (S.parents V.val).length)
  Out _ := PUnit
  inLabel V j := (S.parents V.val)[j.down]
  outLabel V _ := V.val

/-- **A model of a causal signature, read as a model of its boxes.** The box `c_V` gets the
mechanism of `V`, with its single output port carrying the result. -/
abbrev FreeCart.TypeModel.toBoxModel {S : CausalSignature.{u}} (M : FreeCart.TypeModel S) :
    S.boxSignature.TypeModel.{u, u} where
  Val := M.Val
  fn V x _ := M.mech V.val V.property fun j ↦ x ⟨j⟩

namespace Diagram

variable {S : CausalSignature.{u}} {A B : Set S.Var}

/-! ## The embedding -/

/-- The copies of the box `c_V` in a one-output diagram: its nodes labelled `V`. -/
def BoxNode (D : Diagram S A B) (V : S.boxSignature.Box) : Type u :=
  {n : D.Node // D.label n = V.val}

/-- A source of a one-output diagram, as a source of the term graph: a node `m` becomes the
single output port of its copy of the box `c_{label m}`. -/
def toSource (D : Diagram S A B) : A ⊕ D.Node → S.boxSignature.Source A D.BoxNode
  | .inl a => .inl a
  | .inr m => .inr ⟨⟨D.label m, D.label_box m⟩, ⟨m, rfl⟩, PUnit.unit⟩

variable (D : Diagram S A B)

/-- The embedding of sources keeps the carried variable. -/
theorem label_toSource (s : A ⊕ D.Node) :
    Source.label Subtype.val (D.toSource s) = D.srcVar s := by
  rcases s with a | m <;> rfl

/-- A source that becomes a node port came from that node. -/
theorem eq_inr_of_toSource_eq {s : A ⊕ D.Node} {g : S.boxSignature.Box} {m : D.BoxNode g}
    {p : PUnit} (h : D.toSource s = .inr ⟨g, m, p⟩) : s = .inr m.val := by
  rcases s with a | m'
  · cases h
  · have := congrArg (fun q : S.boxSignature.Source A D.BoxNode ↦ Sum.elim (fun _ ↦ m')
      (fun q ↦ q.2.1.val) q) h
    exact congrArg Sum.inr this

/-- Every node port of the embedded diagram has the canonical form: a node `n` sits in the fibre
of its own label. -/
theorem port_eq (V : S.boxSignature.Box) (n : D.Node) (h : D.label n = V.val) :
    (⟨V, ⟨n, h⟩, PUnit.unit⟩ : Σ g, D.BoxNode g × S.boxSignature.Out g) =
      ⟨⟨D.label n, D.label_box n⟩, ⟨n, rfl⟩, PUnit.unit⟩ := by
  obtain ⟨V, hV⟩ := V
  dsimp only at h
  subst h
  rfl

/-- Each parent position of a node labelled `V` names a parent of the node's variable. -/
theorem parent_mem {V : S.boxSignature.Box} (n : D.BoxNode V) (j : S.boxSignature.In V) :
    (S.parents V.val)[j.down] ∈ S.parents (D.label n.val) := by
  rw [n.property]
  exact List.getElem_mem _

/-- **The embedding of a one-output diagram as a term graph.** The copies of the box `c_V` are
the nodes labelled `V`. The input port at position `j` of such a node is fed by the source of its
wire `Pa(V)_j`, and each output by its own source. -/
def toTermGraph : TermGraph S.boxSignature (Subtype.val : A → S.Var) (Subtype.val : B → S.Var)
    where
  Node := D.BoxNode
  finite := by
    refine Finite.of_injective (fun q : Σ V, D.BoxNode V ↦ q.2.val) ?_
    rintro ⟨⟨V, hV⟩, n, hn⟩ ⟨⟨V', hV'⟩, n', hn'⟩ (h : n = n')
    subst h
    dsimp only at hn hn'
    subst hn hn'
    rfl
  arg V n j := D.toSource (D.arg n.val _ (D.parent_mem n j))
  arg_label V n j := (D.label_toSource _).trans (D.srcVar_arg _ _ _)
  out b := D.toSource (D.out b)
  out_label b := (D.label_toSource _).trans (D.srcVar_out b)
  acyclic := by
    refine Subrelation.wf (r := InvImage D.Feeds fun q ↦ q.2.val) ?_ (InvImage.wf _ D.feeds_wf)
    rintro m n ⟨j, p, h⟩
    exact ⟨_, _, D.eq_inr_of_toSource_eq h⟩

/-! ## The embedding respects isomorphism -/

variable {D} {D' : Diagram S A B}

/-- An isomorphism of one-output diagrams renames the nodes labelled `V`, for each `V`. -/
def Iso.boxEquiv (i : Iso D D') (V : S.boxSignature.Box) : D.BoxNode V ≃ D'.BoxNode V :=
  i.equiv.subtypeEquiv fun n ↦ by rw [i.label_equiv]

/-- The embedding of sources commutes with renaming nodes. -/
theorem Iso.toSource_map (i : Iso D D') (s : A ⊕ D.Node) :
    D'.toSource (Sum.map id i.equiv s) = Source.map id (fun g ↦ i.boxEquiv g) (D.toSource s) := by
  rcases s with a | m
  · rfl
  · exact congrArg Sum.inr (D'.port_eq _ (i.equiv m) (i.label_equiv m)).symm

/-- **The embedding respects equality in `CD(S)`.** An isomorphism of one-output diagrams gives
an isomorphism of the term graphs they embed to. -/
def Iso.toTermGraph (i : Iso D D') : TermGraph.Iso D.toTermGraph D'.toTermGraph where
  equiv := i.boxEquiv
  arg_equiv V n j :=
    (congrArg D'.toSource (i.arg_equiv n.val _ (D.parent_mem n j)
      (D'.parent_mem (i.boxEquiv V n) j))).trans (i.toSource_map _)
  out_equiv b := (congrArg D'.toSource (i.out_equiv b)).trans (i.toSource_map _)

/-! ## The embedding keeps the meaning -/

variable (D) (M : FreeCart.TypeModel S) (x : ∀ a : A, M.Val a)

/-- The value on the wire `Y` of a node of a one-output diagram is the value carried by its
source. -/
theorem argVal_eq_srcVal (n : D.Node) (Y : S.Var) (hY : Y ∈ S.parents (D.label n)) :
    D.argVal M x n (fun m _ ↦ D.nodeVal M x m) Y hY =
      castVal M (D.srcVar_arg n Y hY) (D.srcVal M x (D.arg n Y hY)) := by
  unfold argVal
  split
  · rename_i a h
    apply eq_of_heq
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    rw [h]
    rfl
  · rename_i m h
    apply eq_of_heq
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    change HEq (D.nodeVal M x m) _
    rw [h]
    rfl

/-- An embedded source carries the same value as the original source, provided the node it may
name has the same value in both diagrams. -/
theorem sourceVal_toSource (s : A ⊕ D.Node)
    (hs : ∀ m, s = .inr m → HEq (D.toTermGraph.nodeVal M.toBoxModel x
      ⟨⟨D.label m, D.label_box m⟩, ⟨m, rfl⟩⟩ PUnit.unit) (D.nodeVal M x m)) :
    HEq (D.toTermGraph.sourceVal M.toBoxModel x (D.toSource s)) (D.srcVal M x s) := by
  rcases s with a | m
  · rfl
  · exact hs m rfl

/-- Each node of the embedded diagram computes the same value as the original node. -/
theorem nodeVal_toTermGraph (n : D.toTermGraph.Nodes) :
    HEq (D.toTermGraph.nodeVal M.toBoxModel x n PUnit.unit) (D.nodeVal M x n.2.val) := by
  induction n using D.toTermGraph.feeds_wf.induction with
  | h n ih =>
    rw [TermGraph.nodeVal_eq, Diagram.nodeVal_eq]
    obtain ⟨⟨V, hV⟩, m, hm⟩ := n
    dsimp only at hm
    subst hm
    apply heq_of_eq
    change M.mech (D.label m) hV _ = M.mech (D.label m) (D.label_box m) _
    congr 1
    funext j
    rw [TermGraph.argVal_eq, argVal_eq_srcVal]
    apply eq_of_heq
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    refine D.sourceVal_toSource M x _ fun m' hm' ↦ ih _ ⟨⟨j⟩, PUnit.unit, ?_⟩
    change D.toSource (D.arg m _ _) = _
    rw [hm']
    rfl

/-- **The embedding keeps the meaning.** A one-output diagram and its term graph compute the same
function in `Type`. -/
theorem toTermGraph_interp : D.toTermGraph.interp M.toBoxModel = D.interp M := by
  funext x b
  apply eq_of_heq
  refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
  exact D.sourceVal_toSource M x _ fun m _ ↦ D.nodeVal_toTermGraph M x _

end Diagram

end CompositionalAbstraction.Free
