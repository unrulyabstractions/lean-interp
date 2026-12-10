import LeanInterp.CompositionalAbstraction.Free.TermGraphInterp
import LeanInterp.CompositionalAbstraction.Free.CausalGraph

/-!
# Models of DAGs, revisited (Section 7, the diagram `D(G, V_out)` and Definition 59)

Section 7 of the paper draws a string diagram `D(G, V_out)` from an open DAG `G` with a set of
output vertices `V_out`. It has three kinds of wire:

* a wire `X` for each vertex `X`;
* a wire `e_{X,Y}` for each edge `X → Y`;
* a wire `X^out` for each output `X`.

It has two kinds of box. Each non-input vertex `X` has a box `c_X : Pa(X) → X`, whose inputs are
the edge wires `e_{Y,X}` from its parents. Each vertex `X` has a box `s_X : X → Ch(X)`, whose
outputs are the edge wires `e_{X,Y}` to its children, plus `X^out` when `X` is an output. The
diagram plugs these boxes together along their matching wires. Its inputs are the input vertices
and its outputs are the wires `X^out`.

**Plain intuition.** Each vertex computes its value with `c_X` and then hands it to its children
and to the outside world with `s_X`. A compositional model may choose `s_X` freely: in a
classical model it copies, but a quantum model cannot copy.

**Convention.** We always draw `s_X`, also for an output with no children. The paper's footnote
41 instead omits `s_X` there and identifies `X` with `X^out`. Its diagram is ours with that
`s_X` read as the identity, so nothing is lost.

The open DAG is given by a causal signature (`Free/Cartesian.lean`): a vertex `X` with its
parents `Pa(X)` and a predicate saying which vertices are inputs. The edges are those of
`CausalSignature.Edge`: `Y → X` when `Y` is a parent of a non-input `X`. The box `c_X` takes one
input port for each position of the list `Pa(X)`.

## Main declarations

* `CausalSignature.DAGWire`, `CausalSignature.DAGBox`, `CausalSignature.dagSignature`: the
  signature `S_{D(G, V_out)}`.
* `CausalSignature.dagDiagram`: the diagram `D(G, V_out)` as a term graph.
* `CausalSignature.CompModel`, `CausalSignature.CompModel.channel`: Definition 59 in `Type`, and
  the overall channel `⟦D(G, V_out)⟧`.
-/

namespace CompositionalAbstraction.Free

open BoxSignature

universe u

namespace CausalSignature

/-- The **wire labels of `D(G, V_out)`** (Section 7). -/
inductive DAGWire (S : CausalSignature.{u}) : Type u
  /-- The wire `X` of a vertex: the output of `c_X` and the input of `s_X`. -/
  | var (X : S.Var)
  /-- The wire `e_{X,Y}` of an edge `X → Y`: an output of `s_X` and an input of `c_Y`. -/
  | edge (X Y : S.Var)
  /-- The wire `X^out` of an output vertex: an output of `s_X` and of the diagram. -/
  | out (X : S.Var)

/-- The **boxes of `D(G, V_out)`** (Section 7). -/
inductive DAGBox (S : CausalSignature.{u}) : Type u
  /-- The box `c_X : Pa(X) → X` of a non-input vertex. -/
  | mech (X : S.Var) (h : ¬ S.IsInput X)
  /-- The box `s_X : X → Ch(X)` of a vertex. -/
  | split (X : S.Var)

variable {S : CausalSignature.{u}} (Vout : Set S.Var)

namespace DAGBox

/-- The vertex that a box belongs to. -/
def vertex : S.DAGBox → S.Var
  | .mech X _ => X
  | .split X => X

/-- The input ports of a box. The box `c_X` has one port for each position of the list `Pa(X)`;
the box `s_X` has one port. -/
def In : S.DAGBox → Type u
  | .mech X _ => ULift (Fin (S.parents X).length)
  | .split _ => PUnit

/-- The output ports of a box. The box `c_X` has one port. The box `s_X` has one port for each
child `Y` of `X`, and one more when `X` is an output. -/
def Out : S.DAGBox → Type u
  | .mech _ _ => PUnit
  | .split X => {Y // S.Edge X Y} ⊕ PLift (X ∈ Vout)

/-- The labels of the input ports: the port of `c_X` at position `j` carries `e_{Y,X}` for the
`j`-th parent `Y`, and the port of `s_X` carries `X`. -/
def inLabel : ∀ f : S.DAGBox, f.In → S.DAGWire
  | .mech X _, j => .edge (S.parents X)[j.down] X
  | .split X, _ => .var X

/-- The labels of the output ports: `c_X` outputs `X`, and `s_X` outputs `e_{X,Y}` for each child
`Y` and `X^out` when `X` is an output. -/
def outLabel : ∀ f : S.DAGBox, Out Vout f → S.DAGWire
  | .mech X _, _ => .var X
  | .split X, .inl Y => .edge X Y.val
  | .split X, .inr _ => .out X

end DAGBox

/-- **The signature `S_{D(G, V_out)}`** (Section 7, used in Definition 59): the wire labels and
the boxes of the diagram `D(G, V_out)`. -/
abbrev dagSignature : BoxSignature.{u} where
  Wire := S.DAGWire
  Box := S.DAGBox
  In := DAGBox.In
  Out := DAGBox.Out Vout
  inLabel := DAGBox.inLabel
  outLabel := DAGBox.outLabel Vout

/-- The inputs of `D(G, V_out)`: the wire `X` of each input vertex. -/
abbrev inputLabel (X : {X // S.IsInput X}) : S.DAGWire := .var X.val

/-- The outputs of `D(G, V_out)`: the wire `X^out` of each output vertex. -/
abbrev outputLabel (X : Vout) : S.DAGWire := .out X.val

noncomputable section

/-- The sources inside `D(G, V_out)`. Each box appears exactly once, so a node is just a box. -/
abbrev DAGSource : Type u := (S.dagSignature Vout).Source {X // S.IsInput X} fun _ ↦ PUnit.{u + 1}

open Classical in
/-- The source feeding the input of `s_X`: the diagram input `X` when `X` is an input vertex, and
the output of `c_X` otherwise. -/
def splitSource (X : S.Var) : S.DAGSource Vout :=
  if h : S.IsInput X then .inl ⟨X, h⟩ else .inr ⟨.mech X h, PUnit.unit, PUnit.unit⟩

/-- The source feeding each input port in `D(G, V_out)`. The port of `c_X` for the parent `Y`
reads the output `e_{Y,X}` of `s_Y`. The port of `s_X` reads `splitSource X`. -/
def dagArg : ∀ f : S.DAGBox, PUnit.{u + 1} → f.In → S.DAGSource Vout
  | .mech X h, _, j => .inr ⟨.split (S.parents X)[j.down], PUnit.unit,
      .inl ⟨X, List.getElem_mem _, h⟩⟩
  | .split X, _, _ => splitSource Vout X

/-- The rank of a box in the evaluation order: `c_X` comes just before `s_X`, and both come after
the boxes of the parents of `X`. -/
def DAGBox.rank : S.DAGBox → S.Var × ℕ
  | .mech X _ => (X, 0)
  | .split X => (X, 1)

/-- Every box of `D(G, V_out)` is fed only by boxes of lower rank. -/
theorem dagArg_rank {f g : S.DAGBox} {j : f.In} {p : DAGBox.Out Vout g}
    (h : dagArg Vout f PUnit.unit j = .inr ⟨g, PUnit.unit, p⟩) :
    Prod.Lex S.Edge (· < ·) g.rank f.rank := by
  cases f with
  | mech X hX =>
    cases h
    exact Prod.Lex.left _ _ ⟨List.getElem_mem _, hX⟩
  | split X =>
    simp only [dagArg, splitSource] at h
    split_ifs at h with hX
    cases h
    exact Prod.Lex.right _ Nat.zero_lt_one

/-- **The diagram `D(G, V_out)`** (Section 7), for a finite acyclic signature. Each box `c_X` and
`s_X` appears exactly once. The port of `c_X` for the parent `Y` is fed by the output `e_{Y,X}` of
`s_Y`. The input of `s_X` is fed by the diagram input `X` if `X` is an input vertex, and by `c_X`
otherwise. The output `X^out` of the diagram is fed by the matching output of `s_X`. -/
def dagDiagram [Finite S.Var] (hS : S.IsAcyclic) :
    TermGraph (S.dagSignature Vout) (inputLabel (S := S)) (outputLabel Vout) where
  Node _ := PUnit
  finite := by
    refine Finite.of_injective (β := S.Var ⊕ S.Var)
      (fun q ↦ match q.1 with | .mech X _ => .inl X | .split X => .inr X) ?_
    rintro ⟨f | f, ⟨⟩⟩ ⟨g | g, ⟨⟩⟩ h <;> cases h <;> rfl
  arg := dagArg Vout
  arg_label f _ j := by
    cases f with
    | mech X h => rfl
    | split X =>
      simp only [dagArg, splitSource]
      split_ifs <;> rfl
  out X := .inr ⟨.split X.val, PUnit.unit, .inr ⟨X.property⟩⟩
  out_label _ := rfl
  acyclic := by
    refine Subrelation.wf (r := InvImage (Prod.Lex S.Edge (· < ·)) fun n ↦ n.1.rank) ?_
      (InvImage.wf _ (WellFounded.prod_lex hS wellFounded_lt))
    rintro ⟨g, ⟨⟩⟩ ⟨f, ⟨⟩⟩ ⟨j, p, h⟩
    exact dagArg_rank Vout h

/-! ## Definition 59 in `Type` -/

/-- **A compositional model of `G` with outputs `V_out`** (Definition 59), in the semantics
category `Type`. It is a model of the signature `S_{D(G, V_out)}`: a type of values for each wire
label, and a function for each box. Definition 59 also asks that every box be a channel, that is,
that discarding its outputs equals discarding its inputs. In `Type` every function is a channel,
so the condition always holds. -/
abbrev CompModel : Type (u + 1) := (S.dagSignature Vout).TypeModel.{u, u}

/-- **The overall channel `⟦D(G, V_out)⟧`** of a compositional model (Definition 59): the meaning
of the diagram `D(G, V_out)`, from values on the input vertices to values on the outputs
`X^out`. -/
def CompModel.channel [Finite S.Var] (hS : S.IsAcyclic) (C : S.CompModel Vout)
    (x : ∀ I : {X // S.IsInput X}, C.Val (inputLabel I)) (X : Vout) : C.Val (outputLabel Vout X) :=
  (dagDiagram Vout hS).interp C x X

end

end CausalSignature

end CompositionalAbstraction.Free
