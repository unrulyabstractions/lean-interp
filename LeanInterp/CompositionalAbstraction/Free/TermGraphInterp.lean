import LeanInterp.CompositionalAbstraction.Free.TermGraph

/-!
# The meaning of a term graph in `Type` (Section 7, Definition 59)

A model of a box signature in `Type` gives each wire label a type of values and each box a
function, from the values on its input ports to the values on its output ports. A term graph then
computes a function from the values on its inputs to the values on its outputs: run the nodes in
the order of the wiring (`TermGraph.interp`).

**Plain intuition.** Feed values into the circuit. Each node applies its box to the values on its
input ports and puts the results on its output ports. Read the values off the outputs.

In `Type` every function is a channel: it is total, so discarding its result is discarding its
input. A model of a box signature in `Type` is therefore always a model in the sense of
Definition 59, which asks every box to be a channel.

## Main declarations

* `BoxSignature.TypeModel`: a model of a box signature in `Type`.
* `TermGraph.nodeVal`, `TermGraph.sourceVal`, `TermGraph.interp`: the values of nodes and
  sources, and the meaning of a term graph.
* `TermGraph.Iso.interp_eq`: isomorphic term graphs have the same meaning, so the meaning is
  well defined on morphisms of the free cd-category.
-/

namespace CompositionalAbstraction.Free

universe u v a b

open BoxSignature

namespace BoxSignature

/-- **A model of a box signature in `Type`** (Definition 59 with `C = Type`). Each wire label `w`
gets a type `Val w` of values. Each box `f` gets a function that sends values on its input ports
to values on its output ports. -/
structure TypeModel (Γ : BoxSignature.{u}) where
  /-- The values carried by a wire of each label. -/
  Val : Γ.Wire → Type v
  /-- The function of each box: values on the input ports to values on the output ports. -/
  fn : ∀ f, (∀ j : Γ.In f, Val (Γ.inLabel f j)) → ∀ p : Γ.Out f, Val (Γ.outLabel f p)

namespace TypeModel

variable {Γ : BoxSignature.{u}} (M : Γ.TypeModel.{u, v})

/-- Move a value along an equation of wire labels. -/
def transport {w w' : Γ.Wire} (h : w = w') (x : M.Val w) : M.Val w' := cast (congrArg M.Val h) x

/-- A transported value is the same value, seen at another type. -/
theorem transport_heq {w w' : Γ.Wire} (h : w = w') (x : M.Val w) : HEq (M.transport h x) x :=
  cast_heq _ _

/-- Two transported values agree when the values agree before transport. -/
theorem transport_eq_of_heq {w₁ w₂ w : Γ.Wire} {h₁ : w₁ = w} {h₂ : w₂ = w} {x₁ : M.Val w₁}
    {x₂ : M.Val w₂} (h : HEq x₁ x₂) : M.transport h₁ x₁ = M.transport h₂ x₂ := by
  subst h₁ h₂
  exact eq_of_heq h

/-- Transporting along a reflexive equation does nothing. -/
@[simp] theorem transport_rfl {w : Γ.Wire} (x : M.Val w) : M.transport rfl x = x := rfl

/-- The value carried by a source, given values `x` on the diagram inputs and values `y` on the
output ports of the nodes. -/
def srcVal {ι : Type a} {inp : ι → Γ.Wire} {N : Γ.Box → Type u} (x : ∀ i, M.Val (inp i))
    (y : ∀ g, N g → ∀ p, M.Val (Γ.outLabel g p)) : ∀ s : Γ.Source ι N, M.Val (Source.label inp s)
  | .inl i => x i
  | .inr ⟨g, n, p⟩ => y g n p

end TypeModel

end BoxSignature

namespace TermGraph

variable {Γ : BoxSignature.{u}} {ι : Type a} {κ : Type b} {inp : ι → Γ.Wire}
  {outp : κ → Γ.Wire} (D : TermGraph Γ inp outp) (M : Γ.TypeModel.{u, v})

/-- The value on the input port `j` of node `n`, given the diagram inputs `x` and the values `ih`
of the nodes that feed `n`. -/
def argVal (x : ∀ i, M.Val (inp i)) (n : D.Nodes)
    (ih : ∀ m, D.Feeds m n → ∀ p, M.Val (Γ.outLabel m.1 p)) (j : Γ.In n.1) :
    M.Val (Γ.inLabel n.1 j) :=
  match h : D.arg n.1 n.2 j with
  | .inl i => M.transport (by rw [← D.arg_label, h]; rfl) (x i)
  | .inr ⟨g, m, p⟩ => M.transport (by rw [← D.arg_label, h]; rfl) (ih ⟨g, m⟩ ⟨j, p, h⟩ p)

/-- **The values on the output ports of each node**, at diagram inputs `x`: run the nodes in the
order of the wiring. Each node applies the function of its box to its input ports. -/
def nodeVal (x : ∀ i, M.Val (inp i)) : ∀ n : D.Nodes, ∀ p, M.Val (Γ.outLabel n.1 p) :=
  D.feeds_wf.fix fun n ih ↦ M.fn n.1 (D.argVal M x n ih)

/-- The unfolding equation of `nodeVal`: a node applies its box to its input ports. -/
theorem nodeVal_eq (x : ∀ i, M.Val (inp i)) (n : D.Nodes) :
    D.nodeVal M x n = M.fn n.1 (D.argVal M x n fun m _ ↦ D.nodeVal M x m) :=
  WellFounded.fix_eq _ _ _

/-- The value carried by a source of the diagram at inputs `x`. -/
def sourceVal (x : ∀ i, M.Val (inp i)) (s : Γ.Source ι D.Node) : M.Val (Source.label inp s) :=
  M.srcVal x (fun g n ↦ D.nodeVal M x ⟨g, n⟩) s

/-- A diagram input carries its given value. -/
@[simp] theorem sourceVal_inl (x : ∀ i, M.Val (inp i)) (i : ι) :
    D.sourceVal M x (.inl i) = x i := rfl

/-- An output port carries the value its node puts there. -/
@[simp] theorem sourceVal_inr (x : ∀ i, M.Val (inp i)) (g : Γ.Box) (n : D.Node g) (p : Γ.Out g) :
    D.sourceVal M x (.inr ⟨g, n, p⟩) = D.nodeVal M x ⟨g, n⟩ p := rfl

/-- The value on an input port is the value carried by its source. -/
theorem argVal_eq (x : ∀ i, M.Val (inp i)) (n : D.Nodes) (j : Γ.In n.1) :
    D.argVal M x n (fun m _ ↦ D.nodeVal M x m) j =
      M.transport (D.arg_label n.1 n.2 j) (D.sourceVal M x (D.arg n.1 n.2 j)) := by
  unfold argVal
  split
  · rename_i i h
    apply M.transport_eq_of_heq
    rw [h]
    rfl
  · rename_i g m p h
    apply M.transport_eq_of_heq
    change HEq (D.nodeVal M x ⟨g, m⟩ p) _
    rw [h]
    rfl

/-- **The meaning of a term graph** in `Type`: the function from values on the inputs to values on
the outputs. This is the semantics functor `[-]` of the model, applied to the diagram. -/
def interp (x : ∀ i, M.Val (inp i)) (k : κ) : M.Val (outp k) :=
  M.transport (D.out_label k) (D.sourceVal M x (D.out k))

/-! ## Isomorphic term graphs have the same meaning -/

variable {D}

/-- Renaming a source does not change its value, provided the renaming keeps the value of the
node it may name. The second graph may have other outputs. -/
theorem sourceVal_map_heq {κ' : Type*} {outp' : κ' → Γ.Wire} {D' : TermGraph Γ inp outp'}
    (x : ∀ i, M.Val (inp i)) (e : ∀ f, D.Node f → D'.Node f)
    (s : Γ.Source ι D.Node)
    (hs : ∀ g n p, s = .inr ⟨g, n, p⟩ → D'.nodeVal M x ⟨g, e g n⟩ = D.nodeVal M x ⟨g, n⟩) :
    HEq (D'.sourceVal M x (Source.map id e s)) (D.sourceVal M x s) := by
  rcases s with i | ⟨g, n, p⟩
  · rfl
  · exact heq_of_eq (congrFun (hs g n p rfl) p)

variable {D' : TermGraph Γ inp outp}

/-- An isomorphism keeps the value of every node. -/
theorem Iso.nodeVal_eq (i : Iso D D') (x : ∀ i, M.Val (inp i)) (n : D.Nodes) :
    D'.nodeVal M x ⟨n.1, i.equiv n.1 n.2⟩ = D.nodeVal M x n := by
  induction n using D.feeds_wf.induction with
  | h n ih =>
    rw [TermGraph.nodeVal_eq, TermGraph.nodeVal_eq]
    congr 1
    funext j
    rw [argVal_eq, argVal_eq]
    apply M.transport_eq_of_heq
    rw [i.arg_equiv]
    exact sourceVal_map_heq M x _ _ fun g m p h ↦ ih ⟨g, m⟩ ⟨j, p, h⟩

/-- **Isomorphic term graphs have the same meaning.** So the meaning of a term graph depends only
on its class in the free cd-category. -/
theorem Iso.interp_eq (i : Iso D D') : D'.interp M = D.interp M := by
  funext x k
  apply M.transport_eq_of_heq
  rw [i.out_equiv]
  exact sourceVal_map_heq M x _ _ fun g n _ _ ↦ i.nodeVal_eq M x ⟨g, n⟩

end TermGraph

end CompositionalAbstraction.Free
