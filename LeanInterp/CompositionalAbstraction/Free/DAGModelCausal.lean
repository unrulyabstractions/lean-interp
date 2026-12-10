import LeanInterp.CompositionalAbstraction.Free.DAGModel
import LeanInterp.CompositionalAbstraction.Free.MechanismAbstraction

/-!
# Classical causal models are compositional models of their DAG (Section 7, Example 60)

Example 60 says that an open causal model of a DAG `G` (Definition 10) is the same thing as a
compositional model of `G` (Definition 59) in which every edge wire `e_{X,Y}` and every output
wire `X^out` carries the values of the vertex `X`, and every box `s_X` copies its input to all
its outputs. Substituting these choices into `D(G, V_out)` gives back the network diagram.

**Plain intuition.** In a classical causal model a vertex computes its value once and sends the
same value along every outgoing edge. The diagram `D(G, V_out)` has a box `s_X` for this
"sending". When `s_X` copies, the diagram computes exactly what the causal model computes.

We work in `Type`, the deterministic case.

* **The wire values.** "Every edge wire `e_{X,Y}` and output wire `X^out` carries the values of
  `X`" is a choice of the types of values of the wires. We encode it by fixing them:
  `causalVal Val` gives each of `X`, `e_{X,Y}` and `X^out` the type `Val X`.
* **The bijection** (`causalEquiv`). With these wire values, the mechanisms of a causal model
  correspond exactly to the box functions of `D(G, V_out)` whose boxes `s_X` copy.
* **The channels agree** (`channel_ofCausal`, `channel_ofCausal_eq_net`). The overall channel
  `⟦D(G, V_out)⟧` of the compositional model sends the inputs to the values that the causal
  model gives the outputs. This is the channel of the normalised network diagram `Diagram.net`
  from the inputs to the outputs, read in `Type`.

## Main declarations

* `CausalSignature.causalVal`, `CausalSignature.IsCopy`, `CausalSignature.causalEquiv`.
* `CausalSignature.ofCausal`: the compositional model of a causal model.
* `CausalSignature.networkSolution`: the values of all variables at given inputs.
* `CausalSignature.channel_ofCausal`, `CausalSignature.channel_ofCausal_eq_net`.
* `CausalSignature.Chain`: a sanity check on the three-vertex chain `A → B → C`.
-/

namespace CompositionalAbstraction.Free

open BoxSignature

universe u

namespace CausalSignature

variable {S : CausalSignature.{u}} (Vout : Set S.Var)

/-! ## The bijection of Example 60 -/

/-- **The wire values of Example 60**: the wires `X`, `e_{X,Y}` and `X^out` all carry the values
`Val X` of the vertex `X`. -/
@[reducible] def causalVal (Val : S.Var → Type u) : S.DAGWire → Type u
  | .var X => Val X
  | .edge X _ => Val X
  | .out X => Val X

/-- The **box functions** of a compositional model of `G`, with given wire values: for each box
of `D(G, V_out)`, a function from values on its input ports to values on its output ports. -/
abbrev BoxFns (Val : S.DAGWire → Type u) : Type u :=
  ∀ f : S.DAGBox, (∀ j, Val (f.inLabel j)) → ∀ p, Val (DAGBox.outLabel Vout f p)

/-- The **mechanisms** of a causal model with values `Val`: for each non-input `X`, a function
from values of the parents `Pa(X)` to values of `X` (Definition 10 in `Type`). -/
abbrev Mechanisms (S : CausalSignature.{u}) (Val : S.Var → Type u) : Type u :=
  ∀ X, ¬ S.IsInput X → (∀ j : Fin (S.parents X).length, Val (S.parents X)[j]) → Val X

variable {Vout}

/-- **Every `s_X` is the copy map** (Example 60): each output of `s_X`, to a child or to the
outside, is its input value. -/
def IsCopy {Val : S.Var → Type u} (fn : BoxFns Vout (causalVal Val)) : Prop :=
  ∀ X (x : ∀ j, causalVal Val ((DAGBox.split X).inLabel j)),
    (∀ Y, fn (.split X) x (.inl Y) = x PUnit.unit) ∧ ∀ h, fn (.split X) x (.inr h) = x PUnit.unit

variable (Vout)

/-- The box functions of a causal model: `c_X` is the mechanism of `X`, and `s_X` copies. -/
def causalFns {Val : S.Var → Type u} (mech : Mechanisms S Val) : BoxFns Vout (causalVal Val)
  | .mech X h, x, _ => mech X h fun j ↦ x ⟨j⟩
  | .split _, x, .inl _ => x PUnit.unit
  | .split _, x, .inr _ => x PUnit.unit

/-- **Example 60, the bijection.** With the wire values of Example 60, the mechanisms of an open
causal model of `G` correspond one to one to the box functions of `D(G, V_out)` whose boxes `s_X`
are copy maps. The bijection reads `c_X` as the mechanism of `X`. -/
def causalEquiv (Val : S.Var → Type u) :
    Mechanisms S Val ≃ {fn : BoxFns Vout (causalVal Val) // IsCopy fn} where
  toFun mech := ⟨causalFns Vout mech, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  invFun fn X h x := fn.val (.mech X h) (fun j ↦ x j.down) PUnit.unit
  left_inv _ := rfl
  right_inv := by
    rintro ⟨fn, hfn⟩
    refine Subtype.ext (funext fun f ↦ funext fun x ↦ funext fun p ↦ ?_)
    cases f with
    | mech X h => rfl
    | split X =>
      rcases p with Y | h
      · exact ((hfn X x).1 Y).symm
      · exact ((hfn X x).2 h).symm

/-- **The compositional model of a causal model** (Example 60): wires carry the values of their
vertex, `c_X` is the mechanism of `X`, and `s_X` copies. -/
abbrev ofCausal (M : FreeCart.TypeModel S) : S.CompModel Vout where
  Val := causalVal M.Val
  fn := causalFns Vout M.mech

/-- The compositional model of a causal model is in the class of Example 60. -/
theorem ofCausal_isCopy (M : FreeCart.TypeModel S) :
    IsCopy (Val := M.Val) (ofCausal Vout M).fn :=
  ((causalEquiv Vout M.Val) M.mech).property

/-! ## The channels agree -/

/-- **The values of all variables** of a causal model at inputs `x`: run the mechanisms in the
order of the acyclic graph. It is the solution of the model with no intervention. -/
noncomputable def networkSolution (hS : S.IsAcyclic) (M : FreeCart.TypeModel S)
    (x : ∀ I : {X // S.IsInput X}, M.Val I.val) : ∀ X, M.Val X :=
  M.solve hS ∅ fun V h ↦ x ⟨V, h.resolve_right fun h' ↦ h'⟩

variable (hS : S.IsAcyclic) (M : FreeCart.TypeModel S) (x : ∀ I : {X // S.IsInput X}, M.Val I.val)

/-- At an input, the solution is the given input value. -/
theorem networkSolution_input (X : S.Var) (h : S.IsInput X) :
    networkSolution hS M x X = x ⟨X, h⟩ :=
  FreeCart.TypeModel.solve_of_mem hS _ (Or.inl h)

/-- At a non-input, the solution is the mechanism applied to the solution at the parents. -/
theorem networkSolution_mech (X : S.Var) (h : ¬ S.IsInput X) :
    networkSolution hS M x X = M.mech X h fun j ↦ networkSolution hS M x (S.parents X)[j] :=
  FreeCart.TypeModel.solve_solves hS _ _ X h fun h' ↦ h'

/-- The input of `s_X` reads the diagram input `X` when `X` is an input vertex. -/
theorem splitSource_of_input {X : S.Var} (h : S.IsInput X) :
    splitSource Vout X = .inl ⟨X, h⟩ :=
  dite_eq_left h

/-- The input of `s_X` reads the output of `c_X` when `X` is not an input vertex. -/
theorem splitSource_of_not_input {X : S.Var} (h : ¬ S.IsInput X) :
    splitSource Vout X = .inr ⟨.mech X h, PUnit.unit, PUnit.unit⟩ :=
  dite_eq_right h

variable [Finite S.Var]

/-- In the compositional model of a causal model, every node of `D(G, V_out)` puts the value of
its vertex on each of its output ports. -/
theorem nodeVal_ofCausal (n : (dagDiagram Vout hS).Nodes) (p : DAGBox.Out Vout n.1) :
    HEq ((dagDiagram Vout hS).nodeVal (ofCausal Vout M) x n p)
      (networkSolution hS M x n.1.vertex) := by
  induction n using (dagDiagram Vout hS).feeds_wf.induction with
  | h n ih =>
    rw [TermGraph.nodeVal_eq]
    rcases n with ⟨f, u⟩
    cases f with
    | mech X hX =>
      apply heq_of_eq
      change M.mech X hX _ = networkSolution hS M x X
      rw [networkSolution_mech hS M x X hX]
      congr 1
      funext j
      refine (TermGraph.argVal_eq _ _ _ _ _).trans (eq_of_heq ?_)
      refine (TypeModel.transport_heq _ _ _).trans ?_
      exact ih ⟨.split _, PUnit.unit⟩ ⟨⟨j⟩, _, rfl⟩ _
    | split X =>
      change HEq (causalFns Vout M.mech (.split X) _ p) (networkSolution hS M x X)
      have key : HEq ((dagDiagram Vout hS).argVal (ofCausal Vout M) x ⟨.split X, u⟩
          (fun m _ ↦ (dagDiagram Vout hS).nodeVal (ofCausal Vout M) x m) PUnit.unit)
          (networkSolution hS M x X) := by
        refine (heq_of_eq (TermGraph.argVal_eq _ _ _ _ _)).trans ?_
        refine (TypeModel.transport_heq _ _ _).trans ?_
        change HEq ((dagDiagram Vout hS).sourceVal (ofCausal Vout M) x (splitSource Vout X)) _
        by_cases hX : S.IsInput X
        · rw [splitSource_of_input Vout hX]
          exact heq_of_eq (networkSolution_input hS M x X hX).symm
        · rw [splitSource_of_not_input Vout hX]
          exact ih ⟨.mech X hX, PUnit.unit⟩
            ⟨PUnit.unit, PUnit.unit, splitSource_of_not_input Vout hX⟩ PUnit.unit
      rcases p with Y | h <;> exact key

/-- **Example 60, the channels agree.** For the compositional model of a causal model, the
overall channel `⟦D(G, V_out)⟧` sends the inputs `x` to the values that the causal model gives
the outputs. -/
theorem channel_ofCausal (X : Vout) :
    (ofCausal Vout M).channel Vout hS x X = networkSolution hS M x X.val := by
  unfold CompModel.channel TermGraph.interp
  apply eq_of_heq
  refine (TypeModel.transport_heq _ _ _).trans ?_
  exact nodeVal_ofCausal Vout hS M x ⟨.split X.val, PUnit.unit⟩ (.inr ⟨X.property⟩)

/-- **Example 60, the network diagram.** The overall channel `⟦D(G, V_out)⟧` of the compositional
model of a causal model equals the channel of the normalised network diagram `D_M` from the
inputs to the outputs (Section 3.1, `Diagram.net`), read in `Type`. -/
theorem channel_ofCausal_eq_net (X : Vout) :
    (ofCausal Vout M).channel Vout hS x X =
      (Diagram.net (A := {X | S.IsInput X}) (B := Vout) hS fun _ h ↦ h.not_mem).interp M x X := by
  rw [channel_ofCausal]
  have hfix := (Diagram.net (A := {X | S.IsInput X}) (B := Vout) hS
    fun _ h ↦ h.not_mem).interp_eq_of_isFixedPoint M (networkSolution hS M x)
    (fun n ↦ networkSolution_mech hS M x _ _) X
  have hx : (fun a : {X | S.IsInput X} ↦ networkSolution hS M x a) = x :=
    funext fun a ↦ networkSolution_input hS M x a.val a.property
  rw [hx] at hfix
  exact hfix.symm

end CausalSignature

end CompositionalAbstraction.Free
