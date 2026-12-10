import LeanInterp.CompositionalAbstraction.Free.Diagram

/-!
# The meaning of a string diagram in `Type` (Section 6.2)

A deterministic causal model interprets each box `c_V` as a function, its mechanism. A string
diagram then computes a function from the values on its input wires to the values on its output
wires: run the boxes in the order of the wiring (`Diagram.interp`).

**Plain intuition.** Feed values into the circuit, let each box compute its output from its
inputs, and read the values off the output wires.

The key fact is `Diagram.interp_eq_of_isFixedPoint`. If a total setting of the variables is a
fixed point of the boxes of a diagram, the diagram sends its values on the inputs to its values on
the outputs. Theorem 51 uses this to compare a box image with a solution of the low-level model.

## Main declarations

* `Diagram.nodeVal`, `Diagram.interp`: the value of each node, and the meaning of a diagram.
* `Diagram.IsFixedPoint`, `Diagram.interp_eq_of_isFixedPoint`: every diagram computes a fixed
  point of its boxes.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace Diagram

variable {S : CausalSignature.{u}} {A B : Set S.Var} (D : Diagram S A B)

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

end Diagram

end CompositionalAbstraction.Free
