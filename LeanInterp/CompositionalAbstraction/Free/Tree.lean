import LeanInterp.CompositionalAbstraction.Free.Diagram

/-!
# Equality in the free Cartesian category: unfolding to trees (Appendix A.1, Lemma 66 (4))

In a Cartesian category every box is deterministic: copying the output of a box is the same as
running the box twice. A string diagram is then determined by the tree that each of its outputs
unfolds to. These trees are the terms of `Free/Cartesian.lean`, with inputs given as a set. Two
term graphs are equal in the free Cartesian category `Cart(S)` when every output unfolds to the
same tree (`Diagram.CartEq`). As in `Free/Diagram.lean`, this description serves as the
definition.

## Main declarations

* `Tree`, `Tree.Avoids`, `Tree.HasBox`, `Tree.eq_of_avoids`: trees of boxes, and the fact that a
  tree that uses no box of an input variable is unique.
* `Diagram.unfoldNode`, `Diagram.outTree`, `Diagram.CartEq`: the trees of a term graph, and
  equality in `Cart(S)`.
* `Diagram.cartEq_of_avoids`, `Diagram.cartEq_of_subset_inputs`: Lemma 66 (4), in the general
  form that the proofs of Appendix A.1 use.
* `Diagram.not_cartEq_of_hasBox`: a criterion for two diagrams to differ in `Cart(S)`.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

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
