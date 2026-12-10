import LeanInterp.CompositionalAbstraction.Free.Diagram

/-!
# Functors between free structure categories, by substitution (Section 6.2)

A mechanism-level abstraction sends each high-level box `c_X` to a low-level diagram
`π^S(c_X) : π(Pa(X)) → π(X)` (Equation (50)), and then "freely extends" this to a functor
`π^S` from high-level diagrams to low-level diagrams. A functor out of a free category is
determined by what it does to the generating boxes, so `π^S` of a diagram is obtained by
**substitution**: replace every copy of a box `c_X` by a copy of the diagram `π^S(c_X)`, and every
wire `X` by the bundle of wires `π(X)`.

**Plain intuition.** Think of each high-level box as a black box, and of `π^S(c_X)` as the
circuit inside it. Substitution opens every black box and splices in its circuit.

## Encoding

* A **cell map** `cell : V_L → Option V_H` gives each low-level variable at most one high-level
  owner. The cell of a set `P` of high-level variables is `π(P) = {v | cell v ∈ P}`, a disjoint
  union of the cells of its members.
* A **box map** gives, for each non-input high-level variable `X`, a low-level diagram
  `π(Pa(X)) → π({X})`.
* `Diagram.subst F D` is the substituted diagram. Its nodes are pairs `(n, k)` of a node `n` of
  `D` and a node `k` of the diagram `F` assigns to the box of `n`.

That `π^S` is a functor (it respects composition and the copy and discard maps) is the universal
property of the free categories, which our term model takes as given (see `Free/Diagram.lean`).
We define `π^S` on term graphs by substitution and prove the facts about it that Appendix A.1
uses: which boxes the result contains, and which of them feed which.

## Main declarations

* `cellSet`: the cell `π(P)` of a set of high-level variables.
* `BoxMap`: the images `π^S(c_X)` of the boxes.
* `Diagram.subst`: the diagram `π^S(D)`.
* `Diagram.subst_feeds_inner`, `Diagram.subst_feeds_cross`, `Diagram.subst_out_eq`: how the
  wiring of `π^S(D)` comes from the wiring of `D` and of the box images.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

variable {SL SH : CausalSignature.{u}} (cell : SL.Var → Option SH.Var)

/-- The **cell** `π(P)` of a set of high-level variables: the low-level variables whose owner
lies in `P` (Equation (14)). -/
def cellSet (P : Set SH.Var) : Set SL.Var := {v | ∃ X ∈ P, cell v = some X}

variable {cell}

/-- A low-level variable lies in the cell of `{X}` exactly when its owner is `X`. -/
@[simp] theorem mem_cellSet_singleton {X : SH.Var} {v : SL.Var} :
    v ∈ cellSet cell {X} ↔ cell v = some X := by
  simp [cellSet]

/-- The owner of a variable in the cell `π(P)`. -/
def owner {P : Set SH.Var} (w : cellSet cell P) : SH.Var :=
  (cell w.val).get (by obtain ⟨X, -, h⟩ := w.property; simp [h])

/-- The owner of a variable is its cell. -/
theorem cell_owner {P : Set SH.Var} (w : cellSet cell P) : cell w.val = some (owner w) :=
  Option.eq_some_of_isSome _

/-- The owner of a variable in `π(P)` lies in `P`. -/
theorem owner_mem {P : Set SH.Var} (w : cellSet cell P) : owner w ∈ P := by
  obtain ⟨X, hX, h⟩ := w.property
  have := (cell_owner w).symm.trans h
  rw [Option.some_injective _ this]
  exact hX

/-- The owner of a variable in the cell of the parents of `X` is a parent of `X`. -/
theorem owner_mem_parents {X : SH.Var} (w : cellSet cell (SH.parentSet X)) :
    owner w ∈ SH.parents X :=
  owner_mem w

/-- The owner of a variable is the high-level variable that its cell names. -/
theorem owner_eq {P : Set SH.Var} (w : cellSet cell P) {X : SH.Var} (h : cell w.val = some X) :
    owner w = X :=
  Option.some_injective _ ((cell_owner w).symm.trans h)

variable (cell) in
/-- A **box map**: for each non-input high-level variable `X`, the low-level diagram
`π^S(c_X) : π(Pa(X)) → π(X)` that implements the box `c_X` (Equation (50)). -/
abbrev BoxMap (SL SH : CausalSignature.{u}) (cell : SL.Var → Option SH.Var) :=
  ∀ X, ¬ SH.IsInput X → Diagram SL (cellSet cell (SH.parentSet X)) (cellSet cell {X})

namespace Diagram

variable (F : BoxMap SL SH cell) {A B : Set SH.Var} (D : Diagram SH A B)

/-- The box image of node `n`: the diagram `π^S(c_V)` for the label `V` of `n`. -/
abbrev img (n : D.Node) := F (D.label n) (D.label_box n)

/-- The nodes of the substituted diagram: a node `n` of `D` together with a node of its box
image. -/
abbrev SubstNode := Σ n : D.Node, (D.img F n).Node

/-- The sources of the substituted diagram. -/
abbrev SubstSrc := cellSet cell A ⊕ D.SubstNode F

/-- The variable carried by a source of the substituted diagram. -/
def substVar : D.SubstSrc F → SL.Var :=
  Sum.elim Subtype.val fun p ↦ (D.img F p.1).label p.2

/-- Follow a high-level source `s` to the low-level wire `v` of its cell. An input `a ∈ A` gives
the input wire `v` of `π(A)`. A node is handed to `ih`, which looks inside its box image. -/
def resolveVia (P : D.Node → Prop)
    (ih : ∀ m, P m → ∀ v, cell v = some (D.label m) → D.SubstSrc F) :
    (s : A ⊕ D.Node) → (∀ m, s = Sum.inr m → P m) → ∀ v, cell v = some (D.srcVar s) →
      D.SubstSrc F
  | .inl a, _, v, hv => Sum.inl ⟨v, a.val, a.property, hv⟩
  | .inr m, h, v, hv => ih m (h m rfl) v hv

/-- Read a source of the box image of node `m` as a source of the substituted diagram. A node of
the image stays in the copy of `m`. An input wire `w ∈ π(Pa(V))` is followed back through the
source that feeds the parent `owner w` of `m` in `D`. -/
def substArg (m : D.Node) (ih : ∀ m', D.Feeds m' m → ∀ v, cell v = some (D.label m') →
    D.SubstSrc F) : cellSet cell (SH.parentSet (D.label m)) ⊕ (D.img F m).Node → D.SubstSrc F
  | .inr k => Sum.inr ⟨m, k⟩
  | .inl w => D.resolveVia F (D.Feeds · m) ih (D.arg m (owner w) (owner_mem_parents w))
      (fun _ h ↦ ⟨_, _, h⟩) w.val (by rw [D.srcVar_arg]; exact cell_owner w)

/-- Follow the low-level wire `v` of the cell of node `m` to its source in the substituted
diagram: the source of the output `v` of the box image of `m`. -/
def resolveNode : ∀ m : D.Node, ∀ v, cell v = some (D.label m) → D.SubstSrc F :=
  D.feeds_wf.fix fun m ih v hv ↦
    D.substArg F m ih ((D.img F m).out ⟨v, mem_cellSet_singleton.2 hv⟩)

/-- The unfolding equation of `resolveNode`. -/
theorem resolveNode_eq (m : D.Node) (v : SL.Var) (hv : cell v = some (D.label m)) :
    D.resolveNode F m v hv = D.substArg F m (fun m' _ ↦ D.resolveNode F m')
      ((D.img F m).out ⟨v, mem_cellSet_singleton.2 hv⟩) := by
  unfold resolveNode
  rw [WellFounded.fix_eq]

/-- Follow the low-level wire `v` of the cell of a high-level source to its source in the
substituted diagram. -/
def resolveSrc (s : A ⊕ D.Node) (v : SL.Var) (hv : cell v = some (D.srcVar s)) : D.SubstSrc F :=
  D.resolveVia F (fun _ ↦ True) (fun m _ ↦ D.resolveNode F m) s (fun _ _ ↦ trivial) v hv

/-- Following a wire of a node source is following it inside the node's box image. -/
theorem resolveSrc_inr (m : D.Node) (v : SL.Var) (hv : cell v = some (D.srcVar (Sum.inr m))) :
    D.resolveSrc F (Sum.inr m) v hv = D.resolveNode F m v hv := rfl

/-- Following the wire `v` of an input source gives the input wire `v`. -/
theorem resolveSrc_inl (a : A) (v : SL.Var) (hv : cell v = some a.val) :
    D.resolveSrc F (Sum.inl a) v hv = Sum.inl ⟨v, a.val, a.property, hv⟩ := rfl

/-- `resolveVia` does not depend on the side condition it carries. -/
theorem resolveVia_eq_resolveSrc (m : D.Node) (s : A ⊕ D.Node)
    (h : ∀ m', s = Sum.inr m' → D.Feeds m' m) (v : SL.Var) (hv : cell v = some (D.srcVar s)) :
    D.resolveVia F (D.Feeds · m) (fun m' _ ↦ D.resolveNode F m') s h v hv =
      D.resolveSrc F s v hv := by
  cases s <;> rfl

/-- The source of the input wire `w` of a box image, in the substituted diagram. -/
theorem substArg_inl (m : D.Node) (w : cellSet cell (SH.parentSet (D.label m))) :
    D.substArg F m (fun m' _ ↦ D.resolveNode F m') (Sum.inl w) =
      D.resolveSrc F (D.arg m (owner w) (owner_mem_parents w)) w.val
        (by rw [D.srcVar_arg]; exact cell_owner w) :=
  D.resolveVia_eq_resolveSrc F m _ _ _ _

/-- A resolved source carries the low-level variable it was asked for, provided this holds for
the node that the high-level source names. -/
theorem substVar_resolveSrc_of (s : A ⊕ D.Node)
    (hs : ∀ m, s = Sum.inr m → ∀ v hv, D.substVar F (D.resolveNode F m v hv) = v)
    (v : SL.Var) (hv : cell v = some (D.srcVar s)) : D.substVar F (D.resolveSrc F s v hv) = v := by
  cases s with
  | inl a => rfl
  | inr m => exact hs m rfl v hv

/-- Every resolved source carries the low-level variable it was asked for. -/
theorem substVar_resolveNode (m : D.Node) (v : SL.Var) (hv : cell v = some (D.label m)) :
    D.substVar F (D.resolveNode F m v hv) = v := by
  induction m using D.feeds_wf.induction generalizing v with
  | h m ih =>
    rw [resolveNode_eq]
    have hout := (D.img F m).srcVar_out ⟨v, mem_cellSet_singleton.2 hv⟩
    generalize (D.img F m).out ⟨v, mem_cellSet_singleton.2 hv⟩ = x at hout
    cases x with
    | inr k => exact hout
    | inl w =>
      simp only [srcVar_inl] at hout
      subst hout
      rw [substArg_inl]
      exact D.substVar_resolveSrc_of F _ (fun m' hm' v hv ↦ ih m' ⟨_, _, hm'⟩ v hv) _ _

/-- Every resolved source carries the low-level variable it was asked for. -/
theorem substVar_resolveSrc (s : A ⊕ D.Node) (v : SL.Var) (hv : cell v = some (D.srcVar s)) :
    D.substVar F (D.resolveSrc F s v hv) = v :=
  D.substVar_resolveSrc_of F s (fun m _ ↦ D.substVar_resolveNode F m) v hv

/-- A source of a box image keeps its variable in the substituted diagram. -/
theorem substVar_substArg (m : D.Node) (x : cellSet cell (SH.parentSet (D.label m)) ⊕
    (D.img F m).Node) :
    D.substVar F (D.substArg F m (fun m' _ ↦ D.resolveNode F m') x) = (D.img F m).srcVar x := by
  cases x with
  | inr k => rfl
  | inl w => rw [substArg_inl, substVar_resolveSrc]; rfl

/-- A resolved source that is a node comes from a node source. -/
theorem resolveSrc_eq_inr {s : A ⊕ D.Node} {v : SL.Var} {hv : cell v = some (D.srcVar s)}
    {p : D.SubstNode F} (h : D.resolveSrc F s v hv = Sum.inr p) :
    ∃ m, ∃ hm : s = Sum.inr m, D.resolveNode F m v (by rw [← D.srcVar_inr, ← hm]; exact hv) =
      Sum.inr p := by
  cases s with
  | inl a => cases h
  | inr m => exact ⟨m, rfl, h⟩

/-- If following a wire of node `m₀` ends at a node of the copy of `m`, then `m` feeds `m₀`
through a chain of nodes of `D`. -/
theorem resolveNode_eq_inr {m₀ : D.Node} {v : SL.Var} {hv : cell v = some (D.label m₀)}
    {p : D.SubstNode F} (h : D.resolveNode F m₀ v hv = Sum.inr p) :
    ReflTransGen D.Feeds p.1 m₀ := by
  induction m₀ using D.feeds_wf.induction generalizing v with
  | h m₀ ih =>
    rw [resolveNode_eq] at h
    generalize (D.img F m₀).out ⟨v, mem_cellSet_singleton.2 hv⟩ = x at h
    cases x with
    | inr k =>
      cases h
      exact ReflTransGen.refl
    | inl w =>
      rw [substArg_inl] at h
      obtain ⟨m', hm', h'⟩ := D.resolveSrc_eq_inr F h
      exact (ih m' ⟨_, _, hm'⟩ h').tail ⟨_, _, hm'⟩

/-- A source of a box image that resolves to a node of the substituted diagram is either a node
of the same box image, or comes from a node of `D` that feeds `n`. -/
theorem substArg_eq_inr {n : D.Node}
    {x : cellSet cell (SH.parentSet (D.label n)) ⊕ (D.img F n).Node} {p : D.SubstNode F}
    (h : D.substArg F n (fun m' _ ↦ D.resolveNode F m') x = Sum.inr p) :
    (∃ k, x = Sum.inr k ∧ p = ⟨n, k⟩) ∨ TransGen D.Feeds p.1 n := by
  cases x with
  | inr k =>
    cases h
    exact Or.inl ⟨k, rfl, rfl⟩
  | inl w =>
    rw [substArg_inl] at h
    obtain ⟨m', hm', h'⟩ := D.resolveSrc_eq_inr F h
    exact Or.inr (TransGen.tail' (D.resolveNode_eq_inr F h') ⟨_, _, hm'⟩)

/-- If following a wire of node `m` ends at the node `p` of the substituted diagram, then `p` is
the source of an output of its own box image. -/
theorem resolveNode_eq_inr_out {m : D.Node} {v : SL.Var} {hv : cell v = some (D.label m)}
    {p : D.SubstNode F} (h : D.resolveNode F m v hv = Sum.inr p) :
    ∃ w, (D.img F p.1).out w = Sum.inr p.2 := by
  induction m using D.feeds_wf.induction generalizing v with
  | h m ih =>
    rw [resolveNode_eq] at h
    generalize hx : (D.img F m).out ⟨v, mem_cellSet_singleton.2 hv⟩ = x at h
    cases x with
    | inr k =>
      cases h
      exact ⟨_, hx⟩
    | inl w =>
      rw [substArg_inl] at h
      obtain ⟨m', hm', h'⟩ := D.resolveSrc_eq_inr F h
      exact ih m' ⟨_, _, hm'⟩ h'

/-- **The substituted diagram `π^S(D)`.** Every copy of a box `c_X` in `D` is replaced by a copy
of its image `π^S(c_X)`, and every wire `X` by the wires of its cell `π(X)`. A node of the result
is a node `n` of `D` together with a node of the image of the box of `n`. -/
def subst : Diagram SL (cellSet cell A) (cellSet cell B) where
  Node := D.SubstNode F
  label p := (D.img F p.1).label p.2
  label_box p := (D.img F p.1).label_box p.2
  arg p w hw := D.substArg F p.1 (fun m' _ ↦ D.resolveNode F m') ((D.img F p.1).arg p.2 w hw)
  arg_var p w hw := (D.substVar_substArg F p.1 _).trans ((D.img F p.1).srcVar_arg p.2 w hw)
  out v := D.resolveSrc F (D.out ⟨owner v, owner_mem v⟩) v.val
    (by rw [srcVar_out]; exact cell_owner v)
  out_var v := D.substVar_resolveSrc F _ _ _
  acyclic := by
    refine Subrelation.wf (r := InvImage (PSigma.Lex (TransGen D.Feeds)
      fun n ↦ (D.img F n).Feeds) fun p ↦ (⟨p.1, p.2⟩ : (n : D.Node) ×' (D.img F n).Node)) ?_
      (InvImage.wf _ (PSigma.lex ⟨_, D.feeds_wf.transGen⟩ fun n ↦ ⟨_, (D.img F n).feeds_wf⟩).wf)
    rintro p q ⟨w, hw, h⟩
    rcases D.substArg_eq_inr F h with ⟨k, hk, rfl⟩ | ht
    · exact PSigma.Lex.right _ ⟨w, hw, hk⟩
    · exact PSigma.Lex.left _ _ ht

@[simp] theorem subst_label (p : (D.subst F).Node) :
    (D.subst F).label p = (D.img F p.1).label p.2 := rfl

/-- A source of the substituted diagram that is fed in from outside a box image is the source of
an output of its own box image. -/
theorem subst_out_eq_inr_out {v : cellSet cell B} {p : (D.subst F).Node}
    (h : (D.subst F).out v = Sum.inr p) : ∃ w, (D.img F p.1).out w = Sum.inr p.2 := by
  obtain ⟨m, hm, h'⟩ := D.resolveSrc_eq_inr F h
  exact D.resolveNode_eq_inr_out F h'

/-- **Feeding backwards keeps paths to outputs inside box images.** If `p` feeds `q` in `π^S(D)`
and the box of `q` has a path to an output of its own box image, so does the box of `p`. Either
`p` and `q` lie in the same box image and `p` feeds `q` there, or `p` sends an output wire of its
box image across to `q`. -/
theorem reaches_of_subst_feeds {p q : (D.subst F).Node} (h : (D.subst F).Feeds p q)
    (hq : (D.img F q.1).Reaches q.2) : (D.img F p.1).Reaches p.2 := by
  obtain ⟨u, hu, harg⟩ := h
  change D.substArg F q.1 _ ((D.img F q.1).arg q.2 u hu) = Sum.inr p at harg
  generalize hx : (D.img F q.1).arg q.2 u hu = x at harg
  cases x with
  | inr k =>
    cases harg
    exact Diagram.reaches_of_feeds _ ⟨u, hu, hx⟩ hq
  | inl w =>
    rw [substArg_inl] at harg
    obtain ⟨m', hm', h'⟩ := D.resolveSrc_eq_inr F harg
    obtain ⟨w', hw'⟩ := D.resolveNode_eq_inr_out F h'
    exact ⟨w', p.2, hw', ReflTransGen.refl⟩

/-- **A box of `π^S(D)` with a path to an output has a path to an output of its own box image.**
A path out of a box image leaves it through one of its output wires. -/
theorem reaches_of_subst_reaches {p : (D.subst F).Node} (h : (D.subst F).Reaches p) :
    (D.img F p.1).Reaches p.2 := by
  obtain ⟨b, q, hq, hpq⟩ := h
  induction hpq using ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨w, hw⟩ := D.subst_out_eq_inr_out F hq
    exact ⟨w, _, hw, ReflTransGen.refl⟩
  | head hfeed _ ih => exact D.reaches_of_subst_feeds F hfeed ih

/-- Inside one box image, feeding is kept: the copy of the image of `n` is wired as the image. -/
theorem subst_feeds_inner {n : D.Node} {k k' : (D.img F n).Node} (h : (D.img F n).Feeds k' k) :
    (D.subst F).Feeds ⟨n, k'⟩ ⟨n, k⟩ := by
  obtain ⟨w, hw, hk⟩ := h
  refine ⟨w, hw, ?_⟩
  change D.substArg F n _ ((D.img F n).arg k w hw) = _
  rw [hk]
  rfl

/-- Chains of feeding inside one box image are kept. -/
theorem subst_feeds_inner_rtg {n : D.Node} {k k' : (D.img F n).Node}
    (h : ReflTransGen (D.img F n).Feeds k' k) :
    ReflTransGen (D.subst F).Feeds ⟨n, k'⟩ ⟨n, k⟩ :=
  h.lift (fun k ↦ (⟨n, k⟩ : (D.subst F).Node)) fun _ _ h ↦ D.subst_feeds_inner F h

/-- Following a source equal to a given one gives the same result. -/
theorem resolveSrc_congr {s s' : A ⊕ D.Node} (h : s = s') {v : SL.Var}
    (hv : cell v = some (D.srcVar s)) (hv' : cell v = some (D.srcVar s')) :
    D.resolveSrc F s v hv = D.resolveSrc F s' v hv' := by
  subst h; rfl

/-- The wire `Y` of a node does not depend on the proof that `Y` is a parent. -/
theorem arg_congr {n : D.Node} {Y Y' : SH.Var} (h : Y = Y') (hY : Y ∈ SH.parents (D.label n))
    (hY' : Y' ∈ SH.parents (D.label n)) : D.arg n Y hY = D.arg n Y' hY' := by
  subst h; rfl

/-- **Across box images.** Suppose node `n` feeds node `n'` of `D` through the wire `Y`, and inside
the image of `n'` a box `k'` reads the input wire `u` of the cell of `Y`. If inside the image of
`n` the output `u` comes from box `k_u`, then in `π^S(D)` the box `(n, k_u)` feeds `(n', k')`. -/
theorem subst_feeds_cross {n n' : D.Node} {Y : SH.Var} {hY : Y ∈ SH.parents (D.label n')}
    (hnn' : D.arg n' Y hY = Sum.inr n) {k' : (D.img F n').Node} {u : SL.Var}
    {hu : u ∈ SL.parents ((D.img F n').label k')}
    {x : cellSet cell (SH.parentSet (D.label n'))} (harg : (D.img F n').arg k' u hu = Sum.inl x)
    (hx : cell x.val = some (D.label n)) {k : (D.img F n).Node}
    (hout : (D.img F n).out ⟨x.val, mem_cellSet_singleton.2 hx⟩ = Sum.inr k) :
    (D.subst F).Feeds ⟨n, k⟩ ⟨n', k'⟩ := by
  have hYn : D.label n = Y := by
    have := D.srcVar_arg n' Y hY
    rwa [hnn', srcVar_inr] at this
  refine ⟨u, hu, ?_⟩
  change D.substArg F n' _ ((D.img F n').arg k' u hu) = (Sum.inr ⟨n, k⟩ : D.SubstSrc F)
  rw [harg, substArg_inl]
  have hown : owner x = Y := owner_eq x (hx.trans (congrArg some hYn))
  rw [D.resolveSrc_congr F ((D.arg_congr hown _ hY).trans hnn') _ hx]
  change D.resolveNode F n x.val hx = (Sum.inr ⟨n, k⟩ : D.SubstSrc F)
  rw [resolveNode_eq, hout]
  rfl

/-- **Outputs.** If the output `b` of `D` comes from node `m`, and inside the image of `m` the
output `v` of the cell of `b` comes from box `k`, then the output `v` of `π^S(D)` comes from the
box `(m, k)`. -/
theorem subst_out_eq {b : B} {m : D.Node} (hm : D.out b = Sum.inr m) {v : SL.Var}
    (hv : cell v = some (D.label m)) {k : (D.img F m).Node}
    (hk : (D.img F m).out ⟨v, mem_cellSet_singleton.2 hv⟩ = Sum.inr k)
    (hvB : v ∈ cellSet cell B) : (D.subst F).out ⟨v, hvB⟩ = Sum.inr ⟨m, k⟩ := by
  have hmb : D.label m = b.val := by have := D.srcVar_out b; rwa [hm] at this
  have hown : owner (⟨v, hvB⟩ : cellSet cell B) = b.val := owner_eq _ (hv.trans (congrArg _ hmb))
  have hb : (⟨owner (⟨v, hvB⟩ : cellSet cell B), owner_mem _⟩ : B) = b := Subtype.ext hown
  change D.resolveSrc F (D.out ⟨owner (⟨v, hvB⟩ : cellSet cell B), owner_mem _⟩) v _ =
    (Sum.inr ⟨m, k⟩ : D.SubstSrc F)
  rw [D.resolveSrc_congr F ((congrArg D.out hb).trans hm) _ hv]
  change D.resolveNode F m v hv = (Sum.inr ⟨m, k⟩ : D.SubstSrc F)
  rw [resolveNode_eq, hk]
  rfl

/-- **Boxes of an output node keep their paths.** If node `m` feeds the output `b` of `D`, every
box of the image of `m` with a path to an output of that image has a path to an output of
`π^S(D)`: the outputs of the image of `m` are outputs of `π^S(D)`. -/
theorem subst_reaches_of_out {b : B} {m : D.Node} (hm : D.out b = Sum.inr m)
    {k : (D.img F m).Node} (hk : (D.img F m).Reaches k) : (D.subst F).Reaches ⟨m, k⟩ := by
  obtain ⟨w, k₀, hk₀, hkk₀⟩ := hk
  have hw : cell w.val = some (D.label m) := mem_cellSet_singleton.1 w.property
  have hmb : D.label m = b.val := by have := D.srcVar_out b; rwa [hm] at this
  refine Diagram.reaches_of_reflTransGen _ (D.subst_feeds_inner_rtg F hkk₀) ?_
  exact ⟨⟨w.val, b.val, b.property, hw.trans (congrArg some hmb)⟩, ⟨m, k₀⟩,
    D.subst_out_eq F hm hw hk₀ _, ReflTransGen.refl⟩

end Diagram

end CompositionalAbstraction.Free
